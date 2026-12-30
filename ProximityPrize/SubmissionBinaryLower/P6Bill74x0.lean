import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def oU:=0xdfc5d8fcd796bdb64d90e6bb841c9ea9b60d8e828b22a83ca86a32dc20ee8f2fee05395d11dea1
private def kY:=0x378f53c032b8710e86430f3b6753736965e969e1
private def iZ:=0x3e9f1aec71cb0503883c3341f4fc084cfcd3f300bd47c
private def oJ:=0x1f8ff0cdd38fa3e7fa684ce26c6d864922e103c3fae181b667e8d96193f40b8405fa699
private def rZ:=0x37d6f8d9e196c76392d8350871221e436650cf54f0e474dbf36b5e62044229533c
private def jY:=0x2006838008056a01876843403886830c040c383385381395508384
private def oK:=0x1c00831c609580a0242081480830c00e720414214015d188144
private def tY:=0x1000c1e0ac21a7006008c0ce040800811c0d0005440c78c00e023010e087558381c1
private def yG:=0xe14819c184641c2720220e615601ca3123710109b
private def yH:=0x2075105908384511480e4430008231582389184864c119b
private def qY:=0xb2b08d20058118320210018220344020a1091802011800c01830d35820970c1181
private def zI:=0x702bea15855410804601c4b0420042ac33b6c1c459c4
private def _hc:=0x2021f7f008c0114abc21e007810414405e1278314c040042a284
private def yF:=0x12012ca6602a80090030c2aa82150018010404a00520105800b0a486c30004002803201c2c1058d
private def _he:=0x1402032b57561348390210640cc01c4812a008f318
private def _hf:=0x35c102a044011191050820836093033807833aa382701
private def _hg:=0xf02060a56942e04c82140823841810f0078a1830e2074cf00f018038f087901c4
private def _hh:=0xe00880020810806045c84110020610e206083801c506183101a638038487083900c4
private def _hi:=0x180102202408708a661260cc038332d84cc1201
private def _hj:=0x300c80250228098085c22a10410805e127833c03c0cf26100100f84cf04901
private def _hk:=0x424aec1412a4048688412840509884
private def _hl:=0x2023809c0c2b580510c8c1430cc020c00614c067807019e50c038070c10620f04e01
private def _hm:=0x808855511c2560d41100205932290141904
private def _hn:=0x500377e080400c7010c4008250147050e104082808e032201103220008102444152209101
private def _ho:=0x6006d5e008401470a481090360149031004481082cc026c0ce80740ce83042d001100440010070133a09d01
private def _hp:=0x102c40445c8840e040c844809488086402a712204882404ba08088005904a4
private def _hq:=0x5820bc24091d084065501894482309b252
private def _hr:=0x287144a04d20a3290c220288420fc11c03081402844094c604c64818ae
private def _hs:=0x20618d014a1081218a19e444812a18061208e94f0632002d
private def _ht:=0xec54c01c977a60104d0cc260267b840c33606c336028129e3626c1
private def _hu:=0x6020120c8830918808462008412c8211d043860d
private def _hv:=0x603814048121901309db15902124843870d
private def _hw:=0x2c2204406297a80826219ca20102398c4189c0381c33e188389c1
private def _hx:=0xa854008800875595041c780440d2404474845490810a3
private def _hy:=0x201058031d029721241168043c388263
private def _hz:=0xd0254210720534040463430328d000a1083b21018606006181805822d21010c200c40c1
private def _hA:=0x30382ac028e185cd301074580b3dc40c660181980282578c1301
private def _hB:=0x7098a608e5c5c2531d48608c219944188c028143280812558828941
private def _hC:=0x30028538008718115180a08420230418d1001c72041890810a3
private def _hD:=0x10c9cc1d0231840b11609284020447712429012090d333138848a41
private def _hE:=0x106508a22a8a5a0c59300462a8a0288611b0ae23c2d
private def _hF:=0x20184608a64044d22980408464108227a8d
private def _hG:=0x2031184508aa044a4725301042642108bd4d
private def _hH:=0x10e044a14a4c5a8a802884304621893d4d
private def _hI:=0xa13e8123008c00464c714040016040a695428c10028442100892a8455002318d36238202006240464
private def _hJ:=0x41a7485834060902811161d03209613241
private def _hK:=0xb802c5838c709090ee18c4b80e0842883a129092e7db
private def _hL:=0x10e427201190615601ca312308601c811e8088b9c3
private def _hM:=0x205146b8421c804321910808222144b85b
private def _hN:=0xc561348030118640841903580628448c0202300600410aac6860841
private def _hO:=0xb56134802c118670480080084404609c020a310448c02023656105b
private def _hP:=0x83908d5004011835015002835032c020a4091805020c01830c01811904022170c1181
private def _hQ:=0x800e28802823ca41c23b09208c04c2b424a63688249b
private def _hR:=0xaaa50008d28054118328128428340020a1891802811400c01830c00410504020d70c1181
private def _hS:=0x500391210a704250d40145500a052876b
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option quotPrecheck false in
local notation "OR0" => (by clear * - ;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)
set_option quotPrecheck false in
local notation "OR1" x:arg => (by clear * - x;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:=@RArray.leaf α
private abbrev b {α:Type}:=@RArray.branch α
private abbrev q:=Lh.le (.num 0)
private abbrev o:=Lh.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev JA:=(uA 0xbf5258)
private abbrev JB:=(uD2 0x15e9c9ca86953ca81a1c94f46a53d08ba23832398278f1f939273f7357627ec7)
private abbrev JC:=(uZy 0x13e55de5a0a827d0284f0959380744b091d10f3f132267f8fc30fc7)
private abbrev JD:=(uBp 0xbe5bb64d3017c40a1b8559b0449115e9e458fe8d1fb1f83ec7)
private abbrev JE:=(s 6 11 8 0x80a828268440d28108085d)
private abbrev JF:=(uDp 0x166dfb0fcbd089e4684891fc3d4913f2951f0f1f)
private abbrev JG:=(uGL 0x1f27fbe8a7d27e0cc267705b9323cc2641133af96d14710483f5f9fcc7e31dc7)
private abbrev JH:=(uNx 0x179f59e5f414cb5412052fa48c9fc5148fc7)
private abbrev JI:=(uU4 0x244c3dbecd4e8cae3c260d028c0e1d28c4f0444fe474c7)
private abbrev JJ:=(uYO 0x41d5dd3b3c28a8ea28a5e8e4118023f8f61ca1)
private abbrev JK:=(jU 4232071 0x3e0275ac40179d)
private abbrev JL:=(uDe 0x8080426050742300e848201282a802094508212790e82100a048421b)
private abbrev JM:=(uBB 0x27e8ceccf88f0ae2e9b4599c0e2f153317207173205067d8cc665f108051887)
private abbrev JN:=(jU 10756760 0x147dd479a8f151e4a3c5448a21071b390bb4fd85446a807d128854d82a38bb4dd86ecb47e5442a2178f8f)
private abbrev JO:=(d 119 (uHf 0x79fe68e58882a0a4c0c0a6393d218115e9e082dc7) (uPr 0xf3f3b89d1c88f1850b825143993e113047f0800dc7))
private abbrev JP:=(uKl 0x7aba396211c1414981814c627a008c08ba68082dc7)
private abbrev JQ:=(uP2 0x5e7d0ec75f85243e10df2800963f8e6323e7c51)
private abbrev JR:=(uUt 0xf313b3d3a391865128a182021e110d023f8809c7)
private abbrev JS:=(d 117 JI (uKD 0x408a828c40448225804481894226212f23f8))
private abbrev JT:=(uBS 0x840521a524)
private abbrev JU:=(uGS 0x4be9ecfa6cdb67883021afe0f79991d90644c2fcbe7ba2f7382e15d2f071a6459094655c7)
private abbrev JV:=(uQM 0x717f1faf3f692d1c074d471d031215577370d11651157f3313031b5730347571)
private abbrev JW:=(uB 0x405a4a6)
private abbrev JX:=(jU 11801369 0x5fa2edcc6d79d5f2a4f178474c20a442a69d0fbc3e14c283dfc429174b406c767df1f78ddf8dd49e1742e6b)
private abbrev JY:=(uYW 0x3c79fbf3c56c82f076f6172179d)
private abbrev JZ:=(d 149 (uBT 0x486048161448bc8a301009481) (d 16 (s 5 9 21 0x1113c9049502902960680822008a8242a8202ac27a050a90) JY))
private abbrev Ja:=(uA0 0xa6812126847301009481)
private abbrev Jb:=(jU 4268824 0x9c9f91263d3852e478e243852c95418038dcf1d2400521)
private abbrev Jc:=(jU 4234001 0x59bd3d72eefa6a35b4399063bac4b7b8fe6c7)
private abbrev Jd:=(uCl 0x7e9fd6e9e7c9f3fe4c898e8d98312254101e7cb830375ec58317e42820bc9931)
private abbrev Je:=(jU 5317405 0x1f07e923ea4f564f13cb461c1af023140f0618180d4087a14085da0010164)
private abbrev Jf:=(uQH 0x7e5f9ff6dcb93c791ef1c33c858d74cb0494085cb126575e5f1ecf914206f)
private abbrev Jg:=(jU 8592159 0x27ef757a3ef5dd3e53f27543ad42739c50f10e53164495188618ce72245171d21d314c13187919462901d48c3f)
private abbrev Jh:=(d 201 (uTN 0x9fbdcae8fbaee4f64f331984d1ce4a6268e78b17399884468a252cc27e662572ba7c7e4f64f6872a551286f) Jg)
private abbrev Ji:=(s 8 10 4 0xa250540520)
private abbrev Jj:=(d 201 (jU 6364060 0x3fabcb89e3c8f78e1a3722c68df373824a042e0fce24c575e2f8f67c8a1017f1) (uQK 0x1fe1ca4edc9e7c9f9d5bae1cdb96f1b964408efcb01306e0103bb160c5ea7c9c))
private abbrev Jk:=(uMB 0x3d7b3d393b11a152088f94207873d101f3f4)
private abbrev Jl:=(uJX 0x171f467c7b3c67610af0fd62068f12d0a7e1962659)
private abbrev Jm:=(uDh 0x21e3624108f07a39)
private abbrev Jn:=(uKh 0xf1ef4e78e88c62444cf03107b640f9f13)
private abbrev Jo:=(jU 4236173 0x1f97c10046bb501688e5378f71cf)
private abbrev Jp:=(uER 0x6f8dbcddff26acd4e8574164918f22faa050f2285dfb064bdf2448f410f)
private abbrev Jq:=(uM8 0x1344064624c8a2048b)
private abbrev Jr:=(s 5 8 19 0x408a828c40472d894220408340212f23f34281)
private abbrev Js:=(d 116 Jr (uCz 0xbafe3d6cd09f8f81221e785d1f047c122ff0687be2cc6e49))
private abbrev Jt:=(uAF 0x19a6092351048081)
private abbrev Ju:=(uB1 0x7e78a74f3e8f96b48992a3a16a490fc09960409b20c69fd9305eae44b14)
private abbrev Jv:=(uYX 0xf65e78e88c622e3f2a7810838f811f90367d1d)
private abbrev Jw:=(d 116 (uEt 0x60f577a7b3e19dc67d4f24207b48453fa7b874a279) (uAv 0xbd7f8faecd86ec164a1f3c9a3d8f418f111917fc8e87df2b9a3ea499))
private abbrev Jx:=(jU 10687259 0x4fe2e838da2f44f863dc5769d079c4a750bb9389f7109a88121313e4e5dcc49771b27f021331e469824a66b)
private abbrev Jy:=(uB 0x41192a3)
private abbrev Jz:=(uAl 0x4ffa9f29f12709f19f30512718b0612792b92719f0131454d322702756102711321a01a03514d14d59f54ff64e64e67e4e87)
private abbrev J0:=(jU 4201108 0xbafb564ab975215b9a6e1e1837754a16fc9bcfac)
private abbrev J1:=(jU 8493725 0x2dd2fe5fdbd9310017217017827456189c320b920cd95c809c11aac5997d7c10bc74fd4)
private abbrev J2:=(uVs 0x1fffe76ff227f07eafa000d7caf964be7991dc0a10ac58efc787164f84)
private abbrev J3:=(uFJ 0xdfca8182a06381838084404e62607b9364)
private abbrev J4:=(uCN 0x1431a2aa248445351048081)
private abbrev J5:=(uJb 0x7f58f269d45f46be5e7d39356277395a63b4f2745bc0b91e3)
private abbrev J6:=(uDg 0x84408a828c8073822842462133e136)
private abbrev J7:=(uDi 0x4150183c521cc5b)
private abbrev J8:=(uRL 0x1265110342d144084845d0780456)
private abbrev J9:=(jU 7512852 0x146af9f37714f24f800fa0b252620a6bb0d25b06c74f748661614fd24)
private abbrev JAA:=(uB 0x41190a4)
private abbrev JAB:=(uVb 0x368fa97bf239f47ccfc38ee44a2fbcf910a06d9b14489fd8327257428f954)
private abbrev JAC:=(uUu 0x7c3ce27886228470c91402571587b8cf8f)
private abbrev JAD:=(jU 5348120 0x1fcf943db27f1e8d5b4c21b65b8d924000ef0a040c57912045f4fc4)
private abbrev JAE:=(jU 4232071 0x4937c5fc40179d)
private abbrev JAF:=(uDi 0x85c4211c5116d26)
private abbrev JAG:=(jU 6357641 0x7f0c703ce0f123eb0114)
private abbrev JAH:=(uEj 0x934b8f40558942204083402133f34281)
private abbrev JAI:=(uD0 0x3fb78ba17297a098a3c788abe1d1833bd2a14ee4e8e8b874fd4)
private abbrev JAJ:=(uMP 0x7777d6593f5c91729983979406c93f0cf0450f296510dcf299)
private abbrev JAK:=(uMR 0x1f91f7cfa3e74d4d82b7f24c02e708851e869d31d5fcfcdb994217f1)
private abbrev JAL:=(jU 7478038 0x1e8bf7e8f31ec484440ce642f93f4c45025344f5f467944adcf97cc14df)
private abbrev JAM:=(ua8 oU)
private abbrev JAN:=(jU 9640730 (KB (O5 oU 10 89 0x5800000b) 0 0xe6bfaa1))
private abbrev JAO:=(d 16 (jU 11705113 0x27f17a5fc95e52be02780777f34d7062e4fa94ca63202b154c5d18b9115222a84fea0795e65313ca3b88a9) (d 13 (jU 11705114 0x4fe2f4bf92bca57c04f00eefe69ae0c5c9ef2994c6a0261298ba3172236440d09fd40f2bcca62788842f88d9) (jU 8461082 0x7f17f9e6f96fc0780bb05b7384993f2cb1c06152692a46645e87b57e57cb13c205f199)))
private abbrev JAP:=(jU 8561430 0x2a7f8793fd46219200f9c24f9303f806118c6037c842d3bc2f3a3dc03398f)
private abbrev JAQ:=(jU 8561430 0xa9fe1f0310c902fc4127c980fc4308c6305d2107c0d3bc2f3a3dc03398f)
private abbrev JAR:=(uYw 0x2787e2d8f04e062b8323c2f08921f9c1bd8f)
private abbrev JAS:=(uYw 0x2787e2d8f04e05eb8323c2f08921f9c1bd8f)
private abbrev JAT:=(uHm 0x3ffe9d361f47d72b4eb09c9a78d8f4f3204cba74e2753b96c8299e3)
private abbrev JAU:=(uKD 0x934b8f80562225408121842133e125222b81)
private abbrev JAV:=(jU 5280534 0x6e3df1f3c3cf22391c549d760f242e95c9d5255115f997d3d113)
private abbrev JAW:=(uIb 0xc3df3e78f3c48d38cbd409a4b4f84a2058f8253f4a5b9f22d)
private abbrev JAX:=(s 6 10 16 0x61122821024104722a45401048358f81c4384d84)
private abbrev JAY:=(jU 5350166 0x393a3f7df878c88849229732180a46ec879484a5f5235d3fe4)
private abbrev JAZ:=(uYx 0x2d347ef7c7804014e09e200160c8da04b5fc0817a7eb4)
private abbrev JAa:=(uPm 0xf1e8cf1d9c47e4af5107b604f9f13)
private abbrev JAb:=(jU 6431510 0x8f5ff8bd8ec19cbf5d078444dc285856615c50b4060fe731bf1a2e10f)
private abbrev JAc:=(uCk 0x27c6d3270ff053915d824f803905c82e2449c34faf7c0fe42e820bc9)
private abbrev JAd:=(jU 4234007 0xf8fbc7e767011c305e13c8047078d27ac05616bf085e9f5c)
private abbrev JAe:=(jU 6396690 0xa278bcf23a749c7e7e2323914cc87e2578f1fe042e4f94)
private abbrev JAf:=(jU 6331157 0x50fc5df91cfa3e3f2f0d91ec190e2c826016459fc380e87a7c51)
private abbrev JAg:=(uS6 0x26cbf9f3f1e7e38bda7256791aa74c26e5fe1cd02161e410a1fb972a33c929)
private abbrev JAh:=(uHV 0x2058404d110421910242059)
private abbrev JAi:=(uFs 0x1ee04b)
private abbrev JAj:=(uBo 0x571c7ab56dd50332f1d8812b0a88301275729c5be2a959)
private abbrev JAk:=(uA 0xb7544d)
private abbrev JAl:=(uFs 0x107d4b)
private abbrev JAm:=(uYc 0xf11797da2417c912bf3b81dc0257d79c2a0a2d239)
private abbrev JAn:=(jU 5317259 0xf93ed8b47f20701a773c107)
private abbrev JAo:=(jU 5308948 0x1fa3c0f6c85861d28c382c58741fd90f0c2082e1)
private abbrev JAp:=(jU 4199060 0x296bdcb2cdb939153b66ac80870a0857a0cf893)
private abbrev JAq:=(s 6 7 5 0x5181a604b)
private abbrev JAr:=(uYY 0x50f8b139bc08be0dcc1d)
private abbrev JAs:=(jU 7438868 0x8f71f061631162026215e06ae12220133e94fa04e8133e0)
private abbrev JAt:=(jU 5284489 0x3fd74a5ca1927e3c4)
private abbrev JAu:=(uHf 0x337a7bcbd5f0cbe18b88594103dc00a87536820a279)
private abbrev JAv:=(jU 6427285 0x1bbbd1b75b974e4d4da75409b173254689cad73d2cbc6992b)
private abbrev JAw:=(uGv 0x1f87fdcf83ef913444c8264487022ca054a7fcfa912eecd8b02e29ff4)
private abbrev JAx:=(uL6 0xf3f097c3f7d19124313e9f806a4)
private abbrev JAy:=(uFJ 0x74c0c68281a4818080844044676dd3806c)
private abbrev JAz:=(uMB 0x54e73093de4327978387c38a14fc69d2a7e053f4c)
private abbrev JA0:=(jU 5317392 0x1f0825817c2b0a34c02a6699124b1308f25f)
private abbrev JA1:=(uJV 0x1faf1cc25f1de32248627d0e3a806a4)
private abbrev JA2:=(uAU 0x80404b332723204853802724)
private abbrev JA3:=(uFd 0xfe7bf1d8b005c076002050748f9023a9ad13d840115e3cd89f9774709c6b14)
private abbrev JA4:=(uK1 0x7f6fa3e3e06473070765e4ce42c8d17c703100475858fd3c7e6660c51d1c)
private abbrev JA5:=(d 112 (uZZ 0xf9c9efee5c5dac9e04da30fa3b38ec01815aecb61d43d8bc3) (d 11 (uFg 0x17f3fab6f5bc693a8f684d228da844a4d27f61a9a363da22623dbf3295a871211db6ad9) JAq))
private abbrev JA6:=(uGv 0x1fbeaf1c47c7e33153d881285d7446c8846c88a3453e762458b09e0bbf22919)
private abbrev JA7:=(d 102 (uGB 0x12afda958787919da6838d91cc050d40001c5c9d1cc10e666181620403f) (uEN 0x7177e7cf87e647c72b6087a1c6d0e7ae28e887b4361ec3792640ab9))
private abbrev JA8:=(uFd 0xffb81f83f5cc5e158457e0d05c8cb00004c8fba1c98a1687e7c13c0c9040a931)
private abbrev JA9:=(uO 0x832)
private abbrev JBA:=(uB 0x5690097)
private abbrev JBB:=(uAy 0x856121f231d)
private abbrev JBC:=(uFz 0x118c209dc34f1fa0a3f68c54ef96bf851)
private abbrev JBD:=(uK 0xb05640534753)
private abbrev JBE:=(uB 0x529249b)
private abbrev JBF:=(uL 0x3d53)
private abbrev JBG:=(s 4 11 26 0x380302da00fc102a5c22c0292527c25aaa90b02a353c41b98371c08371b02a44c09836f1)
private abbrev JBH:=(uJK 0xdfcbf46ce05bf0714e3d7fde54164c2cff2a94f7efd058700e081d9859f5f1fbeec1c1b7d7e2fd05a704e06cddd)
private abbrev JBI:=(s 4 11 25 0x700605b401f82054ae0581522a4b485c16ac60546a78837306e38106e360ac09836f1)
private abbrev JBJ:=(uFv 0x37e5f46cc0afc18a63d7fbbcf813fc14a77ef8f6c1b27004c200a7d78fdeec1836f5f17cbb64d898026ed)
private abbrev JBK:=(s 5 10 11 0x204619081009809193284b8164a1)
private abbrev JBL:=(s 5 12 20 0xb0010050a8082000662863a43a03a228111a50b582288160205502510501)
private abbrev JBM:=(uDi 0x858507a9044205f)
private abbrev JBN:=(uM7 0xe86c01014a82080418af2845a52d622a1402154254141)
private abbrev JBO:=(uB 0x44594a7)
private abbrev JBP:=(uK 0xbf555d4a4047)
private abbrev JBQ:=(jU 6427281 0xac9cf84495f919871b43f422d727ea3f20c5e54a1c9)
private abbrev JBR:=(uAc 0x2324c22100ec5d)
private abbrev JBS:=(uCu 0x220139c17b10640c60)
private abbrev JBT:=(uHV 0x20685c4c110401a9044185d)
private abbrev JBU:=(uDp 0x3e8cf97ad64f043d726a9774555b6a3ea4a2a34c0af345)
private abbrev JBV:=(uAO 0x14e43a9d0286)
private abbrev JBW:=(uVd kY)
private abbrev JBX:=(uVe (O5 kY 13 0 0x411451e45d8c45e46e1))
private abbrev JBY:=(uVd (KB kY 114 0x62fd737069b3))
private abbrev JBZ:=(uVe 0x378f53c0328e8e21d0c861e768fb2b736965e96266e1)
private abbrev JBa:=(uC0 0x1fdfdff5c91c792e84659b69d217d4456bb26fd66fb4c9b4dd7d390bc2ed9e66d)
private abbrev JBb:=(uOz 0x62224824251c804570d1081c2a213884573008f9192)
private abbrev JBc:=(jU 5309071 0x6e8ca3d0818c9e8201ae024b9f4a2e9921)
private abbrev JBd:=(uK1 0x3c5395f93afd95980111d47f82e862e09da76a5756c1d43ba38439a0a4a87c1)
private abbrev JBe:=(uPs 0x6e2a7d73520ce65cf9169261)
private abbrev JBf:=(jU 4235919 0x37153eb9a906723e4be45a421a1)
private abbrev JBg:=(uBd 0x2171604816d29)
private abbrev JBh:=(uAV 0x5bdee9b876e60cb97bf6688f454f893c24d23a09c0b8963f061bf203e1df82f)
private abbrev JBi:=(uEM 0x1fdfeabd1d11f2fa003efc10f53e9f962b3c1)
private abbrev JBj:=(uD0 0x3ffb9323c78760008e2ef9121f8f02842b1667e7e587c35f83)
private abbrev JBk:=(uBd 0x2171606445453)
private abbrev JBl:=(jU 6331032 0x5fc2e9711a8522e806348b4248b2009485d3c461762bdbcdf)
private abbrev JBm:=(uJk 0x1ff1662cffb13e3c88f262110b3e6949114288ab13fdf9fd27a1)
private abbrev JBn:=(uLi 0x81a1612c40110421a9024205c)
private abbrev JBo:=(jU 5313295 0x1f1fcde84a10de17d40914a7cf2f1273)
private abbrev JBp:=(jU 5284622 0x1f13e4f05d02dd4745d1147759f1d0f99cf)
private abbrev JBq:=(jU 5249814 0xbb7c7ce4f5047460ed0dc9010469e488f3a39bc64f4241791d897)
private abbrev JBr:=(jU 6431510 0x179b91fc9e824049fc54420d0504bc802e3f0bd372791f35e2bceeb)
private abbrev JBs:=(uS6 0x5f9e3dbba7222140d997483d01846219f17f4e4bd1ba1da3746220c0f1f74f)
private abbrev JBt:=(jU 6365853 0x2f09e1fbf70e344990e3442c202240847a69c9947ae76f234500f8cd8b30f1)
private abbrev JBu:=(uFB 0xdfedb4ce6bb52824f6831d9344288139ecd0a9290c5247edfb33fcbfa090d11)
private abbrev JBv:=(uM8 0x24321d99415014189c)
private abbrev JBw:=(uAF 0x48d02852cb1cbea5)
private abbrev JBx:=(uLP 0x12f37519bdddbbf7ed7678551fe439df61003820a93a32fdcbb9e739fbadcda5e7e01c780285bc6f5374fb9f)
private abbrev JBy:=(jU 9634332 0xb88b76ac8ba5ff60d700d732e021d1c1fc09cdcb57290e4438921844da0ff12ce407b498e0ba572921)
private abbrev JBz:=(jU 6398620 0xf82113afe3c46a2a6e1327494543c0660c8a503248865d0917898cd0a41914947)
private abbrev JB0:=(uBw 0x2368442bad042821940405323904a621)
private abbrev JB1:=(uL9 0x7c98806641040b90e73b89c4b)
private abbrev JB2:=(uBw 0x114886a441024f1910884211a9093261)
private abbrev JB3:=(uA0 0x13343a390458209613241)
private abbrev JB4:=(jU 6357645 0x7e67f6c4c214120f3e23e8c9c0010f)
private abbrev JB5:=(jU 7478027 0x717f93b8f0390fc6eae879fc313fce7)
private abbrev JB6:=(uZi 0xbe3fefbf0e1e7e663666062600167626764c1c9e9612061270d0fc1)
private abbrev JB7:=(uU 0x8c110964220120f453)
private abbrev JB8:=(uJX 0x17ae7cfcb3e3d7e71f46f01d2f133536d1d1a4e5e31735)
private abbrev JB9:=(uAg 0x43bfaed579fbe6721c90ed62bc2793640012e0c96448a084f849913d073399f100cc32124e5c701d4f1)
private abbrev JCA:=(uJT 0x1ba73b7afd8e8e6948caf3582abc9f2884547c17ce1)
private abbrev JCB:=(uGu 0x1bbb3eeef9ccd7cbdbb0fa1fd13696126e9d8fb4c994ccba68361044bce65)
private abbrev JCC:=(uE8 0x21dd9fbbbf3ccd7e5f6ee49cbfa271e4e426f9c4dc939f74e78f25d9b086183116cc9d9f1)
private abbrev JCD:=(uA7 0xb7a1104a2)
private abbrev JCE:=(uKq 0xddef6eb8b9345743d51f44db3a2526cea95d6f40942b3f054b)
private abbrev JCF:=(jU 4270860 0x7ab4b141244001547fc9020953)
private abbrev JCG:=(uFU 0x17777dddfbc7fcbb11fb22dcd822aeb1a2d9ac18974c90a4d9fb47c1)
private abbrev JCH:=(uCt 0x11d120905e281fa58422c)
private abbrev JCI:=(uGu 0x9fbbf6e7c3e4d95f3c5f89b2c04d171aeb8ff134529b04d615a3e1fccd1)
private abbrev JCJ:=(uDu 0xddefdbf3d764f6d0417315206188114fdd1216fe13e1)
private abbrev JCK:=(uGr 0x1bbdfb7e7aec9eda082e62a40c2102a9fba242dfc21a1)
private abbrev JCL:=(uBj 0xfdbbf2fe3f81f47eb1ff32e8e5d05e9c9fca8e1c44493cfd60497e7e1)
private abbrev JCM:=(s 7 8 3 0xc98093)
private abbrev JCN:=(d 11 (uGs 0xddeff2d9e026c9cda082e62a48c3123f3ef501212fe13e1) (uBn 0x1bbdfedb3c04d939b4105cc54a184287e7dea0259fc21a1))
private abbrev JCO:=(uHV 0x2068584c110421a9024205c)
private abbrev JCP:=(uZG 0x5ebd1fbc65ef8b8b9345743d1368a904bc7aa9c429a040083f9f1)
private abbrev JCQ:=(jU 4236042 0x7b3d6f10435f391e0d04c)
private abbrev JCR:=(jU 6357646 0x7e67f6c4c201d2120f3e23e8c7c2010f)
private abbrev JCS:=(d 11 (uGs 0xddefdbf3c04d939b4105cc54818620453ef501216fe13e1) (d 8 (uE6 0x777bfb3f0e7c0a76675ba040bcc2b223851112a7efa90242efe08361) (uBn 0x1bbdfb7e7809b2736820b98a9030840aa7dea0242dfc21a1)))
private abbrev JCT:=(uL9 0x3cfde1d9c4043022dce9d04c73)
private abbrev JCU:=(s 6 11 7 0x837842103d44108405f)
private abbrev JCV:=(uP6 0x7f19f1f1acbc951f06cd22f48d4908a602d7a861)
private abbrev JCW:=(uFZ 0xff1cfcb8f43d7c99c7eb1b0360c12b86388229d036bf80a93c1)
private abbrev JCX:=(d 11 JCW (uHf 0x17c77c7e1965fc51fcd82813c54a15443819247d82191))
private abbrev JCY:=(uL9 0x7c98806650040b90e73b89c4b)
private abbrev JCZ:=(jU 6333078 0x7ec57678e51ee758390f291f9c2744bc1d584cc3e15ea95cec7e1)
private abbrev JCa:=(uVq 0x3ff73f663e0fc3eb272b78ff4c3ccc1bb94361317e19e492a6c1bac9c5c02ec9c9)
private abbrev JCb:=(s 5 12 22 0x30f686f0728c30130326a1835a31404a31816805851846891821934840c066029d)
private abbrev JCc:=(uC1 0x73f97a00fcfe71c7aa3476bc4dc405d1190eec9984f8022451a39b97)
private abbrev JCd:=(uCs 0x865f2743222a6541284752654753)
private abbrev JCe:=(jU 9605784 0x6cee67717b3b85a59893bcbc4e2946626f03537a79393979fe8c40e44f4e37c339)
private abbrev JCf:=(uYg 0x2fdef67783a3913ce6823e389044f2c8a6a4380e4123a708d1)
private abbrev JCg:=(uY8 0x35bdf8f6fcf00e01939818841731520618811737e80916fe13e1)
private abbrev JCh:=(uP9 0x6b7bf1edf9e01c03273031082e62a40c2102ae6fd0122dfc21a1)
private abbrev JCi:=(s 5 11 19 0x13ccda434821a891c4864020452b204044a89ba44284e9dc0132)
private abbrev JCj:=(uQA 0x1fc79f2fc5a57348b9805d1b0d2897746afe00db46bd23)
private abbrev JCk:=(uCO 0x1ded9ddff7ac7077c9df3fee2002b9bf4925e4972ecb0483824491b4f455cc9b5f46d96eec5c187657f475cd1b1fb63)
private abbrev JCl:=(uAF 0x460884b21124f453)
private abbrev JCm:=(d 87 (uIw 0x3fedc47e6663e3e1ea606023f17817bf2321fc788b0fe060cfe7e6c3f0cdf) (uHC 0x3fedc47e6663e3e1ea606024717bf2321fc788b0fe060cfe7e6c3f0cdf))
private abbrev JCn:=(jU 8493721 0x3ffdd9b0001f21f01fc40a0317b0fa643f8f2344af1e67fad410fc75f93)
private abbrev JCo:=(d 9 (jU 7508375 0x7ca789f0cf01e8b2210811e23636041a3a7dbe6953a2409722d0) (d 6 (uQn 0x6fa9f13f69e24ee16e92c08f225b4b64838a59fc3e627a7609c244a51c4) (uQI 0xfa7c3f15f8e89001e0f244a10a75e0f5f369f8c0415484)))
private abbrev JCp:=(d 9 (uZ7 0x1fd3f0fe767959e8c1943d0f9e0a3cfa020fb8729e3845d578) (d 6 (uLG 0x2feafc5fcccef4985fac59a3e897d2b9207f29326f8bc17aaf08e52a5e148fc) (uIq 0x1fd3f0fe767959e8c1943d0f9e0a3caa02afb8729e384489578)))
private abbrev JCq:=(jU 5312916 0x7d3c3e57c682379c411019177e6a7ff244)
private abbrev JCr:=(uLc 0x80cc100b341b6134100a20932582428ca04122ac44021b394410a0)
private abbrev JCs:=(uBk 0x10a7205c99220855248058920)
private abbrev JCt:=(d 9 (jU 6394265 0x3f8f87d65a7c72c141300f38507d3f020bfbb4fd0bd47c) (d 6 (uVZ 0xbf2f17b4d04f321768482a012e933856a38926fdeaae84174ac) (uKy 0x1fc7c3eb2d3e3960a098079c283e9b8125fdda7e841547c)))
private abbrev JCu:=(uKy 0xfe3e1f5afc71cb0503c1e38c283e9f810fb2c3f180bd47c)
private abbrev JCv:=(d 6 (jU 6394268 0x17e5e2f6a28b8642ed0903c12e17099c2b51c497e9a2b9404174ac) (uVZ 0x7f1f0fad7e38e58281e0f1c6141f4dc097d961f8c041547c))
private abbrev JCw:=(jU 5280152 0x7e3c3d989e483b05cb87620b66265fbd2ffa2c)
private abbrev JCx:=(jU 5280153 0xfc787b5438483b05e8707220b6626fcc2ffa2c)
private abbrev JCy:=(jU 6394265 iZ)
private abbrev JCz:=(uKy (O5 iZ 3 2 0x400200000000007fde7))
private theorem bk {c:Context} {g:AZV} (i:Nat) (l:known c (follow g i false) ->False) (r:known c (follow g i true) ->False) (h:known c g):False:=
 (choose h i).elim l r
private def LL:RArray Lh:=(Pjc (l (q (a C1w ALP))) (l (q (a jVy ANQ))) Bbo (l (q (a (a jVt BKP) AT8))) (l (o Bne (q (a (a jV1 A4T) ArT)))) (l (q (a jV5 YL))) (l (q (a (a jV5 AT8) jVy))) (l (o (q (a jV3 ZA)) (q (a (a jV3 ArT) jVa)))) BVt (l (q (a (a (a jV0 ArT) YL) (v 8)))) (l (o BwD (q (a (a (a jV4 AT8) ZA) WI)))) (l (q (a AL2 Eem))) (l (q (a (a (a AL2 BKP) WI) jVX))) (l (o (q (a ARI E0U)) (q (a (a (a ARI A4T) (v 8)) jVm)))) (l (q (a AO1 WI))) (l FT4) (l (o (q (a ASO (v 8))) (q H0Q))) (l (q (a (a AOm AtY) (v 2)))) (l (q (a (a AOm jVV) (v 3)))) (l (o (q (a (a ASD AwX) sC)) (q (a (a ASD jVs) jVP)))) (l (q (a (a ALV AYV) (m 4 AtY)))) (l (q (a (a ALV (v 0)) AkV))) (l (o (q (a (a ARJ APW) H0R)) (q (a (a ARJ jVj) Amz)))) Dsu CtO (l (q (a (a jVv Avs) CT3))) (l (q (a CJN Bd4))) GuX H0T (l (q (a (v 4) Bd5))) (l JW2) (l (q (a H0U Aah))) (l (q (a (a B6z jVr) Ae8))) H0V GuY (l (q H0W)) H0X (l (q (a tG Ahn))) (l (q (a DAG A0Z))) (l (q (a (a H0U jVL) Agh))) (l (q (a (a (a B6z jVr) jVk) Asx))) (l (q Meh)) (l (q (a (a (a B6z jVo) jVN) Am0))) Asy BSm (l (q (a (a (a (v 8) jVX) CtP) AZ4))) (l (q (a (a (a WI jVm) CtQ) AS9))) (l (q (a (a AT8 AUz) BI8))) (l (q (a (a ArT AOu) BMm))) Bkr (l (q (a jVy BqA))) (l (q (a ALP jVu))) (l (q (a jVw jVt))) DTi GuZ C96 (l (q (a (a AOu AM2) jVj))) (l (q (a (a AUz jV6) (v 0)))) (l (q (a DI8 A8g))) (l (q (a C1x A6r))) (l (q (a (a jV5 (v 8)) jV7))) (l (q (a APW ASO))) (l (q H0Y)) (l (q (a E0V AkV))) (l (o D79 (q Gua))) (l (o D79 (q (a E0W ALV)))) BAS Dsv (l (q (a (v 3) jVu))) (l (q (a E0V Ak4))) (l (q (a (a (a Aie jVz) AMU) Ak4))) (l (q (a (a (a AdO jVu) AOQ) A5t))) (l (q (a (a (a (a (a Adp AUz) BI8) jVd) AMU) Ak4))) (l (q (a (a (a (a (a Adr AOu) BMm) jVw) AOQ) A5t))) (l (q (a (a (a (a (a (v 4) AUz) BI8) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY AOu) BMm) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) AUz) jV9) Avs) (v 8)) (v 2)))) (l (q (a (a (a (a (a kH AOu) jVv) Agg) WI) sC))) CT4 BqB BzY BwE (l F5V) BgR (l (o BgS Dsw)) (l (q (a jVv jVs))) (l (q (a jV9 jVV))) (l (q (a AS9 jVj))) (l (q (a AZ4 (v 0)))) (l (q (a (a jVw DI9) AUz))) (l (o D79 (q (a (a jVd Dfm) AOu)))) (l (q (a Agg AwX))) (l (q (a Avs AtY))) (l (q (a (a (a (a (a (m 15 jVu) (m (-20) ATs)) AMU) B25) CtQ) ANR))) (l (q (a (a (a (a jVu Ae9) WI) Bsy) (v 2)))) (l (q (a (a jV9 Agg) B26))) (l (q (a CZZ Bsz))) H0Z H0a (l (q (a jVY BRI))) H0b (l (o (q (a (a H0U Aah) jVf)) (q (a (a (a H0c jVL) Ab6) jVf)))) (l (o (q (a (a H0W jVM) jVf)) (q (a (a (a H0c tG) Ahn) jVf)))) (l (o (q (a (a (a H0U jVL) Agh) jVf)) (q (a (a (a FT5 jVL) Ab6) jVf)))) (l (o (q (a Meh jVf)) (q (a (a (a FT5 tG) Ahn) jVf)))) (l (q (a (a (a (a (a (a DJA jVd) Ae9) (v 9)) AMU) BzZ) jVp))) (l (o (q (a (a H0d jVN) Am0)) (q (a (a H0e tG) Af6)))) BXr DTk BgT CT5 Bbq E0Y Dfn DTm CZa (l (o (q (a jVq AvN)) (q (a C97 Aid)))) ENi Dfo ENj Dsx Dfp COu Dfr Eer (l JW6) (l H0f) (l (o (q (a jVN A0Z)) (q (a CA0 Ahn)))) (l H0h) (l H0j) (l Gub) (l (o (q (a AT9 jVw)) (q DTo))) (l JW7) (l (o (q (a (k 4) jVb)) (q (a AwY jVO)))) (l F5W) (l Mei) (l (o (q (a (a (a jVq jVr) jVk) Asx)) (q (a (a (a C97 jVc) jVL) Agh)))) (l F5X) JW8 (l (o (q FT7) (q Dsz))) (l (o (q H0m) (q Dfs))) (l (o (q (a (k 3) jVx)) (q (a Am1 jVW)))) JW9 (l Mej) (l Mek) (l H0n) (l F5Y) (l (o (q (a (a (a (a (a (a (a (a DJC WI) ANR) AVs) jVM) jVb) jVm) AOu) AS9)) (q (a (a (a (a (a (a (a (a sC (v 8)) AL3) AWd) jVo) jVO) jVX) AUz) AZ4)))) (l (o (q (a (k 80) jVe)) (q (a (k (-81)) (v 1))))) C11 JXA (l JXB) CJP JXC (l (o ENn (q (a jV2 AOu)))) (l Mel) (l H0o) (l (o (q (a (k 9) jVb)) (q (a BqD jVO)))) JXD JXE (l (o (q (a CJR jVo)) (q (a CZb jVM)))) (l Men) (l (o (q (a (k 6) jVx)) (q (a BRJ jVW)))) (l Meo) (l (o (q (a Bks jVg)) (q (a B60 jVT)))) (l (o (q (a (k 13) jVb)) (q (a CmT jVO)))) (l (o (q (a Bks jVb)) (q (a B60 jVO)))) (l H0p) (l (o (q (a B27 jVR)) (q (a CfU jVU)))) (l (o (q (a (k 16) jVo)) (q (a CmU jVM)))) (l (o (q (a Ds1 ANQ)) (q (a jVa ALP)))) (l (o (q (a (k 16) jVn)) (q (a CmU jVZ)))) (l Mep) (l (o (q (a (k 8) jVx)) (q (a BSn jVW)))) JXF (l Meq) (l Mer) (l Mes) (l (o (q (a (a (a (a (a BzX jVq) jVr) jVZ) jVh) jVO)) (q (a (a (a (a (a Ds2 vW) jVc) jVn) jVi) jVb)))) JXG (l MeX) (l MeY) (l (o (q (a (k 19) jVb)) (q (a D8D jVO)))) (l MeZ) JXH (l (o (q (a (k 21) jVb)) (q (a Ds0 jVO)))) (l Mea) (l (o (q (a (k 23) jVn)) (q (a C12 jVZ)))) JXI (l Meb) (l (o (q (a (k 23) jVb)) (q (a C12 jVO)))) (l Mec) (l (o (q (a CJT jVb)) (q (a CtU jVO)))) (l Med) (l (o (q (a (k 25) jVb)) (q (a DTp jVO)))) (l (o (q (a (k 26) jVg)) (q (a DJE jVT)))) (l (o (q (a (k 26) jVb)) (q (a DJE jVO)))) (l Mee) (l (o (q (a (k 29) jVn)) (q (a Dft jVZ)))) (l Mef) (l H0r) (l (o (q (a (a (a (a (a (a CZd jVQ) WI) jVM) jVb) jVv) AOu)) (q (a (a (a (a (a (a (v 2) (v 6)) (v 8)) jVo) jVO) jV9) AUz)))))
private def NT:=XO d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU].getD i JA) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uGA),(uC2),(uOz),(uJk),(uB0),(uAR),(uOH),(uE7),(uON),(uA2),(uFS),(uEY),(uEI),(uB1),(uFB),(uB2),(uFf),(uCE),(uDw),(uMP),(uOE),(uNh),(uKj),(uFJ),(uOD),(uCH),(uT5),(uEQ),(uGv),(uGs),(uTV),(uH6),(uBn),(uHy),(uGR),(uHo),(uMR),(uJT),(uHe),(uDM),(uCR),(uIo),(uMc),(uHA),(uC3),(uHw),(uGu),(uIp),(uC7),(uCS),(uCu),(uHi),(uFC),(uBj),(uBS),(uKx),(uBp),(uEU),(uE1),(uKD),(uGq),(uRV),(uVT),(uId),(uBd),(uO3),(uBC),(uCo),(uMB),(uY6),(uFD),(uAT),(uMd),(uG9),(uUt),(uDP),(uNu),(uJw),(uEZ),(uLY),(uGw),(uLD),(uMT),(uQo),(uNw),(uDv)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 7 5 7
private theorem PL {c:Context} (h:known c (follow (follow (follow LL.get 101 false) 22 false) 83 false)):False:=
 Gap74.udp (d 78 (d 102 (d 65 (NT 0x33b604f4dcb8a7c9e3d1a8494a40e8a1a47d23691927ba1008217b1c3305f689f2fef5eac9f439bd8126ad591ba4481049224086fc3d7c798747f8c3811f789faa7c93f008d3e16a5331229c53a2d13c6382701c327dd30ce19de3c20c8a4c4001c4d16c09e9bb6f93c7a351129481d14348fa46d2325f724142f6385e1fed08711eb2c8453c3c2c228f86a2e8e8868218c304d9a3b003d07e38388d4c07803eb6e4f41648900670141b8d6f13f0785c853e49f80469f0392998914e29d16a4e09c74fba619c301c784191498800389de7e34ad3f1fccf8d3b365747e3e4e93641f3efb3ca9ad04ae90c42f27cafbe5d05c13e40d09e0bb27114815cf620b8116313f9f931faf022bf10f0271810341412104f0054c9500848062092a153a1c46780ac1f03a1adb027a6e1c93e4f1e8d424a5207450d23e91b48cab91c80410bd8e1982e140ea6b6c09e9b9714f93c7a351129481d14348fa46d2326e574142f6386207850278f1e9d325807269532d48f00526b0e8ce2409f4a99ebc60a0252a1b00e27) (d 107 JA (d 104 (d 7 (NT 0x1b149cc548069bebf46ecdf139374862d09c1bb30374e2a0ea84cba50c432ce4e6c6cbc580518997f444623efd7d2f6bf272c9582b098664193022c8e14baccd0f4697100101406572e43c25efd1bb37c4e4dd218b42706ecc0dd38a83aa132e94310919c9cd8d978b00a321c4021f82d0688398aefafd1bb37c4e4dd1d895376606ebc441d1c0899749988659c9cd8d978b01a3132fe888a478bf46ecdf13937476254dd981baf11074702265d26621233939b1b2f1603464388043ef5f57f4b76b7c5788705b85f8f70b8ac88efe665b445ca12b38c6e37058afeb90089354888e3ff172730bd9f4fd1f67e36e1d0fa3971c49716a4df2c3488843b164fd5c0042e0b0763b8b67a7d1ecf88970d1a689a00a8aa792ca1d14b2ba0a2b885e37919fcf2737413e003415c7313861435019dd331022445f4fc1112f574044d5910f8672f4bb5f1ecb0c82e484d0345532d261639de188f875410b45f7dde976bed0f05c460658c522ceb996b34914ef0c9fd510b8579e13f3a752647c0191918a1f2190990a149cd1a1b87a78f10ff630cc4fda8f27e74ea49c0191d89c8642642852734686e1e9e3c43af630c44fde17de8af4bd9ec2d34cd342c84599327d9530080fd79fa8d8d1c70d00f1a23) (NT 0x6a0d7210737417d7fc7ebd9e877625c9a138498d8f7163dc7d8722ffcc7a1fa45d97981f65dc880bbf5255a8a1fe11f2f1fea6839dc444c413d03723d838b9fcc0c890f6347621b2de77a3bba773f678d23a4f02184e65073a33e90d51c651ee0713c7f90c96511cfd1e021acfbc677abf72d0682f9050bc22cb84445e9e8e51a02c8b3f7e7e18f8745344383df38837383793e0825a17727779000d65791c0e222da08a1d0287777e0938dbe3c1c88a503d01f9b8b97cbe078793dca3437bc0d01147038917237f9ae4a22f8e4142686c3701c517f4d39f4ecd7a3f0660b98126c49700644a79f9e7e3efc1052b043757d4aec9ac5f47e07df934f093a3f0e9c3b733b82619a4f3f63efbba049d44c876abf1735a516f4f5e734572bb9343c1703d30d0f5f2d13810ff0e2ee3854a7937de27a3d9f0d33530c813d7f2c43b9e7e8e2de3852a3f51379d71cc27a0a447c14c727a43021fc36e38489fa272f37a727628d0a2823c0d27c83408fe34e384c9bf53dbf7e7c9f79fe26c0fda64a6514a3c1f389798eff8e2dccb14be5c86e97a8f8bf3ff1f33452d1a07451d4d03143389b86890c98820a1fcc4c56c38a8887c93a0f5ff5ccf57f4ff3f4fa347c53c2f777c2e4fb2e0172fc0cf4507032398cc67ff3f797cd2e8000260201b8ac8fc3f489fd2d91d6cf78cf827913a841e8877379380ea2789b0e7c920c18d347727a79f9d893b3f707720d348d359c248620d0d8ca03bfdff9fa789a383a7a3f83990987992b918da189a79fcf9f8bdf9112fd88768bef7f6a64fd1fe73f1e8696664a44e4fc393af81fb53b0f4f3f7ee3e2aa5d49450a07a58da88e47ec3f47d9fc5e1f03e69b698040a63c632a0261f1c8791708501311f86a879ff4878689c8e501800fefc682ec1058fe0e273381bf3c6353fca79cc8761341fb0182c0cb389683f16c1073506f3ff2ff47f2fe17ed9fe9b3e23a99bf195e13ead24eb80ba3e0c9bb0c9cfcfcfafeddc0be5c0fecfe800098101b8b47ff2745cbf57ee5a97c8285d11a5c22a2fa9a392680b22dfc0c87c3aa88687bf5254244e8964fc7e389f67f1b8747427e44094a9fc92d08cfcd8b02cf02251a67c87477bf47d9fc5e1b193a336045a73024f8312a4221d8b2e2002304242211f87273f20aafad5e8bbd177ad499404194881ad6fd40b84f96a1ee4f1ad4223a68cd23933a3577741f921ae38a06fef192fd4fde5d05c13e40d09e0bb27114815cf620b8116313dbdf931faf022bf10f427df7f2729ac8089a867a082284f58d11c088010493dbcc9f93d7101465710ecd7e408e69ee8797e7db8dc6e9ec4d39a4622e0444ec9f53861a1ec14aa19a7f3d9690e0cfea4a80808e40558942204083402133f34281088c7272378f1e9f135991a2e21ea00c3c0113e33c4909cbf168ce1c3bb891c5c86f50091e5b7cf29080b7208fcf884609f1ff13f10762443c4234f0805e83973f3068d0e8d07d10e4af7cfd0d94f1fe26a98ec1027c9f240881f032cfc8297869a99840f0d4a7de32beafc60c1b502f88142f399704422f4f22c9190a347ebd7fa1c893221c13e57)) (NT 0x373793e06e5a17727779000d64109c8e071116d0650287777e0938dbe3c1c88a503d01f908283aba0b97eafdcb52f9050da2b4d8452457a7a38fc5916fe0643f1c317bd0214920a3100920896011206252484bc8fe02479cb4fd8987d1f3f2f0d89125504524be3d3e18ff864571c2d77dbdba374dcfed13854d27143d07112d1b27e93d454fec0c4ff1c3303c8f7688e91cfc9e1b854942390715130913335234f5153fc0411f9f9a1c3a75dbd5fac9a602f8814370ab36089222bd3c8b1fd1a3f7e7e0fb1c3373f637a5e9beaa69c60df92a000dfc1590e08e5405420d4a05f562426139139fb8f06c0e006c12cdeb1c2406a605401f93983ba283e5fabe34c3408be405c2a87d2e11517d4d44d01645dc9e0643e1d5443871d018847416c0a6ffa92d62f88edfdbeafde2de4b0be723f026ce4d7a4253b21871fcbbcb0e548874db8ab3d3e8f67c5b0d0f472c62163a92f2864043ba293f0e49f8622b8d1067d3f467667c47857174da2cce07178a998b9038b9903567d8cc665f10805184c5fc888ad7b15d9e9f4b8c8f88a71505c913401514f2d4d1fe8e00096af04ae590d5a72345c1bc113c4102089e2090036a400933ebe3f4af97b3b164662e884d9327b5418687b00203ebcfa9b3467b2d21c15e3ecb27a3d9f0d14cd248b393f2835041f9e7e8e2ccfe816b2e2fc38b7a727261602fc61685338cdc189918afa7993ec6c7ee66ec4fd8e1db1e4db4f49e93d41864d3c19e458c90222c9e6689ce1c5468fd3d93b13d7c21db0fcefbaeb1c2ebd60b9352af8eabd6196995e9d85e8cba5cff0f6e3c879fc61e2fe2d)))) (NT 0x35b608388239b787e7e7e3c3c8b974aa1ebe244a5e792583868513173d1c440ecf3c78d41424a804001e827bbba87dc3df3e7c7a91e7197a8134e4f8ca2058f8252b3c9a5086e7c8b4368de28d6fda8bfe0fd79fa8dd0dd38027a3d8388a0bdb2b908e810a9002ab7e1fd9898788fcb0323132fd08410d110ac03bff4bf9f2f93c1e034f81c76530424d862f058852666579206a0515a7a3f05f630180c1622f930190c465fa88494d120be038bcf47675f850502d10df28012c8f089f3e2884b17c1fc9f8fd1f67f1b8747423f2204a134fe457851a57e6c581169fe3c0f90e49fff8bf46b66bdf42a8d13ee4b25844865fd1482ca71395cfe0a4b1583c4af3f641022717cffcfd1455281d350cf410449c51a7b90b28a93d79f1fa7c70cc0f63c1c93c67ecbebe5f13809656a71203c8e2da388963445112c543a4f781c56c311afc8cf497b398ff8e2643f1fcba5f9f4f91c4a3e39101e476a1cca1a429942a1d273c0e4b1b0c862efa47f12f1e38857ec626c2fbdd42af5d3911c30a2e0a8a3954f804c12ba7843b8e061352e1700f3c4202888034a4806c1fcc46df645f4f964763c3a53a4c6872429aff0638518042be9ec58fb8e1bc0f05d8f689cafd7cbeb22165d7a844ccab626af09a9525e85e63e2d165f2bcf84ba3f1876ffd17628fab51ea8f947aa2360e544b392ec9feca887aa07d4a27ec2a347761448eecdd8ba8f26a3c9a89512f1f1852094c8ba03f751f3ea3c7a8f547ca3d511b0734659c9764ff65443d503ea51352151a3bb14647766ecfd44a88510f1f1852094c8b603b5fe9fd889918813a9f93014e13d5e27e3ccd4c8e207e187f030a627e7e03e2cc7100872faaf72c42160ac05050cc264132114915a9e8018fc5917715e7e18fc70e90fab63cafcafe57ed7054950f226b957e1cb4f5cd72552045407041d39cb2b920e9a269613845d5f97ae1f5dacd1169f70233)) (NT 0x3608293b28f20d73743f2ff1f9f5f6093a3f062c5831e7158310c445eff4e43e4004842662f872aff066756e15a8bf47d9fbfc0a1f8e5c7122c0b9e6d7a142247bb164e5fb2c293c88735bf77b2f3c74463113381f39133a54f021b11f90371820494b05c03afcaa39faf3f5b2b27044f47b0711132276cae443a8230abf1cc4c8e490123132fe888847f73e715e79e8f2aa589224d91c264c5c0f209711dfd241b20081222f86d57bfcb88fe7f9789a795938225b18d839810dd9ab900fa18daa7e79991c901219389af88953f5183ebbd3e7e584931a6531a2cbd8b922a02bfa7b200810be88208d0d87003ad174fdbf47d9fbfc321f8e5c7122c38f38bc18c1a844bf762d0004844cc5f0f29fdf3fa3766f89c9ba2f1911c1bbe06e8dc31e84ef28da6c844f3b1e3c87ce0c98b2f8d911a4f0ee6a0de9e5d3d65e72e48322192181881317d8938444bf14121053bc70501a960dc07bea3d33b67d744b194b1911a0d10964bf929b144a5f7920500b16fc70e297e82e57abe87acf42f9050ca234b84545f534724d01645bb8390f875510dd0fcceaee3f3d7cfa3e5a3f1e1d0be625c742e4bd27c38a166420b7f64c1bd70010ab10f68f23f2f5ff97c4e823ad93c109b2199c760f621d995e202fa244eaafcf398de4c064312002aff113287ee8a9fd7f93cdeb32991c049723acc0e21499914e4216814569e9f8e31197c4804421117da223cff24e8af9fd1fb3fc6f0dc0fce4f62cd835263e846d0c87e3cb95f064a2cc9c874c3f32fcfd1f67d7f8643e8e5c7125d40f3e0c70d269762c9f900101052e1b0723b8dfd3f49f69fc8733245822c278998c2653048acce84527ac3250f31995c48044408c24092b9bc89d23cdeca34011cdbd3c2f9fb31f99b5c9ca328c91e1a220c3af664c20447900a8abe383430b779e448a0c025342380f7f47e678f679b2f934b8674690f89211a29799e279605b1f60b2b2ffa8988b96fcfb22da244efd1c8b95eafa1eb3d0be414328ad2e01517a7a38809802c8b770721f3e1221c21f3733aa0bb9f72f3e3d48d38c5d1f402692d3e1288163e094fd486e7c8b4319bdf9a2c9e7d1f2d1af0e3f26c83274fe48301f7820c57e9ecdccfe23643899c72bcf47675f48a08a4a024168f42c8cee112f1c278bfba2bcc4ecf4e8e460050a286080d27c834095e9e34e38532fc911f9fd7cfedb4e03d0e416108cc21d27bc82b1068b4ee71391d3f11882390f2571bd376df7a2b1a8c4b4a1ae169e4fd250d57173bb0b12f9fd40c80fe63a35be7f46ecdf1393745e3270377c0dd1b863d09de51b4d9089e763c790f9c193165f1b222c9e6fe9fa4fb4fe4399922c1164c26630994c122b33a1149eb0c943cc665712011102309024ae6f226c8fbf4df6dfc978a71826e959b60d8c62f0a692aee0d8c4c689a776c5b247918064950e2247f3c9f9c3dcc991f00647a143e432132142939a3535f3fec60e425261a00e4fce1ee64c8f80323d04e3e432132142939a3535f3fec60e425261a80e55)) h (by decide+kernel)
private def iU:=XO d (fun i=>[JV,JT,JA,JW,JX,JZ,JY,Ja,Jb,Jc,JK,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Js,Jt,Ju,Jv,Jw].getD i JV) (fun i=>[(uBs),(uF0),(uBY),(uF6),(uQl),((fun t=>jU (t%268435456) (t>>>28))),(uDP),(uSI),(uHM),(uId),(uHk),(uHi),(uNw),(uH7),(uHH),(uA2),(uD2),(uIa),(uEN),(uQY),(uB),(uCk),(uDU),(uC0),(uMd),(uXx),(uKx),(uHz),(s 4 8 28),(ua0),(uX5),(uAQ),(uaQ),(uDe),(uQe),(uNt),(uCu),(uFJ),(uGq),(uWN),(uFU),(uM),(uCa),(uOS),(s 5 9 21),(uGr),(uGs),(uKv),(uQQ),(uGK),(uDu),(uFZ),(uVX),(uCS),(uKw),(uE6),(uDi),(uaj),(uWP),(uBx),(uAz),(uLh),(uA9),(uDw),(uIp),(uFd),(uDV),(uHB),(uJm),(uMv),(uB3),(uBp),(uB1),(uZv),(uYh),(uOM),(uTJ),(uYZ),(uQH),(uEO),(uSV),(uF5),(uVT),(uOD),(uVq),(uFj),(uMB),(uWG),(uJd),(uaY),(uHm),(uN1),(uVs),(uVc),(uZf),(uVb),(uWT),(uVU),(uTN),(uDt),(uVv),(uYv),(uOi),(uam),(uaa),(s 6 8 12),(uN4),(uF9),(uIh),(uBn),(uNu),(uBj),(uQK),(uGz),(uEQ),(uAX),(uJl),(uOC),(uaC),(uQL),(uDO),(uSR),(uIH),(uB2),(uCE),(uZZ),(uJ2),(uGx),(uGu),(uZh),(uCY),(uQg),(uSW),(uCo),(uS7),(uG3),(uKD),(uEj),(uGP),(uHf),(uCr),(uIx),(s 5 9 23),(uYt),(uM8),(uY9),(uVw),(uHE),(uNx)].getD i (uBs)) (uBs) 8 5 8
private theorem PR {c:Context} (h:known c (follow (follow (follow LL.get 101 false) 22 false) 83 true)):False:=
 Gap74.udp (d 108 (iU 0x4e4fa87d30c17a5042744f1a604428693a144c00094517b33e5f186607d98da3789f565624123fb1505486b190511291b27a85a080818a8aadaa7b20322fc70fc0bbc3eb2c404755ca0a2b0f2b94114915d3d05c63f2c97753d867e386a03d5f5f2f9546aa8f2c07a23e14ca3cd424292a8141369ef047898fc8e48e7ff357b399ff1c4800e07) (d 111 (d 13 (d 7 (d 78 (iU 0x198e6710a97e3e8f67cf5ce1a2f315c238cae8bc1720932115cf68a08bf5d0511b887819ddc3ed59e7a3ca8eb9c343e229ac45725e0b904d908fe920fd741426e21b85f7ee4f4d5d40134472044d53102043f3f53fd5c01201010b42bb880bb97b9d3d74b94a9a64a22a64629a424d8027d0648688f448195e042ba643909e27f794f59ad44f0352a09f1e227a589cde037d8994487ea3f4feacfdeaea052456a22204773390587a39d1d5de6147c497a8955d6e0f628d1e013d5e1478a443107e509e8ec9a45e240a7483c8a1c873644493d79f83e572050814221a037710172587d1cf479f96a2681e52320caf31c46d47c243abc2951c8284d4c86c0bc843e3b26821a3f4507f06247e98b360d3c80fc55099e9e8f7e0fabf0e8130139444204e15) (d 102 (d 115 (d 114 JT (d 120 (d 16 (uH7 0x6fe29e37f8edfa6fd368b3c61c1a33fb36c1b1ac4c12d13537c363f352de6fbdc1b22bc8c0322654852ae539) (uHH 0x2fe37c5fe3afd2fd2d13f14e0b33e66b058bc422742297c2c74d16f2fbb82cbe2201210ac1157379)) (d 107 JA (d 82 (uA2 0x7ddcf67ed0b1a618fd044247e9e508821d148f57004551) (d 121 (iU 0x1c5f83f9063df8fb1fbc0460b8e9db831624a00647cab167476c580891bae40a2562208c71033be9f74fafc9f4f9e5126d33674e4790491e55f50da5ebee982ae9a08895bb43d17ef6405a6a501c53be0fd1fd993f71f1f1fb86a583a3b38189889ab11b92b0a1cc4c0c9f030140284a9e44216efc7dc7edf27e3f1449b4cd9d391e41247957d4368bf5ec1574d0444adda1d8af543d1ec80b4d4a038a77c338fe39797f7e7e4fdb26266491c81f6449f024c10d12c547d09eac3f1fef0642efc950aae2e41c668805105e2febf2e5e9d7d5f3e5e25ba9542f1fa244dcc8b2864a8da8b97c466d50ecd8b24e7d52852bb22609ffd5e7cfa3eba648669ab061f4d0fa2a601248d91769999f5fc3d8f9430e44b9736b97a35e5cfa72550b268985414ecb130dc972cae1159686223c6e37d1dbd379fabc6106e747565186c5c451d4dd14e647e869179fb930315f444010e15) (d 123 JW (d 125 (iU 0x1f8fe487d487d90fdf141df929248f24990990890a00113cd17013931a93cb91a99080d11d3b13813cc3c1f5017243df249b121ef500502ba091b87bc027f93f9c477de463c66666264c5742024c64f646660246ec2057107d4423c9f93f4c66c4fbd010ae24511decec5c3c5c1c33231a221b06513401230112e6021363bc532304a303a610e073b405e7ebb5eae1791429a45505d0f00a0053b96119a47c50657822b9643701e202fe17e17eae9f4f2f82fa3d813e11c0be5a18d958b8b0fa328bd08f2a3ec2cbc7ec580a572791306f8fc1f07d5f278f03d1d017058d144524514545729847a0963f4800ae887235c487e487e941dfc944926492908484c0024f322e013a55d32e35720d08e9dc4e04f30783f501a43e7925a42bea00502bd0446319e0d) (d 113 (d 128 (iU 0x67084b060f018189188e04488c4021110ad04561b2130a4011228603a3087243d502017f97f397e72fa5f7c5e13df45705e7f872665c5932e48d91717c236d4fafe3b362cf9f2501558bd140838bfcbf9c5f397d2fbe2f096ea2a82f3f44937322ca192a6d4b8be11b6a7d7f1d9b1644efaa50aaec8a041e749084f0f4e40c1fe07) (d 129 (jU 13933084 0x487c487f9c5077f251249924a42121300089e645c0274aba65c6ae41a11d3b89c04f30783f501921f121f849690afa80140af411) (d 130 (d 104 (uQe 0x5f97ede3cfacaf8be5d61e9721aaa5c4ea2673544293bb8434a3714b5958695c444ad1d) (uNt 0x17e6bb7beb8ba728a72550b5c1f81402bb2c4c6e5ebaf286ae12b2d)) (d 84 (uCu 0x224110411705142c59) (d 131 (uFJ 0x79c3c68182a06381838084404e6274c798) (d 110 (iU 0x8433a7c17eaecfbe9ea79f2a4a1d2524279ec7c842aec9c9306e91a7d3ebca916ae852b2b4453ef0c8844b2b89c55088360621110242109398041331d51460353042d3df14504c884712f01279e2d1c952084064444f2432440a40a581a02088022a090aa080ad08e8142a40302cf22d280ad1084ea071df936dc57f45fa799c0fe6f5287c0bc06e5a290b0309269058983ac6d8ca1b343f5b15b3018a19889675f22ff93a2664726f27b241123f3abc1e33328fe553a841b5997fe05f6972788042b9444539f01200940a432a50079c78c499c0822b92939cf23be9709be5f6787e1e359d1d21837e97002ba2171af23fffc4e18c1722ef9736540f5b168cb8511757274ae820ddabaf8f82f69e9e81215a2221bf8d47a41229238105282b97fef49967e3e08fdf848f46298f5e00ad2119b764a4e71caefa5c26f97d9e1f878d6747486176b8015d10b4d7c988fffe50bce7c5936607cfcab0630eed129f06d9f3fe7c0bb3e9e4095d88720dda1f4fa5c1fee387e5232144e3194a0497e53bbecfa3890f8e0a135321b02f100fc1fb9754ff1f380fc60c38b023c7991860a8963f06a042f086469df87e7e6eccf40fa3e08a48068259a51aca8431f0caea1c2e33e203f07f8bc7ce3c787061c5811e5c88c30544a8fce3d6085e106102190dc178fc3f6799e9a78e08a48068298a51aca8415cfa7a797d4385e65c9f89fe4fd391e4178999913f15c885215d5995c09c8899dc40ae8f4225f3213913813b3c0415c4645031e4fccff9e23c413c4663198cc2682b90829069b118cc02233b84057475084c9f49fc1b09ebe80415e22291578e083f0ff07e2fe1f3f3d43c639609e196786298c2a4bb9fdcb1c34f085fc41c468784005efc3fc1f933d3543c229201a016b30b18c6b2a10773fa963864f50e1b187107efbf97e3e7c7e738ce75847e3278d611e1b0ba9667dfc8fdc42fc86c5fc7e7efd4cf4d1c70c514900d017304b08d65420ce7cfd11edea1c342ee207dbf49fc797e7f9e39638e582786b96098c2a4a5cf9c47b78417f10d86b8fb7ea47bf3f4d1cb1452403405d4b08d654212e7ca23dbd438645bc6531381c45088360621110242109398041331d5146035304302cf0ebf2fe5c79f595f57eb8ba5c86aa97134899ca18b24293bb8434a37143595859695c444ad1d128af93f53fc388f104f1198c663309a0ae420a41a6c46330088cee1015d1d421327d27f06c27afa01057888a455d40989ccb80394f7f4299df8f5cbe7ef97d945e36393c990224897f9464dd2fac0972ba0457a21b947105f97f865f4e5f4be7c5e13df45705e3fc389997164cb921b21717c2336a3ebf4766c59f1f25014ac5e8a44fefcbfc317a72fa5f3e2f096ea2a82f1fa244dcc8b2864a8da8b8be119b51f5fa3b362c89cfaa50a57645227e7c75e1dbc403703c088739790ce081261c1102f100fc101f23f63e71e5c18716047a91860a8953f1eb042f0830914b86a0bdf880fa3f5e9ab8229201a0b251aca8429d3cbea1c2926e51) (iU 0x8965708c4c550883652220484212730080673aa28c06a6085a7be1508673c7a5de4f3b106f208939d3e886783895e1d0c8d47a40e091492592e940814bfa69302727d14c717f157479c91c539350c00fc5c7f83f4a0015d10411b180dc17a53b328b4d2608529d9a4c10d8de9f5a5c6f13286ab21c6206e585d73fe6c7820518885a0bce89e827078b8cf905a2146264268841938a4c2844c00ab1320b0411e2a54f9d5025058838918e8980be6061f97fef4a98f1e81fbf091e43e298f5e00ad2131b71617ead2fb44728e47432569151792b0286056c04467b1b1fd1c9e5f64c70721b1510c17a7c9cffb5792a2773a2746aea2f8987a5f273b42b82a7c54be764ebc5415565688093d0375a980714ed07f57dfbf5a0f0fe688a42622a25842963f16f689e7c3f67e8f19178717610f06b880fc3f3feafa8d381f476146964a25098122180936df60c98fc1052ac43848ff87e7fdaed381f476146964a2509812258ab6fb064c7e50e1823f1017e2ff9ee8b4b8dd562b098ccaa93139cc0e611188984ab37af9b97d6671f88845f5888a8dcfc3f87b4e3d58b0a34b25127c09812258ab1bcf9e2fb361f921c1866c603b05e67292c4b944bcd2f790389370c1b85c660721804627d1a738d4be5f80c50662124452c2302f1f8fcbf573e7d9e4f93e1f513706264cd9319049db04d1b436586495b0caf90f84ba7ecff9c473ef23230f99989898ae84044c627b233301233b0815c40fa8843ca793f5e27af40415c48a28be38203f0fedabc5e441723e7fc04cd21500e81620c40910c1693c0fcfd1d8b062c7e08802bd111d13bf0fefb5da711f3fe146964a0588310244b1568f3f4762c18b1f94386e81c402fcfefe5ee8b4b9dc562b058cc66554980d2613258044622612acfebe7f71ba9c7e22117d6225a1ffcfdfdfb4e7c58b06346964a05385260048962acfe7cff8f563f2870dcff8e5f8fe59f3ecf27ee2f5137062646c98c824ed8268da1b2c324ad8657c87625ffcff86273fcb0f679e392846a044c8985d278049d902310fc171fc7f26c6c3ebe08561342064a784f05ece7b6bf248f5fac42195fbb4f4188337d858a958ffcc429e6c5f91fa2f16447573034f57111d0b880733f0ff0e3f1931e23e7fc28d2c940b1062048962ad1e7e8ec583123f244bfc44041e399f87faf69c47cff851a59281620c40912c55a3cfd1d8b062c7e50e1c207102fd5ff7ba2d2e77158ac16331995526333984c96011188984ab7f5f7f73b99cfc4425f588394d0e89e0bdfa7f3ed39f162c18d1a5928d3e1498012258ab3f9f3fe7cd8fca1c363fe47))))))) (iU 0x19c3f3cb97e57d3e4fb285e1b1d3c9902248aff28c9babb025d5d0257a21c27f934d2002015373e3ee6cd88e509a0a13109991404476a04a8cecbf26448bd3d07213160f417c0a61393e2fc7f8e2fe2809a0f39238ec26a03c8e2ec7f630802094002ba21c277955d75f6d91cc2d162622668c089dd82d99d9fcb1820098905c0bcbb7af5f76e473a6a2f099da18fe3bb9fcd8c244df18f4f84ff2d221124824a2b100012c9a1b10045c0015809c864f11127ee406a201294223267fe8fe7c14f7e3e47dff01182e3a76e0c589280191f2ac4fcfe13b62c0448dd720512b11192fd336fffd73fbd3e9f27c1791d4a1389d13e6868126fc5087eac36999950aab5688025c75fffc1fdcb76262b131599d447509d4020194fc3dad3a80ea1580dbeaf684428cf913b76eb0585a41f020fd20fc43128a606405e11))))))))) (d 152 (jU 4268820 0x527ce71e9c281266c4b11a0c207201179e287a7) (d 114 JT (d 4 (d 82 (uSV 0xd8fa33e3d9e313423e84891fc3f584136d0a7e1e913) (d 16 (jU 5284499 0x3f31d60123b4334a1004fe71dc708e60cf0) (d 65 (jU 4268814 0x527be71ebc096fd0880e4022f3b58f) (d 120 (uF5 0x7c9bb1fa33f1f893f1cdc824223ec3fae28332f87b053f86d513) (d 84 (uVT 0x371fa33f1f664c1ee72b4a2e208f1e3cc8f306ede34fd05c40b8fb59) (d 124 (jU 7410208 0x7f1bb8ff19fc7f6b1fa2307d7c9eb094b8821e78fc3e0b87758fde1e69fd0b882e1f0bd9) (d 121 (d 103 Jd (uOD 0x789db4ebdf2e449ec59b88120847cc3ed5890a61f8b98157e19a913)) (d 103 (d 126 (uFZ 0x59efe3f7f4d2c35c4009e3ea09dc0ca50413e9eb6127e4) (d 128 (iU 0x1fcd07af67a70782342a4111f2840ece74f101f3f40955bbd9f4ff1fce6f38fa3eff4d099c9b36c32492e103c7f5c303799fc6cb0c9fa0b840bf4d320e324402582f1d8cfe9fd7fc750a26e5c38d90217f0f139e9cb853b244289d48fddf874fa130fd578d681f8febbe79f5df8fd31f673a461d5c7a63e1e25461c79f8e85c6739fccb99c6f4013105f45ec83089118a60bff87e1fab374e3e0fa369a1339d9245c20787f5c30376d868fd02e1017e9a643e54e0b) (d 129 (uWG 0x75bcfe0ffd3fc50d2742022f185c39382b909002b23f1a23f88fe783a7e154) (d 130 (d 104 (jU 6392470 0x356fcfdb6699f1f2d91e716c39189623bc2f0b8cdec1b1dce5c9) (jU 5280410 0x1f6678f3cb9e1e4ea6a49076f0431c91482c991ea175601fa9)) (d 133 (uJd 0x1fa7fdcbcf1ec79c70cf21635d32c12502172c49d73efc7b1ecf914217f1) (d 132 (jU 7443104 oJ) (d 135 (uFj 0x3a19fe7fc73fa352a1ee9c6c810bf87d8f4e5c29d922145e4b8fe8fd3f874fa13) (d 134 (uF5 0x3437e3f96cd39f4fdcaf8e2fc3ca698477d705c335d9619773cb93) (d 142 (uKx 0x1f9fbf972e9e3c8f78e19e42c69ae5824a042e5893575e9e3e9f228417f1) (d 141 (jU 7443104 (KB oJ 260 0x9)) (d 143 (uaY 0x711cfe5ff1f51537170762025f3138f2717051dc888285f25a3f97fc1c9fa4) (d 144 (uHm 0xc7df8ff7b34e7d3e4f91f1c9ca698477d705c335d9619773cb93) (d 145 (uN1 0x7e3fe65d38f4797ceb42cced4898817d649a33e8f5f879f417105f9) (d 146 (d 104 (uEN 0x3f1ff76e9cf87d1b4d1339d9245c20787f5c306edb0d3f40b8405fa699) (jU 4235924 0x1f9ed9381d0982d0041c38a000b8798df0f084)) (d 150 (uB 0x40dd6a6) (d 155 (uQH 0x7e957f173f514f1c34c401731e32c504770329410d0fcfe1e227e4) (d 127 (d 156 (d 113 (d 157 (uVs 0x1fe757fa3d3a3c787640947d9381f5c7851dd120152f9f8feb0f8e4f8ac) (uVc 0xfc3fa3b7279f27c7fc99131d1b306244a8203cf970606d5ec58317e42820bc9931)) (jU 6396705 0x3f0fe7edcbf1f9f67ef2644c746cc18912a080f3e5c181b479f6c58317e42820bc9931)) (d 158 (uB 0x40538ff) (d 159 (jU 8526618 0xfe1ff5d2f3f91d4d45c9d88097cec3c9c5c14772220a17c7e8fe47e95bc1c9fa4) (d 160 (jU 6394646 0x3f1f8db49b3273e9f13e23e389ca69843beb82e195765865da79713) (d 161 (jU 6365977 0xfc1fd9e5e4788f5c38b10b0dc892020b8b09383e23ef19f10a085e1) (d 162 (jU 7447324 0x1fc0fe1f3fb179e1e76262a06e21250201e36261a91f0eb60621f1050205e561) (d 163 (jU 8526618 0xfe1fe4f751c7f5454dc5c1d88097cc4e3c9c5c14772220a17d48ff07fbc1c9fa4) (d 164 (d 113 (d 165 (jU 8526617 0xfe9fe4f75dd4d45c5c1d88097cc4e3c9c5c14772220a17c7e8ff15bc1c9fa4) (uZf 0xfc7e5ed26cc9cfa7ee2be385f83ca69843beb82e195765865da79713)) (uVb 0x1f87e57693b32fc7e7d9f1c57e1d799264c10efcb8170651e7db160c5da7cbc)) (d 166 (uQH 0x1f97f872e4f1e47bc70cf21634d72c12502172c4995d793c7d3e450817f1) (d 167 (uVc 0xfc3fcbb7279f27c7fc99131d1b306244a8203cf970606d5ec58317e42820bc9931) (d 168 (jU 6365976 0x7e0ff94befe10a4cd84009ca81700c5140813e290fce089fc4) (d 169 (d 104 (jU 6392598 0xfcfcfb49664cf8f8b623ce16c1c8c25887782f0b8caf606c769cb89) (jU 5315358 0x3f277cbf89ef87e68793d2e0d78e781eb244714f468c0b53e39be40102047cb1)) (d 170 (d 171 (jU 6365978 0x7e181febe5e4788f3c39f04dc189385c186093a1ee7cc799f1001010d) (d 172 (d 113 (d 173 (jU 6365977 0x3f2c07e9f3f65e4798f5c588586e4e080e3c5847a5e3cf19f10a082e7) (jU 6363927 0x7e0fa7d5dd34311f1005cf5411dc0ca50463f16c227e4)) (jU 5317407 0x7c1f048fa93d517dcf33c3461c1af023140f0618180d41879a14085da0010164)) (iU 0x2b95eb138acd6cb55a2e172ba5e2f576bf3dfc3dfc5b49b35f8f9f0f3f711f1c4e534c21df5c170ca39f0f65865da797130619318114178fc5fa1fb6f2f23c479e1cf826e0c49c2e0c3049d0f73e63ccf88008086830918d0840bcfc7f1ed26cc9cfa7c4f88f8e2729a610efae0b8655d9619769e5c4c1864c583e05ed7f07fc91fd27af93e27d07b611e03d3360c48170f0c2340981b4087e1c185dd000e4d01848c744c05e3f07fbb6f2e2fdc798f1c39f04dc189385c186093a3ec7c0798f33e2002021a0c246382302ffb7c9e91ea4ea97c7e7b3d6d8e1a6d8260ae1e18c181b019cf68a08ba570040b40511b20120179f83f9db79791e23cf0e7c1107c60c49c2e0c3049d0f73e23d4f88008086830918d8860bd89f93f8db79717ee3c479e1cf826e0c49c2e0c3049d2f63e83ccf88008086830918d8860bcbf9bfe4da3d2f775f95fc2f91d260be4f595cae11561314be0ce48a0b61371843dc6e17199962b0b20c0fcb705962f648366b45aadd70b95d2ed18bd5f324e49fbdeb23d74bd7e479ce714c4704d1ce6904d1cf9ce53104434288a54c27e531ac574fcbca739cd0e4a5288a1bc20c6c7c6205e3f0fd2fb6e5c9e3d8f38e19e42c6ba65824a042e58932b9f1f8f63d9f22840de0c2363a2382f2fe6fe874da3d2e5fbfc5d7ed7e8be474982f93d6572b845584c52f83392282d84dc60cebf771b85c66658ac2c8303f2dc0829b201a417de2f57cbf6030584c3623158cc73dc85fc5fc5fdbe9b47a5eeebf6bf45f23a4c17c9eb2b95c22ac26297c19c91416c26e30675fbb8dc2e3332c56164181f96e0414d900ce0bf24e67eb74f8fcae8fbaee4f64f331984d1ce4a6268e78b17399884468a252cc27e662572b93f13e13da1ca9544a1bc20a6c7c6105efc1fcbdfbb47dadfe3d583f83e27cd89938783a48d883b83868380ea151f9e0774404fc80c3453c2782f7c3ecfc8f527449e793c7f96458c674c50818f2c10355e8a08ba450858940511b1d10c17fc1f63f23ea4f13871a1408f160528312804041a243a979ca688504143828918e8820bdf07d7f48fa93d593c4f2d18706bc08c503c18606035021e8502176800405901448c744505efc3f5bedb97278f23de386790b1ae996092810b9624caebcbe3d9f22840de1ea773f1fcfb49b3273e9f13e23e389ca69843beb82e195765865da7971306193160f8178fc3f53edb97278f63ce386790b1ae996092810b9624cae7c7e3d8f67c8a10378308d8e88e0befe2fe9f4da3d2f775f95fc2f91d260be4f595cae11561314be0ce48a0b61371843dc6e17199962b0b20c0fcb705a62efc3f4bedb97278f23de386790b1ae996092810b9624caebcbe3d9f22840de1ea773e1f47a47a93aa4f3c9f36c70d36c130570f0c60c0d810e8a08ba570040b40511b1e11017b57c3e3f7c7e5a3e939a5f1f9e4f71858b039be12208231c0e4528c11e3b749450203f0509b2012c179f8fe0da4d9939f4f89f11f1c4e534c21df5c170cabb2c32ed3cb89830c98b07c0bc7e0ff76de5e4788f3c383360db831200c17161274bec799f704341848c603c05e7e3f7b693664e7d3e27c47c71394d30877d705c32aecb0cbb4f2e260c3262c1f02f1f8bfadb79791e23cf0e0c7885864cb8b02248082e2c24e97c8f53e21410d061231c11017c607c1f951f56fe3d593ccf0d18706bc08c503c18606035061e68502176800405901448a7c4705f6c62fc9fc6dbcbc8f11e787063c42c32e3c18b02704071e2c23e97d8f33e214105ce0c2463c2382f1f0f87c7e5a3e939a5f1f9e4f71858b039be12208231c0e4528c11e3b749450203f0509b2012817fcbf923d49d5279e4f9b63869b60982b878630606c08745045d2b80205a0288d8f0840bdf97f391ed27207c8fcf8b120cf97062bf2661091564c4895cfce5c7a9b254911bc1866c784905ed01f8f671f637efcf97be3f8fbaca7270c5edf194ed7c942633262638f35acfe7044127c99312587b887f83fccce8f94e6f7fb9fccfe1f57c1f2fc6713c4f02ddf17c05f033a3e7f3785e0785aaec0b00c417d05460f607e1fc368f2f773e0fbe23b12e3af13c815245781730281b888f60c583325494041fd40619b1e13017a7ee7e4ae8fbaee4f64f53098cc8ae8a6268f4585d022345129665312b91d3e4f27927d43952a894378414d8e8b20bff2fcf23da4e40fa3f79f162419f2e0c57e4cc2122ac98913ff25e7a9b254911bc1866c784805e5f))) (d 171 (jU 5317396 0x3e2febe5ce1c6853a05a8110156890cace79e33d8f) Jj)))))))))))))) Jj))))))))))))))))) Jk)))))))) Jl)))) (iU 0x77291cc08f8f5539f1ea479c65ea0cc0fc66103c78021fa90fc3826590c1bbca9e0f267497b3eb25fabf0cae3c0c20291414a0c434215874442aa3082b4109010df480898b420a347382182f100feaf9791e43c5061c191f8e0c8ed9f8e0c480305c0fc7093a3e23e4999f7042f083091ce8920bc7f57a313c7a1e50c70d1f9c3477117e70c80595c1f9c488ae7c8f13c9b3e1fa21c1846e704905eaf9f5f9f769cfc7dc25089a47844b8b1f852401d911244221d563d7eb0fe7912620b0f1a82717c1f86cbf3f1ec7dd70d36c1144247f9e5820263cfb450c4fc3e4a06cdbd50f8673f0ec4fb9f13e653c1da4042044ec7c5c14066f917ab0113f87b15206ed9c40b7f4fee74f3e4f9ff24e918ea5e172ca8158517970606ebd8b062fcc5e08d3332e0416beb1cfc7edda79f47ce08a0a223c11a2de092200772211220883aae3d7f2c1fcf91821357aac312869680ac908482a48f300c34f5ce7c3f6ed8fa7d1f382282888f0468b78248801dc884488220ecb8f7960fe7c8c0611a9e12417d0fc64e4712218041a230302200e808a790de87842020518b8620bdfcf06b49a54201687e7ddc362701804b2210d02d261110045d6010db9ca6315c86412b4f1072231910c17d920e49503ff3e3787d89ee6e43faaf460236af2af8af3e262e2acaa235cc4c7fce5e3e1e3e1fa91010aea227347a3fdffcb89062c18d26670345f38b32c00912c558332c339f3c27936c1f910e0c337362202fc92a19c6ee6bf275f1f787d663eafdbc968b2f3415092b0f04821ef805160a2a9dd64f597afcbae0b4a95d62b2b57a2bb3f2ff3ce879f1f995f57c4ee0f4b5ee55260f7b5ec3ce1ed592148ee627990d65616522b9898ad3d072931b15417d17e7caf8c210044b255c0ac89759dce3f1ce70409b120ac17f5effc1fdedd0e2a3c5423a887508ea008074f81ed68ea01d42580cdf53da10850cf91d73e2a33ac0b0b60f041ea41f8862914c8ce0bc4a8edabe57e78de795ebad2c8854d454a510f149d09e4dcd42c847d559410e1cfb5b95e7890ae0d5b4355ec8accdef779b95c62cc90d416a0f0a202b96086348fc3d50252c42e65ee67b5b3d3a39190e6142829482679c0e427847880f57012b10409a9c0d817bf8f471e7f7a4f8fc70e1ee4fe328e1397b0f906a4195425e4e19a1b84310e04b8f2b8105646898c9c7fbf3d75414db25b54d2071883f3f73f1f5c01151242b63e3f))) (iU 0x24d6482a47c1fcbc9c93e4501125a40c50450568d024445c089008493da48c4c0c53c3d2b887ee3d98e66b3b9d479af9d1c91d26142e3ab16ce09677089fc406d7012a7208134341a02f7e689f4f3e8f96b48d92a3a5626a19c9f03650936420c3fb260b61ca910e8fffdc9f3ad404b48c3d19260094fb1f8f0e50846f3c4bbbded3f2c45c9250526c95c227a093f41478417d05114d641046a643505e7f6569ecdaf06a53b726bc07e932219821f9fd697409189313219ba74e3d04f87e7cbe819de2902a4db263c0953bf326cfc393bc42c78ee4c9399d06bf969ced87772000aaa3933853df300a2561a1302f750f33dda07a727c82e99d6391ce08427fb40092b881851ca85e0bc4ccf91d43070b972733314403e2639345431327fa63c1008e4c3305e2ecec37c3726eebd1981b904216e365ca4151f60c2eaa0a421233621bbbf5f5b9e23e594284294a60525d298020e09e84a518d65c5f35e21d14d10511b9c10017857239a21925023fafa7e9bea7f405f8b8ae331814eb02ce8b4d856210cff2b2688b712bb62d85ff450154b0841518d0a40bdfc0ff14f5b07f83f23fcf079ccd0c3e26498fc4e14d3303845c61b0185fe940a432f844676e2fabcb0788f9650a125250529d498120e54d0a4a24b59717cd6790eaa20a237382082f37bf7c7e17c76ad3130c4e0a852706e0b05423e93a8820749a117e43d7d64095a9109d7d70fe8e7e8fcfcde1b81f7762cd835263e846d0c8fe1cb95f064a2cc9c874e9cbf8fae4c5d7274064c9d3e49ec8aa2a7609c084d389dbdf23c7eb822b1343c73ee2733e0fd9cfd3ecfea544a8e84c35a504a17bcf85123cf851a87f1f4c592787ebc43d72ea0aa443243bd7cdd2b53e863a172a3a22b0808e6530511049ca2222114a467844c59b1e0c346302282fbeaf2f1eb3c51424a4a0a5605a4c09072a68525125acb8be5b3c875510511b9d100178dd7f7a3fb2f567626260c902a0a9604b02c0a42744f508101d44114faf572022ba8888e3ddd75e9fa3ecfca350a8e84c131fd082511de7c88f3e1468eec592743f0fc3c70e2fcfd1f67d3cb9e1d0f8625d975c993c9f02e60a764121d8b27eae81215e21ea47be7e8fb3f8bc363a30647224ae4f941264121d8b2e574090af10cdbf8b40f1f9e5a7a823c60c8270270fc462440d40a770d844b0f0206115107044486e43e2e08410dce89e0bc5bfa7ae76b9cdb2b641c4d8a13068e1b63636c3489139dd5d99a306c0d6ae26ec5368636d6f8fd73b2de1139bcd01a476bc4428e6c7c6c05e3b)) (d 78 (iU 0xc90819882775920b89ccf8fa67d77ef8f87aa3c9334e2d4291906a597c1f8f25d31eb9f3d0840b107d8be87baf061122212c17ba8e99fc87c48586fbf1709430b035913255b030809220a52f6a0203a63c1868e644005f3e6793d17e370a6c6fee5f22f8aca715c3b045210ac53081052dc05f326a443d52fd021b81605b894052144b095610547423182f7e6fe3fa3f67f89e278e4ff27270b56275f03f24d624f5d7db8b85897970047275ff11161ba9268da04399d5c76e91fe9ebf6674672c5fa14c65786f07a3c2677c94432a713b2c8ec0b8bc09f3f94102178f9efbcb10b544e0a1b0f27c50d010a8322250925ff0803c8a10be886f09febbda2f7cddbe6f5a1753b6584d89ee5a064c5a13489f6361a1f5354c4de271828181868d98c4c83e3fb7f7fe5e2662f26365e0e8602f6e1e42f46204370446ae8e8e369ebfa64602f24a646bee210434402902fdfeff3f51ba1ba13874f75303330238626574b471f56fdf3f1f965627104fb10fe0bbbaf51f7e376fcdf5b05d176e5da6e13a6d6c0a861482788dc23dc6e0d07d16a2c26b84e283c0a050d85398c20c4e705c05fbfdfe7ea37aa0e8378e23752262c260476cae968e3eadfbe7e3f7ec4e209f621fc1704391cca0aa209d597097b7e60fc1e47e2219f380088138c404d48259fe8113f5065828918b0700bddbf7e473e8f8fe9112a3a12a650a1727f0228207381068fec19272b810d103d81e2b1fa33f1f56cf1c4da263da6907b27e19a184a3d8249fb0d3f9ed721c407ae5f8d7cbdf4e9ab2d38931264178f02f688bc8832fd42a73e0811c990ad0f1ff9d5bef88fcba0cd212c1a10c292420091685a27b0211c4833202e45e327fc0808f93e498838cdcf09e0bdc5ff89fa27d93faf4fc244fac932541f47096702c58094c112c4f573fda62983e3f8840120441880d380262a3f7725dffadff7c3626c6c02e39a03526691e36c85fc9a1a4269770ee4fc517b1e23c3b89f9a4093239713417a09cc479f1fae4cd3659092c42a2d85cf496df3cf8d17c82b02a5c18bef93291c5fc7e8fb3f89924a47527c08b28155935e06c96a34ae7db160c4b96ad0e1d3e76d3397b7ecb92ee284792a8f8174ac2aa1c3482294580668627afb00f43ccb21c3c6af342fddfeb3dfbb8dd16611af4e216b5eda15e4a4822a8d0a955564b2fca3d028ab9aad4870729b1b13817ab77d9a32f9ce63344804a88d04e104a40265267629e21105ec7828118a8760bc7ef3cc7d3e7050fc3e4fcd0f808541381a7e44915fc7e3c8a21c3433e2fd1bb37c4e49d1d8b5276604e9c441c44c89974a18848ce4e6c6cbc5005190e203df16f6bf63f4f6e3b6e39c1960c86e6b43083327fccf06141139b95e17ccd78a833282523ab144165b07c7edc7660f0a872baf0870c49b191b817cd0b820d170024c15008480620845443c60207aece5edefa7cf1ecdaa2c8e9508d2424d8afc2810fd32993fa9024cc70519b180f017a91412666ef436da79b313481a826b126644f02815a518fed69d9222b6305013150ec17938dcfe9eecdbb32e64e64266b2c25137b98398d688e0cea0e2a513fe23aed1145b9f1fbb37ce0adcae38438520d8c0bc0bdfddeef0f3e27d0799f4c03df2612e6057a051e265d48a9ec3834843c1848c583f05e35dcc6aea52e93c88a5a0101452e48208e5012c7280614384152727919233bc8c948880a090e0e4363c2982fb24f) (d 82 (iU 0x40e6893aa4d2e3d0112021e01120625089884cfe02089f268313148482c0888c84608082428842677012447bf3bf599f471e95c0bc1e8784514b3d52055005bbe390f282990d313d10e9abef9fd1bb37c4e4dd178c9c11df03746e18f4277946d3642279d8f1e43e7064c597c6c88a31cfe8dd9be273c8bc0bce03ef872e0c78c6ca368472146763c790f9205321c3c87e09) (d 115 (iU 0x105920c4995c4e2a0481a0311090141105026632b01026630b4e0e6235b04348ef92774999d47af2be7fa1b97f93f9f4139f213895f4f2f071716174a5d2a1f80493dff47e3cbc4c0d28a8be2b22846f500febf1397479e7e5c4e803b861021473e234e3e9210731830c98906a0bd506f5e277c3bc4ce2f31f9b34a6ce721c84cc61226f6b5c44ee479f3f70998be4c9920a489cc4469e3e240089026307213130e417f9b5f04f4f417682e58c98c80cc96c11193cd4d8c3747b45c19c1488c93eae153850b06cc7c7e82ef1c0d2caee04e02ff0885a0d8d8d40bc6fecd79ed9b6bb816a6a6e8f8ee4d89e2d0ce1b9b4a690cc30c2adfd6cfdf3f689a5fd44488cf35fad81df65239380c1e03226ba26b826bc072deba5101909b7ae27832deba26ba4d2731b86437aed883f4822249ab8d80c264d797d20d205205e291a1a9263c4002fc93b998e47f3397cfefdbd7cafbb43f5e29e0a61a1f931b071f186b52f06e61ac6c9ebf6cac0fc90125a1c4816f2a7fcfcbd7cfc9fcf11dc1ac9ede9c4bc9f9533e8a75ad3cbd361fdc5c1c5fc7ea698585f0721b1913817b8a5fafe8fc3f12f225f259dd11475dc1128a3b9a028e5289f172615142cb12a0fdc0b80aea3ed28a501933cc5402845021c2ce6e746805ea811fe7d757d1f28fc23d97654b4768ecd4b2a5bfc14b318b0388baceaf627f63d8ef18c611898e3f74870931b1a16817d1bd7dd5ccaf58cc2e08f39238cd2ac633431fe379fc870b22f858967f150240d01888480a08828133195808133184e7073805a7bd9d4fcefe85cbf93f3d38f2e0d7a72e0c58b16956943260aeff47c72e240a52020be20a275008ffff647edfa7091d22818065b06c1302c140461384260946169e218996ee80a0080580f3848789cc1d50ffff9ddfe627f83fab742026b72b72e4b73e222620c0a22c1fc0c0efe3e1e2e1f810e10436342602f3bff91f79fb0c1e05fcf3885884bb7186c1000c6706193120c017b7f6fd9ed46f0b56a0df3e237ad8bc7422781bde95a46630995bfbb1ffc7fa4388115c9fdfe3318cc661347b908051ef362f7330088c52c95083dca8e26844f87e3327b383f49205017c20a6e745505e2d) (iU 0x414c19820773a811c551166334608e03380e0d8184601944425191c16c4c33a044a2220899681c10f7f2c5cd3cfd1f9e3f644607cf1e24ee80bca0941051f44609c1cd287e5c1ec850444313c121138236bc2a98724a8670947dbfcff28e9ebf27f23f2ec3f46b05b7623f83f4e2e06a448a5f4650630b7a8573fdf072b9940144242398e0b527cff0ed27664f3e4fceafd70e6fcbf641f964c10efcb8170655ec5831769f2f03e5ff55fe5f8e1a272aa798a738ac10cbca0fd43e2f8fa2848817c1846e583605e37f9f87f6e6fd4fd1f970313036f0f5f39072313023bf9781383997f372707b9f278220171fbc9f9eb96582afc021520740553f71f8f228417d10accfc79ecda39f45c153ef81f9c1ac28a418860decff8c52621006ae8c06c9fc40e407551d408eafedefc0fc0f21f98349b4023e919e2c11025e8111f43d192704260c2462a1e02fc2da3ea5efc8e7d1f339b1c772250b844879f02e489b7c28913fb064e4a5449787e20c0f044d543e324ce3f8efefd4fc9fb3672f0e3317472321470133f2211e077457d0feb8193f9000402110332f412a4bfeaf744f3c9f355d619ae578b94c0ae1e50606c040ee8a08be4385a0288dcd07c0bcbfe1e74befe4774dd15c976b80e13fb35c51e1d53c8f5383f1b83667d17f17e9d3bce713d4f27c4f6d9020c6c785b05e3f8efe1fe39fa3f59662e88c0fb0f22f05d6282a10398fa2303e0eea83f7c3c64fe450910f21f80e234442a82ff87d1cf47a7e458c71c74d00142053c89101a8210e824f9142152c030e247852f38f5e056f041506103906e7788540085a004122930ac1789248c49914409148002521c5e71ebc0adfa1101c8055e77d0114801f8fe33))))) (uNx 0x7ee793f1414db2532fa188c08015f5c4fc7))) h (by decide+kernel)
private def kB:=XO d (fun i=>[JA,JD,JT,Jx,JN,Jy,JW,Jz,J0,J1,J2,J3,JO,JP,Ji].getD i JA) (fun i=>[(uEw),((fun t=>jU (t%268435456) (t>>>28))),(uGf),(uHI),(uDT),(uCZ),(uKL),(uBr),(uSZ),(uDw),(uBY),(uFZ),(uB2),(uDU),(uG7),(s 4 14 28),(uG3),(s 6 9 16),(uDV),(uLL),(uG4),(uCH),(uLA),(uEe),(uHT),(uAg),(uC2),(uaY),(uD7),(uM6),(uNC),(uH7),(uS6),(uLQ),(uJQ),(uC1),(uRY),(uHO),(uCS),(uBB),(uG9),(uI2),(uJ3),(uFJ),(uJu),(uBe),(uFM),(uGP),(uDt),(uZh),(uMM)].getD i (uEw)) (uEw) 8 4 6
private theorem Pe {c:Context} (h:known c (follow (follow (follow LL.get 101 false) 22 true) 16 false)):False:=
 Gap74.udp (d 178 (d 115 (d 102 (kB 0x4e391500823c7f8febe7f64f61eec6464046363c05de845e21858fce0e8e7c0be26211d0f8eea47a3c1e4d67e299a03fd3bf87f9e8af1ac1fd733f0e5e0e24e694c394fd14815a1a23f4fe9e5e1c5c13cff8be28251bf24fa671fe7dfcbfb74578d60fd3cfdb838939a530e53f4520568690fe3fdf070714f3fe2f8a08a67feff3e4fce64cc3464738661be10cb28143bf2a1d4890eec58312e4ff40619b991041e3f95df87e4f9f07eb32661a3239c332df0972050efca87522443b1605c9fe80c337322283cfeffe1d18b0634999c0d19ce2ccb00244b1560ccb0afc4f8bfcd83f221c1866e684207bf48fe88c5c6eb30190ae04f3b013c8ae06173d028a6235fa1c6603093c18f487841114c8900f3f8fdbd14d2c35c4009e3ea09dc0ca50413e9eb6127e40b4be097e2fddd7dafd2f08650d288356b664fc246c903461954bd1a8b5bd8d91b9212352fda08c573f2fddf9f162ca8d2c0ce8d3e149801221401564d4ebdf363f2870d49eb9fbd1af2e7f9e93287f3c3e0e26c33baa8ac6974fa261691d7f8d7f2fdf43b74a30be7dcdc7fc5d5c2cecc0b9458b97e24812ea2a7f71746f7ecbc24c481f8e7e8ee7d39f3f4ce009b2b076cf31e6a43e391fa3a9b529db45c7341687fe61cc9359fea438963725acd853020dfa6fb6fe4fad8afc1f66d08e761b2187c5c5333a9bd7826930f8addf63b23f93098f613299fcd04f17ff47ecff13a71330471d3c5c1c8c2c51897ca8255859ddc5c8bc888992fca07a2713f467667c47857194da2cce07178a9420c5c941902833ec66332f8fd8870f03eda4ff8b3f07e33e53e566a0a7160c26fb3013145427f458058ac2404cbc2bc3f9f359f64e11644667e58871502ede27f3a429f927f038d3f033e6732624c8700e299e453b2614ce9fbce127c6457390f09322951281ea613bcb4269e5090f8493d298e8221aa50a7f9f867904408670c00e2822d) (d 80 (d 103 (kB 0x4e201b008bb6fe7f1f0f9976f65d8867ce329c9b74c267e4ba30ebe7e3c6343d083cd8763afa35182d06112221401e266fd37db7f25e37c6e3b8feb26ce3178532dc06095772a58d134eed8b648f9b94a8710e1eee522a1fcf8793da256e4a93fbf8f87a8ce322e4a5309c7a9c9512826bd417c3370ccfa3c4e4c1f826be443061139c11c1ec97f5fbf5f57cf97886a1ca2178f43643fc49b4834a8da8b97c5e5add9b164dcfa97d8988d0796117fbd7d2f9b53f89e0bcd8d897b3f168a1e28c8a5e8946aa0a3fd9581fbf45fd41055e2ffaebfa8fd2fe0bf17ab0f1e308fd2fda7e2f223c2e25b9a9510f151f45e855701c1dd70bc171bc16f7fe2faa82dbfd3fd5fe4f37a89f427d3c104fd90cde2134887023c8a7212e9c8cc110aa7f47188cbe201000a7412e1c527bbb30667e777e142af0297b61c9872a20c045288f90f04123130b81eee8919d4fd1502500a4a0c4310ea114c50966bc046ef680c9dd178f9fdbd304fe4e8794e4493c739c1310ce3324095242711184110ff394e0a0fc943894e7522a1f0f27b648bfe1d4775bbfcc57f0bf61ec4e1e61e7ca1e45e4c4ccc5711a0ff07077179178179a31c476f97ffb9bfd4fe8f88a08c43ee084f08fa88003683e80fa8662ebf939587931838c98c8880f659de4cf3d4f7f914e7f21032520872648860c03f4245fa0a0209b1c366bc5d9d1f91fb78648f98c11144114944200561364411440010d811f821280e3f2449323d7e328c07638a2cf24620811409042211d0e844390658e64ee8bc7cfede9927e6753ca72256731ce704c4338cc90254909c44610443fce538283f250e25afcbe0f9fd4f24f1924810d11409e6c32240a8cc129272934864b3f3232f63c1c88c584307c99c0d6413b811fdbbbf273e5e26a6563214be6429626f091ccd08c50bb7a399386890921111f919d03b223addb5fe7bfb3f47e5d49d78998f4f7174b14645f0f160558187f70f1702f7e8bea81f2bdc8ab78fe7cfc791a7f1fae47e4cc294ee5c4cd1bc847e3cd85178307ee5c386d511d44c41538beffbd879f757254430f69ac95cf2735a51f7094d25f1e3c44d63c68abc76fca8a0bec88898908f8c98a69f6d2fd3dfecbe8be6d2c07f0a6062bf64a3e3456002016a2f58d636abf4fb01fa1f905b4388c97722b349815a0f7f27de6bf4bf2b9162baaec2349e98ae408864b73582c23de5234230adfc9eb9d4cac5b8418d8c8a60f29cb5c1dfc9ef3f97c4e4313abd84d27c3939f43e92e2c360b2bc934eefe4f39da9b2d8870729b1a1401e838b7f93fca8d3fc7f5e8e5e17378612f7a3a1943930f1011fc4e614c22eff27783d5ac0b610526322883dc9344bdc1024125c0093054021201882114c91180911eb2c9f07e7b2b893893a480445286212c41204090894b18ca19d50481f31e0e4462c2183dfcee77bc3e9e612c7c5e1310944b10f41d221898f81e516e1c025861c2910a5dce6210c318f09222991381ede454c27f13e8f962104c89ec0a09608c89d03a12c247441e7e13213aa724f3f0c1f8e10235302383c749f52f5931042609405405096119024a00b44b048e478fc4c89de29e7e0fb1c4043d219483520348152025210a460809483b18343325094866981f84520c9417b18528bc4b422d0ba90e521f902148852a14f0c47f04d163fa75a3a5870b7edb8163c2c789cdb946186ef27fb36e458e0a0d293b0c2dcfd83d602e6934ba24697d19821f0a74b7e4e6ff10ae265a4b41eb0430c4131f1fc1e57) (kB 0x138d80443b67f1fc3e0f99737b27610cf9c65393374c263f25c8c1d46d71f8f18d07a109883e469188683889110a60f5344b7f2a1281a61904989589009484ce1cac9022afc5fcedfadc5bf26f96d2346c1b27966d836298b03198c0fab64da5dbfbb836538fdf4388d571bf4df6dfc978a71ba6e959b60d8c62f0a66304abb952c689a776c5b2479fca871069eeb8a249e9afdfcfd9cfcce88f15c648e9e3e67038bc50a3062e4a0c8141fce271f8fd8871028eda9afcfee7ecce7e67423c2b8c91ce87038bc50a3062e4a0c8141fce04f071f8fd88710e7ea6dbefbc7fa9e5090f989e94c74110c8f0c9f3c8228770ae6ee455bcee13f9f4fcba7f27ece362927d45c30c9a626999ca61324aecbcc309f7e1b88c4103b9cce27139e313a5ea3e7ea3ea8f4a3cd14a223cd24834e9e2c6892210a5441e85d279a7451f2f15eb47d3e88d119ff8e2849ce39caf6c5981a05f1028661366c1124457a79163fa34fe0fb1c338ff7befe7d93f0fde38ff449f9e786587b02f30c5c8e08780012cb173f4e3ef3c7da1838c94f8940f534fcfd93106278275904a9885c89d3163c5805da524fc3959a7e83e3061a43840cd4d8880f8ff9fcf29e24cc47e4791325882179fc498885c4f17e3206f80c5dc354e2987f4c69acf347fd267fc420843868716e2e1d)) (kB 0x6b299dcd898271dc1bf373f1f588d7bc7099f997ea7b93ea51b4a2fc2f486e9a3f698423e950c1864c644607a7afbfab3b13cdca83a1bcf1370e2a363cd8aa04e41985867272e2e5a222278438390d8d8900f1d5f7e8bb2f89a264a8c84d7326188122784a144b41833b162cb8810a0770f31e67d77fa33a339603c5ea9933024c32e3f9787c8e2770b09229320412f6a0d17cfed84c067950a954ee290bc7fbf3d75414db24c2cc5481c720453f73f1efc77c42ac3b607fd0cec67c23c15c6504f575381c5e2a508317250640a0ce4b9f8fcbe3f621c3fbfb6883e21faf97c4e021cfce2f07a5d8e22dc3c7e831d582caf03828dc0e0e8e874bf543ece01fd07f3fb21c54bba7082c9233808b7b915766aa26f633f2af7e5e2642b04f862e1085b8432625b0e2a5229f808e3682429227be9e663f20208040ce25d9c7de5885a9e5090d26ac4f4a63a08868f0cba786790451dc2f03821b))) (d 65 (uMM 0x13ce3d7815bf42203906e73dd0220028b0) (jU 4268691 0x2f38f5e096f02002a243906e7788540085a0))) Ji) h (by decide+kernel)
private def bKD:=XO d (fun i=>[JA,J4,J5,J6,J7,J8,JT,J9,Jp,JAA,JAB,Jq,Jl,Jw,JAC,JAD,JAE,JAF,JAG,JK,Jo,Jy,JQ,JAH,J2,JAI,J0,J1,JW,J3,JAJ,JAK].getD i JA) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uBX),(uES),(uJU),(uHy),(uXK),(uQS),(uIS),(uEQ),(uPq),(uK0),(uIh),(uDp),(uZe),(uG9),(uCs),(uDM),(uZy),(uDA),(uai),(uF2),(uQw),(uUD),(s 7 10 9),(uJ0),(uDs),(uEL),(uZA),(uYS),(uBx),(uCj),(uBz),(uTL),(uYw),(uFz),(uAZ),(uNH),(uNu),(uHu),(uGL),(uE9),(uE7),(uRX),(uGq),(uDw),(uMr),(uPP),(uSR),(uZp),(uKp),(s 6 10 12),(uB),(uDP),(uHm),(uA2),(uAq),(uId),(uGw),(uEj),(uBd),(uCS),(uN7),(s 5 13 19),(uDT),(uHt),(uEN),(uKj),(uIc),(uT4),(uO6),(uIr),(uFl),(uC6),(uOa),(uJx),(uJd),(uZB),(uXy),(uEk),(uMK),(uRZ),(uLY),(uGc),(uAR),(uRm),(uMR),(uIk),(uBr),(uaS),(uP9),(uP5),(uAY),(uB8),(uH4),(uM),(uAg),(uaX),(uEl),(uKD),(uZQ),(s 5 10 19),(uIl),(uKe),(uE8),(uGv),(uN5),(uPO),(uJM),(uG2),(uEI),(uIu),(uHs),(uRU),(uB5),(uMh),(uXZ),(uVT),(uQC),(uF6),(uCa),(uJn),(uKv),(uN6),(uG4),(uCk),(uC0),(uJw),(uSS),(uZT),(uSX),(uPm),(uNm)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 5 8
private theorem Pn {c:Context} (h:known c (follow (follow (follow LL.get 101 false) 22 true) 16 true)):False:=
 Gap74.udp (d 102 (d 84 (d 13 (bKD 0x413d0fc39ecfda1631c72ba630b963a5cf799e7e105fc42910e9c72398112a753a24cdc2ae0c95fe77f3ea7f8bfe781371ee251e29014f8b84d0b626c27380c86d253894e85fb6e25c3b81709be230b784991cd0b401dbd9d76f577c9df79038d99047c4b312ce83b436ed1f247c10321e5bbee3b89b63a9cfd08124452c268071fceff2f84fcb7ecc47eda0669874a6065b33d665616f07223910d003a27341c5c039c11421231095c49b0381fc717fc77a1fe7f1391db218379c0a2b2988c084798a88fb0477f1ffcd617422dc400ee34497ebe3645f46be5e7d3935732cac94864e0264d26fd8abb18601bcf9b8c7d19f1e3d23c67e00ef58243614d4fcf2c1202a0cf768e1be1b93775e8cc0d8b0b28210b71b222d11f60c2e72120c08a4621c85f33267202254e6753a1c09e6e15891bd3f2fd1b7576269cd231170222764fa9c30d0f60a550cd3f9ecb486e15d4592bf9df03ac613fcdb23626c651c1a0a58584609a423e4d18c034630290d24bd2585b0161dc4fc611a1093239b16003b7be9d9f50a231a5492fcaa73d89f1c1c09e7cef3d709e5bd823db026021b32b5988fa2de0a247201600713e9f2fd8466c89e2e78562f0b82ea015447205d0026028d2fb465c523c1110f8239127fc74f428753e35bf935d27821ba4f06330535270762ce4e44e262290ea408e51e8ec713fe9f643744e44e720b71701f8d1216beb1f3f7e8d7e5f3e9e4d5c279e56cd3b24862264a91bfe05e1f56002b243c06e39ef85c977e44c2a61481ba89818c84a3e0085d4404f40460a3452c1b8076b378fd4bf9e27ea7fc9fe98e3d71e8be187a3be8efd613f0648dd310085cc3e30f9333af53f7c4fd25f64bdf1108dc5a05eff4dfae4e9e037c21149e27b002620230c8e68a942e7e8f7e27e2c8e404aea21f827027f4fa734e2c4c2c87c0beb030d17114131c2253208ccfba73e02e8500014420c34634228079339a69f0fcbf09ce9791a9380a7f8fbef801f03ee48f1fe33f8fdf374cdcf2e5d5993204c9817f566cc9bf70e9cfc1710bd1d0ec0bb58619e6cfd74e4c4fb032245582026a8cd1182609fcf8afd3a3802b7343801e05fd3e9cd38988c264f0485f8bf9301854ae89080a40e1f129011f9d39b82db00854841888c704b00e45) (d 103 (bKD 0x24c82700201cd69a4c1ccda72551d4d8741f7b6fbbf46f2f13391cc34cc6860e8e4ce148c0ce43ce942f90456e7632f0327f4a2e354300fc8f8a041fc3f5df4fe76c2bdd45ce12667a34e7863bfe7b99df5c42d1ffe9fd7e8fa3eb279b055bf050f9c2238f4376397cfbcdb996e188f75aa52ce9ecf47c9f9609ee208e88e3a1c009600cfcf7f37c91c2620284d0c87001d9bc2499d050d040e1dea2f57ec1410a7d408c0840a8e74f30f3fcfddcfc7e8f0b92bcd03c72394c99c484b2a8aef13e7cbc77391c52638394d8b88a01d44374f90b4bc2f97d1e4f67cc705cc4bc315f16e130df1a3c6f8ba2f17cec26680a137535d194d1cd1d35cb4535c39497d1f54f6e92e23e81aa6e1fcd8c463d0e9345a0ff43a20829b2219c038195399d0e46f02e3fd1f5ccd86760f2b118f69842612c80fc1f86270949908192950e403de3f8cfc7d3cf9308b9d5a93a118f889837dbf7f1efd1de33ac86635cf8bd39f8fb326117395a27a04f0f1f11305ede1efd0ec799d641844a5c3a00e15b073d1eff4bfb5ff20f17f1a097e4bf23de6b8980591c4608672a2e9a090677bc6f23bc9ca6118a1ab2212636382c8076d7e97c73f12bfd41e20f83de4253c9e83820e37894f01a8c1e824fd256095aa0e66888703108a8e31987ef79a57f6358083f003888bf1fa56495ad0214089a24a008728d9091201dbc69797c37ea1bd21bc8e4667071c2225722572bc3210dcbfc265861c3c23c20307c86f1f886c90dcc25d0e7607625843a21883632340074a5fbe67ddcae930db501a3b8892490d818473221b80345a1fdc3f29af9311f01802190729b1a13403a71b0e473476dfc7cf3f79308a9d4f1e3d38f165c7c64161b85dbfce9fa17d68cb82ec07a33d6fafe97ed7f90f176351bc6f57c9736c56314965bcaa0054a185dd715cb7115562591c12b444b18e647d3795fd041e43c3dc84a722638fe0c20c4f239d894e068420f824fa9509558336815110884d1884663ff734afd9a881888be3f9529511f541b0c3506c7c7c00ee44330697df18b20740a62b8323e51ad50a77b835a7eb404123130bc03b5a68403b120e8a30e40900809160b8bf6f1d1347e5e7ebf37130bd6130289c85c168cc2292e9a1f4f37a5b07193130e403812bfc5f66f20f92bf15e706041ec44d28c18892b12b11d5c90460c495d2508e4f693dcaca1cc93ebd95c95cd2963c63c3c85884f5911a85ba71b0e4953f177c8e7a3cce685ca2aa80a3196a55d3a4bb10e824f8fe285f2c8288d8c07a01ebc5ebe4757a578fcef1322a351aa85142b139948eb547a547a3fd42a46f1f9c8e2fbc44615e647fa6f91faa789fc19e430380580e0e3faa829c4f311d8c0e40a14f41a1c56c5900c8553aacc6ce3a71ef87ecf3647e87c473f1fb20a6e26e17c3526c787a00ee42f8d7977f9364a9e17019088a817a89b66bf412e7c2242f0bc53b78efd77a77a38cda211e7a3d2bb90ee924747a42e20902ccef3fe89dcf5f1c3c13ea6a7a4fd190d28134989c0c934e0ccc6034d82cc881139fb85c7eaf7e03389048a47710c4b95ea7ee5a0a827d0284f0959380744b091d10f3f132267ebe7e187e387023cdfd3dfe9feb65b209a9c22cfc7e27ec0ae4a66cd6545926a37949b9441db7dbfc7eaf0a75d0fec5617cde420a6c745d00e51) (bKD 0x98271c8e60403aa8ea6ab54b18c7d19f1ecf193d3d58428da2fa2c81b4943429f3ea48cb2480c897eae73f8dcfce7df4ce011ecac3b6f33ccb90f4dc9fa751bd45cedc5c5b6849fffcc7349adfd4b52f3568a649cca09c40889379a8f7d4f23f0b027821e42316008000a73dd0e16c44010c101448c5c3700ee67549a5c7c039c11421231099f09b03447df3f89edfa7a3e3a1e09b708f943a22a7d322dc2622ff76d5f7a767ec24f65b808c98366ce7ab847369b1ba0c325241900715c8f7f7f71713f01f2e9a0ade0a4171620005a28601471f7171e129702210b071a29a118038b737bfbaf89f80f97497817cdf9f0a982fa5b9303297900419b09689ab8fb8b8f0c8bb13445831838d18e8ac01e9befdf8f905d84c3259480850981091589069187257c79c74515092e841c68c684100e4eefc7ade0a5eb8323c2f0863a45379e31e1190f7213cbeff07e47ee6e86e03e3c3d4c2c202c80a3e42ecc347ff07111b811085838d18c08801d3865bc4ffa9fd27f8f668bc187227c89fae13e1178808a61d173d2209c057c9fdf89f24fcce77e85228be14434302b007531d2fbf91fef07271127270f71510b090a39fdb0909180a006838d18b07001d67cbf0df277faf71772086c077e41c94c83bf410d98efc3b9445e042f9a655a1b61a61d474afb9d18cddcb04b00b3430e8c686500e27))) (d 103 (d 109 (bKD 0x14c3fb3766efd4fcd816b303fc7ebc9c51c1ac2697b30b2f9bbf6f3030b0ee1d9476f35bfcbc7a29f49f833099dc16e4c8f3099044cebe5b451c4120fd3e7f31f8c771c3f27e077ccfbb95d261b65858d5c451e20b248a195a29165361088fee7e535f2a152a9dc4126e07) (d 114 JAA (d 82 (bKD 0x413624cf47208734a9d4e8aa3832533afc8c7d5d51631782f897d10a6d21543ac5848148ae12a8151749847ae586605855a252de1054632290074f379744afaae4bbe43c0b8ca9359644820c6800875e70bb3f45841448a5c3800e8faf198ff5b897d47cbe3227e88206f18c54e0817d0c3578fe31416e10536261f807233f77d5489e3557930ca3981399140da6023a704e4ce2721108d8d30d3e7253909a826bb9a84fd7325713909d5f3524d723097783b77ddf197fb1cc073140b1fba0e99c3208453fc9ee93a10020dc00fac663b06418c2e7e0412cb78d2fae7c5d3f5f4fa3c1f978d8758e8f39588da74528f88e9b2120cd40509a9c0f803df5cf3f7ebe9f4783f2f1b02b1d1e72b12229a40b25bbc4747909066a0284d4e88001c5f9fa36cde2e591918d8b46a5393f12009418b339162c9a7e8c02e4372ce7dbdfa16c5acf1c8488f1d34413bc504a72671cb4fc81615f47f36fa57d4fd3cbea32f91d22e1b21e991c263a9c46772102be444657bd08cef14f0f97cbc8f0df13508453093131d17c03977e2671abd2ef4bbd6a4ca020d48835adfa81709f2d43dc9e6b5111d346697dabbba0fca1ae389a55dfd1a3c7e18d94b48fc231f4684e950326a89062323b06d0a17987b874778c3d29e1d) (bKD 0x95361050698370ab81400877399d4e86817e3ebf46bc5e4e89f549f0bb7a112a924e5ca78838280659fd0cd0fe7c5c87a7bd3d92dfa9eaf1af9a44dc3b91b1924b81a9d06868480a226c2830190da750eae343180d0adc4616f083239914803b7957eae5747d0f05a3eaa65f2d1210cd00435dbf1767d2c42e3ce3fa9fe13f2dfb311fb6818e6530e94c0cb667adcac2de0e447221a007101884401cc5b034efa0454146403395c1142123109791f09b04075c5ff979fa33f1f3e5c99b0d9f8d8cecdc6c08792c381e373ca41824a543900e791a1f3c3a37664627f90819f8f8817a381a272799184a492e00e5bc92720c43632218078a745fc9b9b1361053a2ec0c9d345414bf8071727f480a3462418807aa39810bc3fafd1f47f3f022d99f8c4934709c888a09dd7f3e5830e4fc81080c352e21f1cf783c9f8d059fd1ac69eb85e227d0aa44112401117e950808a7b25d3d801216cfc40e4e3e49ea987f57cbcf07230b032371a0846ecdc5808885882181b8c0d4709fbe33e205bc1868e684500e5ec3d267dbe31c5e3ba2c5a4ba0a978c411229548aa51110c2992fc4178c42fda0b8bf102c3783b58e10636362c807353ed6f1fc7fc7d0eaffb79bc847db13858ce32883c9e04a85c6c1927a3ece31f8ec3e2010200c0d94148df8f87e369e7b3ee59160979e8a029047c89081b5e8a4f911ea0626dc7c9bb1fa33f1f893f1c7d8b905024bfae283b2f87b053f9f44c3335e1a7e1f4eafcd85b580aa1ec2c602010a4c8dba011b6717082c145931061a3170f403c1040ab47c649a8f3f49f69f239e5386c7189e2f91e2990e229ee822625885e0ab7780843a629946c88222084207f7a0418d900c401dccf8793f324f435fdeef23eeabefbc8e4ce476e0506f38dc12a71381d585c0a03d4e8e65f784c93c9d4e4711e880e5363a29807fef77f47b7d5f7dc99936e4ed121a4dee25e257c7c3d525348390fe57d32ff813aef3ebe5e239cc0721b1c15803b5bbf8fd7dfb454db1023fa09de0c6089e7ca67c70d3f205c57cfd3fa7d3cf93e7fc18f22e08be6d1b32047e44430eaf62c18af211ed03934ffa3771fd19fc7f6b0fd118423f390fb585274118fc420b876ac7d7879a7f44717260e2253a250072da82b101ccfa490320286a00a9a0424204a62222b03c65d00265d2f177e1edf4783f2f1d0d98ce194e1fb69b539ee03a6e49f0509b160e403d4b3f76ad72450a870c03f500554eb052404f8200d8885801e45a5015e1d09d40e1de95efb2d97b1c8911e3a6882778a539732d8e1218f93f7b8e6452c234545001611e28a79124c70411b130a80390e2f3f89f1df49f49f5d511a2c20cdfd04890ba24f27a0d1c720502fbbdcc12539638414d8b89801c105e2efc8e9d1f1b1b29210258b2a260a5b09882a202c8b2fe78645c822063280c2363e228077a6487fcfda7ebecfc9fcf32b2e68d449b99738e65c90247793959191ddc49c3893a7e501c86c644a00ea6fcf93f3b08c4112c9579644bacee92fce70409b100a403fb3f66bc743d8d98888089a3ac08f40440303f808e849cbf87e4f8206e61c7d73cfdf87b3d1e7e5991a271a5013bceb1a1c743cfd02d2fe51)))) (bKD 0x138e20d4c1b0087239aa8ea4b3dfe9fd27d3faf2b4e4f09fbac1c856ca3e727d51f0633fe2270fde061e63359898dfd18d12d1fad4fdba5cbfe7c93e4fe5e2b13c9e09e6f581c4288f4603293d543e09b7f08895cfef0183c67e3f316464df40829b1f174038a727639afc27a99cc5f48244f0110c45012793d2694c024522babd9048151913f817018c8414d8d0a001ccad4dedf93976338a62209ee83a279862008241642fba4e8304ba3f090102d13053ec20498d8b89801dffe84fe84febfc7fcc2cc45e30d3c6beffc09c55c8cc46be8c80c970c8e5a247bcfc4fecffed3cc9cefcc89944c97c310686c6500fa6ef8fcf27b50b868c4fcd0054480172591c7f4512c7e1220be19a6772398112a75278cdfbf3e4fbd342608bd34c342e74107a1a144115ff1c5590440c650374be7f45f17f7eef2bf172ba79dc275a5e352e15218bdca7e490ee8ea09709626337fe8142e39f3219248e4c4b82ba5723ffcfe584fc1fcfdbe47e13eba23e2dc2f585d3f806c84d0df245ba5e8a04ea5c6e04e38b7ca1488d3540819aa017003b7c3c613f07f1fb7cfc13e8e88f8b71e3589e7068a4b6c24d8804a013287c7e3fec260714f91089046262a0414d908ba01d6e2fc7fbedf4fe17e793f934786fdde1a4ab64c0005cdf17cc82dc127277fb0b0f33f7c0808f6023c5149eb727c9f7e7d4f13e927069c589f3919f224e8f51e810ba7c62df117e4e48926efa223315ada25a47332410e273069c8ea4bbe1fefa7d3f8f4f4e4f09fbbc24857ca3e727d51d05b3fa2270fe6061e63359898df516d1291f89d9b3c3fbe9e9f8e9d39384fbb84204d1e3065c9ea1c134fe104fff9021cd9be68b5256f898968de60fc1e47a27c1b8103d38a04044e0014efba37e8086858414408603600ee87c0dfebc7f7f2fca3f09fd1e87fe35f0ae59679e780972d9287d6225f48e40c7299761f8fe86fd27f7e4bc6e03fcd7f360d8961d8c31e0d68bdc8a2f7ed3e79bc573fee2ac2590ada12fcec259bf4f15b03850955125f83d1d9ac132218658cb3517be742190ef91e23d0798f6588342274f2c1f81c8749e0a0508d8a0009329770cf9f850828514a05a01c583e0e4741e0a0508d8a0012653dc37cfc2841028a502c00eea51d3e7df78e88991344e6e41136534fd410263e0451fb24e33e24d0d90f90f3277cf3f89accec43d401878021fa1f19e2484e85d44d83f4f937f1f79e366c99d399920913269fa22fc534cf920860969fcf07d0e907b6b65e1c8f9a684539046c451b0ceca2298597b0f471e075d3eac43306ed657ac4f964d0390865d7205c99b14f1213a86c412edc2a1488939b3c159061819e10403813b97efcf93ef43e939360ae4f1383e55c13c90781e16460c927ff1ce19228fd19461d90611a1f13403c974359bc3f3d0f8bd8e074f9540e270da5c480d29048fe730b858cff480c4452a1c807722f9bf8e76cef7a168216ecea220ebfc580ca626be772c8dc888bfb206e81e3d3fd323480f61053f521ae069e868242124e469e9efc0dc4c4d0c8cfe503c3fe0500a801401d0000236a021a588a42031221250c440037291848de4037f99b903e3ee47))) (d 103 (d 78 (bKD 0x1b0087039900a0534a9d4dcb4de85faf3f13ec5c152cb4ec0c80049c57c24d38053805151dcc4c9f92124232682510621b2013403bf9dc357a3f3f8fe4f238bf579de4f1de570712f2bcef02cc527848c80d74b8526b8382c9dcb12c447815e42109022087eb9522312e71bbe3f2791cbf579deb19962b8389795e7781662a1af02464d70a4d707059547d1cb12c8af21084811043f5ca9116d6f8fce7defcfba3c9e22fa3f413cbe984cfb068b9e684bbfc7ee842620f9b2e87ab5dfffd3c9be3f43ec7d3d3c8785189e8dda78c42ca85f044f08e5442036d47e393390440c6501c46a7c5100e7e1fb3f47d9fc5d626c0996786689e30d282680f23cef8e43c822063280c2363a2080795449d575ebe3cf9e6cfa5d9f8f8984e49e11dd349800ac8f8c979f1441426a5c3800f2ff3e77e85abe0f82e8e5cc02cfcdb2e32012c4dc530cb4c059176fa3e05c645ca2a26b680c2354428007bd1dfa3ecfe2f0d853258147747101300591677c721e9f0910611b170e003a98be7d1ecf4fc7026645bc11491584cb040f680874527c822040fd2443759f648edbfa7a3c3e1f32e9ecd314ce3dc6902db5f04d3c45369974b9e3d3f1e31a9e84260f15e018448885100e6fcfd2b47c0b1aa758a705efe18a29a0ae08550a741524e9fc4ce18658822041f9d2743720c23446280071fe7afe6fbe0be17cb2e5faca7c3ace66c5932e4911e737c4506e1bcf1b82f45e7f92fc762c593224fc6f1bd16163bf94ca06fe6f9edf6cff6cabc3ea7b572877636be0be9911e737de06f5fe7eef67697e9899f9bd31215fb7f37cf6fb67fb655e1f53dab95bbb1b5f05f4c88f39bef037aff3f77b3b4bf4c4cfcde9890afc35bd376df7a2b1a8c886a058911992e9405190a0bbbb0b12f7e4448fa0461d2b72fa66515f8fc520cc170ddc0995953288822f1c7355c591693bf494732330f1579fcb7f9fe3f0fce2e8f72c621a75f78e89c37423f2604cfe1d10cb92a4aef8e3a6f4922e09d0c9838c94f8aa01dc0d6c913fdcf8be5bc3bc67413c074ec00dd3c46740f82a451403407ee5b8699c8b891745e645ea9c26fcc7851d1cc0b001c34dac3f35fe27f89fd4f1ae5c2ca7922f30d7a79d704e55d19935f8a01417c309e494dce9ef2e4febb5f9e9e2bd273be50944942f19553b92aa7a0b244803380a53eec4ffaee453fa4fe67b0b19e28bc1a5bf3c93a117c390c3826250731162a9fe27f93c678cad2384728e7714d4bcd104de775e2efe3f3fa7e8fcf11c7c9f82f27f1e8c8dd7140947c0f923d445cffc78707f3d515142f838cd8e8a001fe2f7ee7d4f91f1c994d815bc490f8e0903c8af3f9c385f8c5bc1848c543a00e4fe55f7f2f89c85704fc388f60519e43939f41653121c58c28f1020c853227dfa79cc7f3810a0482ce2928f9767e67d1f2c8ab17a389f0cb33a0fc862d91f831ac44a9f27b37ec70619b170fc03bb91dc5e7f93c9f94ae53fa4fe6792731e24fca7f06f49f3c67a13276c390cf8c6239bd26f4ff3ca783b32384728e1dc5d50ede14e2f9f74f34f14f24f192484468a0677224248241293393313359f990c85cd8f072231712003a9a738bf7f93cefd9d91d88713b8f7881a14a7023b8f791dac58ae522b26b20b2166306306afee4f0e37331c2d06c645c00e9ce2fdc3fe0e5dfb764ec4717703820708345287067711c27043b522e5752364ec85902ce483920f7b89e38f998e147363831807535151449cc9ed5cb36fd8ba51f424789a1414bd4992cf3e7e30993f92ac947900884322100842125908827a8c0449de6ffce7ebf23c46a3d185a88f01dbca1c07f1fbfa3d8fa12041338304d4c07401df88653c8484f284f01f451c07b4f9044040b014208502c00e04501d947d28fd28fcd1c0a225131d8d1c529a0e573caa34712881e040259904083e50a28687451fd05182aa8fed1ce8ea51128a945dc6b4de51) (bKD 0x6c0201ce64020a54ee753f7af3f1f5a3e78237b449b25d3008fe196282e7f10b7ed30dd041308132aa2e880d3fcbabf345a79f47cb46a6c15bec8a173c1213e5459908315fcf66e4a772a443968e7fde7d474bcd9fc9f27b22720cc9a2892be419422262008d1e496cce7cdf93120d2da0b62433f77a3efd3fd3c1be06a9f4317382897c61b108b54a6008990c80520437b029929d788fb0186c97e4c2040180e24922190829b241980391f3f4fd1f07c6a5d62ec21bf8628aa7d8199f444a3780f23e9f8f86194f20881879f8308d1089801c8f9fa7e8f83e352eb17610dfc314563e80ccfa2251bc0791f4fc7c30ca790440c3cfc18468844c00f8f3f4fd1f07c6add62ec219f8e18a3a37821f4aa30749ba7e3e18643c8220422328d9f20c23444270078920104e62aea9e7e07f200b5bc3012105d9bad5fbf3f4ddfb2f8dc713cc8ccd138023e912e858d9dcc4c9c411fa3a0dc878cbcd7f4a813406a506210c0521a2284c31810144e93184603043064e6bfa5409a03528310860a8ed1142618c080a27498c2301821832718fe7bfae9be37cd91eca448bf6365a5a40462e50871eb4c290fd828fb7d1ec6c6d17d3130995144d0f6cec15d08292a3184038694cee522a1fcf88844babc9ed923f81cb9ef8e83da2cd409b32ce3339008774d5450ef8e18e27d40611b980ec03bfeff323100f1f0f43f910143ec1793f9f1f030ee207f223023de87f2613c82dc1fb8b878bb08e0410dcf0aa01f8cef7f3ffc5a2df1e64bc2487977279d2121b0bc8491b5fe719cf8921b89876c7f7b0722060a818e060e021101398981ee4d902462fb74e516fab9de9674778ec1d52de21e0b3a4bb982d2f00e168bc2f9668850e2ac2b37e3f381d0386d057e7dc41517fcfeb8fd79fa89d9898420bf0bc18d888c8b839c2b938e90880caa7e398990fc8081c14238808e88410d110aa01e54e65050f6f3eb9f17d84424c3f001089f0a040c579124fa7e2028cd8a06801c6f3e8f67afe1a65aa090297f2c1036bd149f9f502810e21e1f2fbe4f378be7053874d98c062f18a8024aa69d40da0011dc6232f87f22908e324b20e53636278077f477fa3fb3fe23c2f8f41f91fc3c5c583c0d197d0d3c46e77f1f2378fd8ac504f310821b1a12c03c4877f9504b03a50c4e71280c0842ae288047312042761e0e73f3bfd591fc1fc7a997898497fc3c5c5cdd4c096d4997c087e7f47f0f0f2f1313530202425a15815b14983aa1a031fe79fd13e27f49f99d1749c2737ce138a6228460b980030ee7394e779fd3c9f1391be7e310cbbab6229aff7a2812939970075eea4c9613fffcf7feb7d371961968dda209d9375820f018bd82f60cc7ddf27470fe41053071931b11c03b937cff5f9233e43e0023d18b029080900981b871610214489406102180e00397f37f0f8f87cc5f59160947a3cfe3294a361c3f4254ccfa3c6343d081e205f17c830895089201c35aff13fc4fea78d73ae3c2ca7922f30d3987a9e75c139574664d7e280505f0c27925373a7bcb93faed7e7a78f4e77ca1289285e332a74f4ff7cfc789e89efbc3d1fc0be789e3c8d6c98808bbd3d2cdcffcfa7ef8fef8909b884bbe7fbe7e3c4f44f7de1e8fe09f3c4f1e46b64c4045de9e966e7fe7d3f7c7f7c484dc425de4f)) (d 78 (bKD 0x1c08277399d408fdebcfc7d68f9e08ded11e033d3f0cc14173e865bf6986e821fd45d0ddf79faca79cfc7d68f9e08cecb26480d7f0ce1c134c92fda61da087fc986ef9c109e1fd524e9cfe3f5c5ed792b3c8c53a443f1e6020271e818b1fba70ab3d1490f1ef8fd24da73f1f58bb5c9339194d240df8e6040c8f41147ed30c67a5486e83c7e929d39f8fac5dae499c9d96264ef8e60a0993451fb4c319f44c357af926c023f3cfb6fe3e79f6cbd936119f5a464663e1264f19cd9f7f39c0f423fd0f43b79e7ab7f2f9c7812fa8ca5313f9106984904a9ed30b2ea55d9810644274083fb260c4243c2300735f47e1e2befe91748b9881c0481c529cee05a89ee0c42e014f1170d816f14422c4f2d496b0d73ba37f5a0c022f2a0a8aa0770931ba01b003b59bc1afe7d8f3f3c8d3f8fd747e4fc2f9dcb93346f392045fc79b37679fb970e1b572e4897a9119e3bfbc3dfccff3f2f89c8ef1f85c9e713a0cb647110095e0f15b2d1e71381c8ea2a913c0da165761c89eefffb3fbf6c2c07ec36192c6c236ac197983f7cb85bc1c68e403000e065408750697e95debf2fb64ecbab887399b4644904f7c4a22e5f13aa4f490af7f3d8fa964b9225ea44748ff5ff7be975ebe5ed13a2899d1ba766a0489b34ede6e707c7f23be9e87d39fd1f43f76e3bbdf6fe5c4a10290393d724e0546d3f950ea44abe9e4d79fe819baf6c7fbbf56fe7f1f0f989e13937e154f9c61fa1f4463d07cba5cbbf478c697b2d87ce9f2423fa39bf15c5fb7ade4d842158424d82ec03709fa9365087c54a8a068476276e6983e45d22e1323e1bf0ba2f0ba326fcc6147273a348076d0c77799f4f21e3afc99f267b321d43e641058121e86a7697cc9750985553a930b4fda4fda7b45e67cb9d78f9915695cf18c2e7dace4aade37efdfbaf9a58af92f8d92caa604b762522f8d821129251255bf9b0d8664616f101cbbddff1fdbe57f6f2788c85f05b81a8d62c4f27c8cc4b0f429c58af81f8be45fbf278cfe365b896e3c0bb051f66a3e51ed11b1e6894921a74e2cd1488855443d02c9cd394494736bcaf1751e4d4793a26899ff8c5270eeec908ea3f87eb0e4c38b02ef1610b0e1a13982c00206dc46c2d414c6189841151a03a088d2200780200200c00a78860862867049d1cf8d201dbc5f9f5f2ebf2fb63624bd5f0ed3d9b135569c8cec2f484de1c0c7766c58bbc61f37f33a8f94f0fda7efd97d89f0060860700db969894d8b209f2827c2182a2086bce6688fa45ed04304666455e23ac14a04389a09a29a0770b41ba01cc03b59b46fa7afb6f4de5a8d04b8f2364fb8b4c81144b1b23ec82d91caefa7b41648f8e1fb775309fa793de588413227b0282582322740e84b091d1079f84c84ea9d3c307e38408d4b88801dc955bc7cfcf6793d1e54551193f14c04912c268fa63963abe9e8a2bdbe21ab6f71fcb94f6c98821304a02a0284b08c8125005a25824723c7e2644ef2783ec70f9b3816c44dbf7255f28ce5ec5b51ec064d4cc1a5a7b01b680a89f9368d793cd2d119e8b18b27a33d8c01e6f8a0d7d396c9fd27fa4ff33e04e24e63233e290e0d267938cf89381da418bba0b218d843123b2ea2ea50c30ca9ff67ce7d4584594599dd44696ae45) (bKD 0x1dd12043993ceabbf3d393bd5e26b32345c43d4018780227c678921341f3d75a73bf891c5c86f50091e5b7cf2907e0b93afbf29d1e8881339921f2490009830e9fe9fe1807885903dc5ddfdfdceebc85a1c9b3289d7c2a0314c26a3f6709bcfd880e445241b00754491f977f0f13d0739d87e1f9f8fa3d045308203afc77f6fe4fc3f5c3899af2e20bdcb870f0160cadc5941b3264e7e5fd382f40829884cfd5116541a730201cea1f9a2c9e7d1f2d1af0e5f64593d27c90503ef8418afd3d9b9872548d90e4b3bfdef95cae9e7a3cd214242ebf23169eba6c40b71b3e9f38d5e36a06cfffed54f3d1e54570cbe90da8794101ec00457d3d37e1e0462c4316de3f6ee79f47cb46bc3a79164440962bcb8503a89957f3d9bf7e48a3f0261d34785f7e7e73f94f927c5322610868b073ca2c53112188338931ce5739445d402459fca639cbce29d69f1083229b16403a09cceafbfdf7c4f1a4f23c6480b4340f9862044a4f23c4c7e633f1e0a1452c1b0077ccb93c8f19202d0d01e618811291ca11277e631ea0a87105082180d80389fef3f6e9f93ecc4e62e268b13e9ee66925654a608f285d3f27d2bb39fa7987b7cfa928bcae898fdc5fefcfea79278c92408688a268b0c8902a3304a0c466e56256b3f323b63c1c88a584300e25)))) h (by decide+kernel)
private def bKE:=XO d (fun i=>[JAL,JAM,JAN,JAO,Ji,Jx,JA,JAP,JAQ,J9,JAR,JAS,Jo,Jt,JAE,JAT,JAU,J4,JAV,JAW,JAX,JAY,JAZ,JAA,JAa,JAb,JAc,JAd,JAe,JAf,Js,Jy,Jq,Jv,JAg,JAh,JT,JAI,JAG,J3,Jr,JAJ].getD i JAL) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uGS),(uTa),(uVb),(uGA),(uC1),(uaj),(uFU),(uVc),(uaC),(uFJ),(uBp),(uMr),(uVK),(uB1),(uUt),(uMU),(uQJ),(uD2),(uZB),(uI),(uF0),(uZp),(uVs),(uQo),(uEL),(uVT),(uSj),(uFm),(s 6 10 14),(uVx),(uE6),(uBY),(uSo),(uV8),(uaa),(uMT),(uTT),(uId),(uV2),(uIu),(uG9),(uCS),(uaG),(uFT),(ua8),(uYy),(uSW),(uLI),(uNw),(uEU),(uJ3),(uET),(uHk),(uCZ),(uFC),(uGf),(uak),(uBR),(uJq),(uIa),(uD0),(uB3),(uBj),(uEN),(uFr),(uQw),(uDV),(uJb),(uUo),(uV3),(uTN),(uFl),(uGv),(uCo),(uHA),(uKr),(uSa),(uMm),(uQH),(uF5),(uKh),(uG3),(uQK),(uN4),(uQF),(uVu),(uS6),(uC0),(uE2)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 6 7
private theorem Po {c:Context} (h:known c (follow LL.get 101 true)):False:=
 Gap74.udp (d 112 (bKE 0x7127f273369f8f4fc9c6c533945c30d7ce93139cbcc327248ae9753058031dce6763748880bb39be357ce7973df24689a039b2a1176fe41c4ac7927a2e8cb3a8ea528ca4f8fef2d7d444503d99641193270345538200d049bf8bb1f9af2d7b6c9b21cd7708393c336c1b1ac486215079989e65b841dd1e5fdc0a72b90440bf988498d8d0b0038280d90464c9c0d4fe2e838da2f44fa63cc5769d079c4a750bb9389f7109a88121313e4e5dcc49771b27f022331e269824a66b0a3131b178074e06840120a75f8bd6c59e4c5e4cdd44ea17500f0da9c120f5d40ea1b0181a920d344a5b6076276877d602c3d680342b44216846302f80e021f) (d 107 JA (d 118 (d 78 (d 102 (d 154 (bKE 0x4393f3f3c6f2de4e0f10bab92c4364f15271d9b14041e0369b271e2e3413134f1241844c704601d4c42de519ff93fb6f29e93e09819d82d3ba100f8be5ad024d00b4968fd7c7f23e2ca9f42910721b1912c071d6f12b90473fbf98bf4bc702acd11720f93e892034773e09153e4f93faf0a44d3e503c07d4c423a0f) (d 81 (d 65 (d 80 JAR JAS) (d 113 (bKE 0xb0bf3f3f67e1cec6c9c4fc16a7b8ba188878b8211fca9ac6c9f3f5cd3cb08a9c3e25d9ca67202148e67508035458bf7e7c9f6c99b2263ab464cfcf80417930a07dd06313dfd66e4850411e91b22091e39bf7e7c9f6c99b2263ab464cfcf80417930a07dd062d3dfd66dc850411e91f22010e28f17efcf93ed933644c7568c99f9f0082f26140fba0c5a7bfacdc90a17e91722010e44e5e7e727620c825143040613e010d0227be8d38e150fe6a5f3f3e4fb6546a151d08136740094469fc8830e6c28d27cfacd3cfb2e21d0ee3e2f3f9cae0f42a14ab1e09a7bec525046429e9a14274d26a7df4901a8e7d381f8def7a3c6319902f1803e8b60a27a9b0fa2400e259103f93d40f40c1fc2308fdee63520d1b8e248ce2f9f9f27db2a350a8e84e33362092e28d3f916a349f3eb34f8e198bea65208324f09806a5408733a9b87cdd187a3c9f91644d341700853dc07b8411cf1fa6f914204788f20a236341e80ee4880fa077897795f88ebe97c4f974f62eb2f25c8ca607591496e4f02827b281c7e1dc6030780c6bcc964571231493c8394dd10c403c925c0c6a02ac4a1102041a01099f9a1408442b9fd5f906f9a93c3e47049dc1a9f1184c2442f9719830660d0e9dbd8c4613f27e6270888279fe7ebdfede55c9e5e4be75374661be9bc372c8815c595bd4592ba3738aec58319739710d9c2f838cd8f0a803a28ff3e8ebfe3e8eadd2b086b76dc37265e1e9a0c4ca854849b0b0e8ee626062fcb2b1308e84318310d900a603ba1c8d079f8bfc30b6b23ec2c6050cc04e422e6d9c5c20b04263160e3462a1c00ff9fd17bf23e3a202b484aa43094908051d094ae4205c7e2e45c7ebf82043d8e0e236302300e7f07bfa7e4fdd99485cac92c32220a90d52046e8c519fee3b31e0c446261d80ee473551412a753717fcfa9f177fdef46fcdf0fe63c4768c530fd2785c4689b4e60c0982b0e1876c3ca634c772e2dc0b8efe582b02602fb0e424e6c786801e24827fffa3d6eff774b8fc0fe5778c408f1e4876f038945686702212ac366b4239239dce3703897c89444217d6210536402f00e7af8743e467c78f9724d17520f5041fa3404f38fd0acc60a2262a1980efaaf163f88d7d78f8577371704ee94d39b819ba506f717292ea1369087632b0337e2b585857720e5273a2a00e7f7baba3f577772ef3cec55d3983baaf15cb8889ad1529daa15784a4959b95dc5c1c6c4d2d150de0e4363c2b00e73feef285697f7f1f0fc8f04cef03d2f11c2f1046f4bc20110d2096fb1c4709cea0082886210546342780ebf776f34f776f371f81c466a71846d4e75228985a9513f65b25fe851281462d8e0e536302400e08b208b9b96ebf9ebe232bc7e7c9f64081028478742c44832066c9fc08906085b0a349f7e9f65c44611cd660e4dfefd7c3e7fcb91222520327aec8c0a8da7b3eac593f8f3269cff40d83f1d5bbf88ec5a10ca2248141183a44403683a279011144af1e0fcff0203c4f940719b9a118074fddd5e5aeff7fe7f8fc9e49eca13028146a9e0989e5365040c51264f994c973f93f8fd66c712c3731c9022fbbab875caf0b6497d400bafb543e4544036720743d2c8b9108a1c522814b647ac845223f44a281806c805501e54ff3efebfe3e8eadd2b0beb76dc37265e1e8dc3132af4844ab0b0ee626062fcb2b0bf280c4363a2680efeee86157cf93f3ab74ac656edb86e591f07e3718b2e32770e1dd8b062fce5c2f9380c3363a2580e62be7e7d9f0ce8d42a3a1306db3362092e28d3f916a349f3eb34f8e1a85f7cffc7d9455281d350cf410449c51a7b90b28a9faaf4f4f8e1884e55) (bKE 0xdc043998be943d9e154b1242ca6088c93f0c902da08a7f4515e7d2c4312bcd46d1df5a1ecf088e8e2bae532416915c9f8248afd145f4fa301446c543801d012a04399d49afffc717cfcf678552c4907e53044649e78c4f0816d4ba28b73e9621b15e8a92894ce8f20414f7a3be3f3d9e154b1646c92e7048905c4cbe3fc3159147f4515d8e1a93e11))) (d 64 (bKE 0x1006a3e1e7ccf868c2ec07cbf1c66c0f8827e35c428f0c22d90e93eb8dfb82422c1848c684401d4025e1e7ccf83430bd0e7217e2c6740fa431b6fc0c34c42527d58dfb1e0c3462c1f80e25e1e7ccf83430bd0e721862c6740fa431b6fc0c34c42527d58dfb1e0c3462c1f80e73c32f9c7831199592c4ebe983ca42f452db06885ec19b21b9f0ba83d7c7c4860e426302380e07) (d 80 (bKE 0x20a542c71021cc9e1a1d1afc7cf879f188d9e098db1454c32921b93192640943e12d965fa7c44d061931b1140768746bf1f3e1e7c6236782636cd4c32921b93192640943e12d965fa7c44d061931a10c0713c3de9e3f83f008c285c6c47a016309ca4eb815c2c4cb4b084f4f2e5d051131a104076dbfcfde6f0198bf062218a8fee227919c40e2003889e184738847f71b93d9fa33f8b440a7120e70d081cce275125d7ef9f3cf9a3c9b07dfa49ea5171e1f725d3c8dff397ac5e52f168706f97ffbf5fafcf9f1e7cc8f26c7abf48fcb177e2766a7cb8f879cdf7009e87b9787e6ba904d46fdff3e04c5e11110c45e91624c0041f04089569918d4f6fa4c7c92172260915f620e334402580ee404563f8cfc7f3260f7c9b6a87e73e3cc8b3094fc257f8d3f4f77a1e86a67b0b4e8cfdff9f81989df9783a89c88987909d020bc191ab908f228ca7afe998fc9a991afb888c63a3c3f9e7c5ec760ce5fae83c2226e142c2b30ae285a02adfce637e345c162d98831118c88e03b2881b4e473021e1e587c8e7a3cce582c7e3e110452c0e4b0045897849f25104711641426c683e01d849e1f1e13c8e4e89c7e3f09c138fc8c66a082938624ec7810b885113c044be8e4402fd7410e6687e978f8b909d82b8080da68a8101134ae7237d3f42a1051a3150d407453e7fc78b207582e62b832a24ab078ac11ebce0de295128586304123190e4075fd7fe7f0388e717b0fe3f18c3939f43e90e2c5657f18e56f445ffa9cdfcd97e0814044670729b1b140076f0944dbcbbf175f707c61b0595601392d12171780c46080ff27c5e9e6eb1830c98c88403821cc263d0fa6efdf2f5b6d2b596124371b13d494c5150ffc3f337f2c9f0d0b7711d0f9cbe7af3e0447238476648115a23f0649c62c7f26fca4f828cd8b07203b38e87e717df878c889b219480088c86a281893461697d48df4a4fc1468c5c3b01dc83c3ef83f0791f8584e5b0528ef00e402660431ff044fa0fc1420a146301d00fa1f4c2f8c5923ea0e17460444a214efb833d327e0a246261780e6ae259166d1fdfee310ca2fb4d180882af00c6b07c0b3ac573dc3738c2bfa80670acb7849518b08a03b3955c944f179e474e938fcfc4647231990fc4af1e3fc085c9f280c336241a80ea25245) (bKE 0x20a54e2043789f8f4fd77c3ee58f8ef09f261b29994fc4ecbe6b01327cbd3b2653b1c3a0f70acef1f18d27dbed3dcba424a4c6c5b01dc8e67526affd74b1f1f4f2efc7879174e9646d7d48edb25b0091e4b1ca8e794828494e07c03a28af175f17e57eafb5f164ab625e16c9f23640228de4f5b1629e0b42db2d0a2a1f978fecefd3e5a96c8390d8e8b003b68b17f7713945ec230a3e85cb20311844e0c83081ec36770afd447e165bc2088a583f01c3420131a3f7f1fd95a8bf08c388beb0baa81a11c18389aba3a38d87f62bfa462f2642f3e06462fb88948fb9010ea7937ffaf29f09c93b9f4460bdd0c6c9a579330488543c480924f48532406122970fc071e2f78323c10571165303479525055fc0009d3f5404023120c007696510299c8e675370ba2efede9f2f8af71e82d2e5b3b904469303119760cef68b158fe70393f932988c2fec44745de116be5efd3efa72e577668178ed376ec5122d0d804158436d0b92ecebcd021c289f214102fb11250f670faf97de5ee51a341dbe06808a707315c889efb3a928a02bac8204d4e07203c63f83faff2f9fb3f0e47713b1e3f337216306265f0472a27f245cfee6de5958a004ae7e44641e24825f6efefa723f572f3405e17a3765e88b4270082b0376d05c8bbff0e43e428205f62219fe47ab24f11efc9d13a81308461d0946661805213c0121590e1212b8cbe8e51da1a191512806572b2279ee7a4f0f8f09e472744e3f1f84e09c7e4533504149c312763c085c42889e0225f4722017f345f57c6c5b20aaa478b417211e832891e4d08c82bcdc0479dc970acec7b98637d2c0b55c212546322880f347f1fdf62d9447b3417208f20aa27188f0684641cf3725c970acfb0a3f530c37d2c0b55c214546322880f7aff16c783dc0bd706478428af0b8ad94e706f18b800805808246301b80e2c72021d5c651717be31640fa84e20e14f7b837885bc1048c3c2801c10b4723ab78de2dc5fc9fdc8a7a4f82606767f4201f1fd024d0575f1fc8f8c9a7d0a441c86c584201c4c68bf3cafd4c464c017b688bdca5640645712f9b3d86cedee037217a7e0e4462a2000e68bf3e0c464c3ea8a5640642712f82f0b3d86cedee037217a7e0e446261d00f82256812178041020c0a802090ea0e21c30119dee69343ef9c5b1406fd06ece0de9fa4041230d08c07712cb3955c8e2a25a4d))))) (d 4 (bKE 0x533ba54777bedfcb89524c60727ae49c0a89a7f06343a9127f244179fe81a2cf30d077cdfcb89524c60313d724e0544c9ec197562c7f244134ff40519b170e80715e3bbdfb75f97d58ba9cd6a09313e89aca9ce250fb95cc35a39999fad2c21e31015ffb7e5888829028262980a169e9aa8aaba787a7d40a1574f3b86fb7b7a6f2d5e96c5546c8e70672d370653a4fd86c4a1b5a8d4fed26833cfed04053f7dbdbd3796a343a8aa36473833969b8328e69fb2286d6a355df4f69b3cfed03e51dc4ee9524cc0570a3ef8faf0f5e288d4d8a13c7541fc11ca6393d054d45e8d0fd4a9929ed44c1884c604701f245f866f19de3cdd1e47602e7711a6a789e0c0230541f62bf04647e7c2762720408108066c60e426382800ee47e7f3bc7c7fb1cb10020524615c1041811fd2c5fd0fe8210127f40611b1b0f0076f3bbc79f471fb28f23a8238988689b84ee505c96ae7a4ed1151176969fa0a02039cf88988c9fa9bc191bc4fb7f6e1c5e36a3648cbb60dc3054a3533c266e113bf923137091b42d45a712a64ecf08d11b3cb3c3eedf1f23223036fb1862498e0e403afb7de2bb5c244b42a44e286132e2fa7d221558b55d3d0a19e7ea06a9b8684020f7f67604620c21505410605e484410a3630420b8550202311b18108e7a3f48c2f7f0508ee0e62725e579fe78062b014141581e411508e310ab950003410c6189ebf430f3f90e0e2353a2100e9efcbb2e11c1e48498a9138a184d227d042409b16befea3eaec19fd0661d24e1f) (bKE 0x13498201cce27526a7a269346bf1f3e1e7c623678e23a9a89162fe19c103a1e80207ecb2f53d2a41864c6c4101c4d7bf3d1e5386244b18c7e8a822243fc8043342194f6bd4d390ace9621bb1e8252080585f9f9fa3f2e763686e096b9ba981a178223f9303879b858da9fb5fae69e491ee5e221a0e1aaa3a9dd0b7f26bfe5e2682f4274230e9ee2662062043f084aae968e3aadf9e663b28aa4abf6221b0f02ce368fa93b17e3f3e4fb64cd9131d5a3261f9f0082f26140fba0c609efeb3724282023d411847770e8f41bcdcf1d08c62170fca4f021070f810fc81a9f09820498b8680392478a0f3f6e27f9f81a09d7978389e626822042f0648ae423a8a34a9f7ea663d26a848378928fbb9d4fd1ebcfc7dc8f26c1e5f43942e3c3ee107c7a339feb0dd85e511a8fa1c1aefb25ce7c7b2e2c3a583df4463e384b0049e137f50aa676520a124361b80ea0efcdf9e0265960a83fe010a903a0229f7a86348a102fe20c236341b80f1cf1f05512c1d2c024f9a3c43c2be5839efcc544d872c0a214321a00ebdf9ecf09c308458d634028844487f90086684327cf534e0ee9621aafed27be5e6f04a890c434e146012607c6047930e97aa39b1e17aee6a70b5dfc7c04a4442c834ae2470148b8beec050c2d3ca469b1e0a3462c1c80e80733b911b5073f0fc44e9f93ea6174c00673d8a85e9a2487509cd4091603c925a69311b4f2526420c4c644f01ce099c1f3e67729e69e12490480068a05b722434a4b48b47989e69eb238f63c1c88c584501cd7e75dcf678552459189eb94c905c5cbe3fc11c973ea6db1c1446c543601ddcda1945bfc9cde8c9fe3faf0b95ef9359f1394bd10a477f1f440907907cfc7ef0d2f04b4f2249082931c14407723eb78fb173f1f4f87a7d4fc9f661b1127a8b0c24e9334424531798427c4090790185309fcccc4c3a53c892420a4c745901d4d517e27bfb64c410fd41450f61793f4c59b02d2790410363f1f23e7f040398e1f17f7170f1ffb97f796210f83d89287b0bc827a31cf06b27a080d8fc7c8f9fc2003d8e0e236362480ea617177e6fcf0130d10526c95c313d143fc753ef50e70611b150c4076d0be2f3e4f5f69ed3c4a4821c4504e5f92415330913c9c887e564aea7b4fb21656638390d8c09403b91f5bc5462f8f8fd8f6c7963db1e314c44835ec1fa4f74712244e2c449f279fa4f3f49fb58f6c7dc47119158e29ade5c5c3c7fee5fde78043e0f40ca1ec2f209e8c73c1bc9e88d8fc7c8fdcf50c3d8e0e236362400e41))) (d 119 (bKE 0x95081d41a71153f70fcfd53daa78a94a90bd00f34a5060e9ed63524a826a5863524f3074407a04605553e33a548e18bc3e38b0e3a986ff7cce6044da941296418ec9a211409c366854910628416ab7dcd4864f7e8242fc44456fc4fb6f7f339810ec04528252c83120d81a211409c366854910628416accdbf4864f7e8242fc444c6dd4cfcabf9e026a82936498598a903a0229f7a8635f842fe216b5e3f3d7cfb3e1a35e1d0be625c73005c9f61793168c5a9f67eb36efc105f621e24f3fbe7cabafa7b4f129208711427a7d8c920a998493d3d27bba7b4fb26878e1eb4fa7df0fb7a1ed0f10a4214804676840d3cc330920380dc509dca81a40ddd0f687d84d713fb90e2633e5fef9f6f4f69e252410e229323d8c920a998491cc8ccfcac95d4f69f64ed8e1f32e0f) (d 4 (d 154 (bKE 0x38aca3cfd78a7b4f095b9247e1313d62922094922fcc1242598cc7f48a46e4f8901ca6c604601d4ca4724999c5c5cfb78fd72bb8a14e2a0ba1e01400a889e593cb25ecafb10198e1b13f8ba7e7f5e53ca7c987494e288989f9249244237ccd0b8e663ba4923f27d080e5362c2200ed67f8ba7e99cc08072389d16095207e7038acc62ba47a23dc13dfd66b40b9be0e536302300f231b747def8f00383880a049180c04b824a0009f0e97d439e0a2462e1a00e0d) (d 108 (uak 0x1ab7c3d5cee05080c14a2b0589fe128c0042628090c9eb028a010a21109f7143b2997d3e84) (d 102 (bKE 0x25420711547ebe3f27b2784aac92390f09eb149104a5517fc091f020972fc48d44de9f420414d8b89003b38356411730ecbf7e7c9f6c9b70e9e4d8110258af2e140ea2653dfd66fdf9228fc09875278ff0fc38fcef0bc6310cc7027cfc630042f0c0431c0a9e4da05338014fca31fcf0141051218839518e0a4039bf7dbeb7cfdad93fa6af0df3fc7ec34bc98d98b9be27891f4d2f5fbf5f63d7ef99583cfdc34fc89d23cc149641178209c81a1627c0fdfbcc3336cd3041233042809c26120a912c312102d4adca6627898a812171084151cc89403aa324bfc39feee5f25f975fba318b9e3cfdda9c7dcac9660bf584c5b918c2bf647f58ac1627f2c5616458caf82a47f97eb7ef99f3f4bf2fc8eef37780ec1964cb41d8df40ee27f7c4762cb148b0ef54112094ee091e6fa1b7682a23fc65f6ef2e99cfc504a822828a09b6e816936444000e7a2fe23b9389f1d2b1629ca731de8478843ac142d92904705043880978c2c1408f61060c4363a2680e2c7b3d4ddf8ff1db6c225c3085491d0104f2eb61a450817f10611b170d8075464aff0eb5dd7cafcb9e47cd248b9f99f37f0f32b2c05477b95c11d6eb1582c52d3e8f01ca6c604a01d0026f2dcff9fed3e3f7176b134d031b1bd55c002c414c0c4c4c872f45e8cdc40ac80805f310721b1d134077eb73fff7e471ec78432c724528c5f4712b805645c1b9c715c7c3ec7a26c79095a0817f10611b2013c0727e1dfcbe7916919342412462104fd341e066923f42419ddc4fa4e70dcb75fa35f97cfeced33973b3b3b0f18d899c1c5cc8c2f757030b474f585a4f4c2e6462358395912a3791543915f825392806e2e703a402cc046147841179a1ddfb7086f00e7387a313402e251883311f5fb38531396cf77f9fc3fe9fcfd454dc5c1d88097cc4e3c9c5c14ee44414773fa19919ef074fd208b0fc68b575fb265c0d94268593cc8a02277b026cce75e8b9638200d8a86803b8857c7f7e3f6fb6f8da9dd6c55618e4f679d9344ce4934c057ac71b1638597fb1d8b3c7e572fad04d85e250beff2a0960b4e19828642d8ac07bc3a2cc81241ee4522a32482670bedbf1f9fe4f87e699a6ac187d344ea601248d91769a5bf2fc34c7ca1875038fe7cb2f96ff44f9aa680cd329b41328828acae597e8a08e1fa4386a4faebeb6b02a7274f0b672a67078303ab23ad2d2eba267638280d8a06a03bfffdfbff9e78330c5831a46670313f899960048962ac0ccb19c7ee7d436c3f243838cd8d89203f479f8fd1f91f3fa9818d1a2509812258ab267fe4760c4831f94386affc6c8b89e427c7ebe3f27b2784aac923915d62922094aa33a4904b97e246a26f4fa1020a6c544401d9cbf1fcfba78a79c8a428688a268b1c8102a3304a0c466e5625733eb23b31e0e4462c2180f6411523c1c8a87c209e4fc16739fd1fcfdd85984e2c21f20b82189c43e81f4e66303272241294b93440820106040d18d09003b41445fb75f67bf3f5f0bf164b14329e9462795b7505b4b168352f42bdc97dafd88144a1b4fd104b7df245fbbf22fafaf2be59e8ef4966f3bde86f2a52124bf16ea2a0a29d3fc80c4362c2000e2beee8927e2f5e479f73e09c0aa152e289cc415d6c9391525a0b4fe4e910beaf15c4fd536b69f44810036322b80e2a35bbfc7f7f66c00e0ebc4b031fac19ff95279f9fb23f0e9fa81a3df099f8df9f7e7a79fc169f1a4cf70f4654852e5b4a13a7c26183cebc5ebebb5c25e3c9f9c557c3a306abbdd7a8f98e0a336241780e2826bf8d7d3dfa35f97e2a294353e51269ea78fa84f8a5a1a9742fb97ac156d3e826223be24eefbf0fa3f2e3fa98b8f1a642a102974775e8e408d069f48190bf233f7e84bb9d3e27f53e7e4f24f6914824728410759992c4c9229069dce705389d93ebf30da7e0826baf1a5b) (bKE 0x1e8a453389fe7e776770e5fa16c755c776593cbfd2a8354e272b8d1c2f137cfb50389dd50f841338fabbe7ef97d944ca6991cd329ba09a2281912ff2e14cfd2fac092f3f503a4de253b921fddd21cdbfd13f07d6e800db96f1b9c904770808b7c70c727e40611b170ec07164c880347f7fe58818e18a4ac890a2998ab388c10a83330aa21f384f22f114202fa20c2373e2180ffdfe3d0f286386392f23c68ae62bce11c21706e71c2b9f23c4f26c7914202fe20c2373a2380efeff1e879431c31169192a343f0794671815495c199c339f23c4f26f15510e0c237382280eaef7c71610ef92e08df184cf07d0f0cb3c225da439e0a246261900f7abd7b75e5d411411e7a4ca1fcb63d51591619dd5452f5d7d4874fa261ccdf2afabdbd74b94b13854c151160698015e946020ff890378e174ce7fa7a9f6f4f49e52b14e04d66630494c12212997e64f0028c467f992415e7c08204be57d37dbcde8de5a3d3e96c4aa364f33969b8329d27ec36250dad46a976819e7f68214ae1b)))) (bKE 0x198d895399d41a103f6969cfc7d68f9e3af688f0b8f05f8e58a0f9f4331fb4c397c208ea36875678fda7a73f1f5a3e78ebda23c2e3c17e396283e7d0cb7ed30e5f0bea2e87363bed79f1ecbd0e920f7d0dd38e0ec4167c49fd42b580fd16828490d86c03d2a2e7de7dba7c9ec8b99c4ea08c4ee652133b604e511121e808d237f2a41bcf424248835fff57bf1fc7eb8d3a2fe7c79397ae741945a5fe3cd8b1828c93265ede3dd387f9f6b08895bcd1cce471279d49b134da35f8f9f0f3e311b3c711d4d448b17f0cf081d0f44b6597e9e9520c326321f00ea04f29aa8f0740bafd1eb2b2ea1132f151e5e0a265d3a0b99021e0168b7e0d0f9e2486f57baa84438e9de73f52a44e81f4438918988fc1f38c0c24a542b01cfe1307c3f3f1e87ac50db0c8ea609063d3f241022d045279f27da67e7d2c43da9fb7efc8e7d1f1fd2a25474a5ce901285c9fc289061cd851a3fb0649d3ed03ba7c501f17e7fcba8be60d05d09d17044217a7b12243190a349ebf48121f9f24c43ea5ec7a33c76711f829721bd4024792c09f3ca423a3d31fa33f1f3ec4c99c7e8d9403d93f5430647b0493f61a5f3dae434a1e44d5c9f9fbfd8af47c0f0aa348a505cbe9429e2b9709219a05c97278fa2c644d3e9621fcff222b)))) (uTa 0x4feacd29f8f4fc9c6c533945c30d7ce93139cbcc327248ae97530583f9cce665b6e9)))) h (by decide+kernel)
theorem SZQ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd Xk pQ sN:ℤ}
 (r0:AC6 Nk KW)
 (r1:sX Nk KW)
 (r2:0<=OV)
 (r3:Avo OV Nk Xd)
 (r4:Af3 OV Nk Xd)
 (r5:WB PK KW)
 (r6:A7c PK Xd Nk)
 (r7:A0T PK KW Xd Nk)
 (r8:0<=O9)
 (r9:AWr O9 Xd KW x8)
 (NG:bZx O9 Xd KW x8)
 (NZ:Aa5 RG Nk)
 (OI:A9P RG Nk x8 Lr)
 (OZ:CD4 RG Nk x8 Lr)
 (Pc:iX Ri x8)
 (Nu:iX Ri RG)
 (Qg:Azl Ri x8 RG)
 (OP:0<=TU+sN+x2)
 (LQ:0<=TU+Ms+x3)
 (Oc:Aul TU sN x2 Ms x3)
 (Ot:Bsb TG VX sN)
 (O6:0<=TG+x0+4*x3)
 (PM:BMd TG VX sN x0 x3)
 (Oo:AGY x8 LH)
 (Pr:ABR x8 LH)
 (PN:BC2 NJ pQ LS)
 (VR:BC2 x2 x3 LU)
 (UW:Aa5 x5 Kp)
 (Qo:Aa5 x6 KN)
 (PT:Aa5 x4 La)
 (My:Aa5 x7 Ku)
 (TS:0<=Kp+La+(-2)*KV)
 (NA:BB8 Kp La KV)
 (Vo:AGY LU KL)
 (Vg:ABR LU KL)
 (WK:AGY Kp MI)
 (yk:ABR Kp MI)
 (VH:AGY LS MU)
 (Sj:ABR LS MU)
 (XZ:0<=Kp+La+LU+(-2)*MJ)
 (Tw:Ecy Kp La LU MJ)
 (Rk:0<=Kp+KN+LS+(-2)*MD)
 (RC:Ecy Kp KN LS MD)
 (Sl:0<=x8)
 (PZ:0<=Lr)
 (Oe:Ar3 x8 Lr VE Xk)
 (Rb:AUk x8 Lr VE Xk)
 (TM:AFD Xd VE NJ)
 (St:ABe Xd VE NJ)
 (Sx:0<=Nk)
 (r50:sX Nk Xd)
 (r51:AN7 KW NP)
 (ZM:WB Nb OV)
 (r53:0<=Xk)
 (Yh:APf Xk)
 (Vh:0<=sN)
 (Ux:ARH VE x9 x0)
 (r57:AXK VE x9 x0)
 (Zy:AFD x1 x9 Ms)
 (ZF:ABe x1 x9 Ms)
 (Wi:ABe PK x8 x2)
 (r61:iX VX Ri)
 (lS:WB VX Ri)
 (r63:AV8 VX x3)
 (r64:AeC Xa TU)
 (r65:BT6 Xa TG)
 (r66:0<=NJ)
 (yU:0<=Xa)
 (iW:0<=x3+NP)
 (kQ:AV8 VX x2)
 (oL:Ap2 x5 NP x8 x2)
 (r71:AyP x5 NP x8 x2)
 (r72:Ahc x6 VE NJ Nb x8 x2)
 (r73:AmT x6 VE NJ Nb x8 x2)
 (qJ:Acp x4 VE NJ x3 x8 x2)
 (Zt:Af4 x4 VE NJ x3 x8 x2)
 (lG:Abo x7 VE NJ pQ x8 x2)
 (r77:BLT x7 VE NJ pQ x8 x2)
 (wB:Aa4 x5 x6)
 (r79:Aa4 x6 x5)
 (lF:ATp x5 x6)
 (r81:ALU x4 x7 x6)
 (zO:ALU x7 x4 x6)
 (r83:ALU x6 x4 x7)
 (r84:ATp Ms sN)
 (r85:iX NJ Ms)
 (r86:WB NJ Ms)
 (r87:iX Xk x0)
 (r88:WB Xk x0)
 (r89:Bbf Nb Xa VE)
 (r90:CYJ Xa Nb VE)
 (r91:iX pQ sN)
 (r92:WB pQ sN)
 (r93:CYM NP Xa x8 x9 VE LH)
 (r94:0<=NP+(-1)*Xa+(-1)*x8+4*LH+x2)
 (r95:BT9 NJ pQ LS)
 (r96:BT9 x2 x3 LU)
 (r97:AuK x5 Kp)
 (r98:AuK x6 KN)
 (r99:AuK x4 La)
 (AEd:AuK x7 Ku)
 (AUs:ELo Kp La KV Mq Ku KN LU KL)
 (Adu:Czw Kp MI KN Mq Ku LS MU)
 (AeV:Fyo Kp La LU MJ Mq KN KL)
 (AZq:(0<=Kp+KN+LS+(-2)*MD+Mq\/0<=(-1)*La+KN+LS+(-2)*MU+Mq))
 (Af7:0<=-1+(-1)*NP+Nb+(-1)*Xa+x9+2*x8+(-4)*LH+(-1)*Mq)
 (Ajv:Hoy Kp KN LS MD)
 (AcF:oW LH)
 (AmX:oW KV)
 (Ak5:oW Kp)
 (AcP:vL x0)
 (Am3:vL LU)
 (AeJ:Ar2 x8 LH)
 (AlZ:oW KL)
 (Ar8:oW MI)
 (Ar9:vL KW)
 (Agm:Ar2 Kp MI)
 (AuN:AOl LH)
 (Atd:vL KL)
 (AuO:oW MU)
 (ArY:vL KV)
 (A4U:AOl LS)
 (A7h:vL KN)
 (BDD:vL MU)
 (BDE:vL MJ)
 (BDF:Aag MJ)
 (BFQ:AOl MD)
 (BFR:Ar2 LS MU)
 (BFS:AOl MU)
 (BHe:Azm MD)
 (BKV:BAI KN)
 (BKW:BA7 Nb)
 (BKX:Aag MU)
 (BHf:BAI MJ)
 (BHg:Byz Ku)
 (BKY:A3c MJ)
 (BMv:Hoy Kp La LU MJ)
 (BMw:oW Mq)
 (BMx:CAH La)
 (BPq:BA7 LU)
 (BPr:BA7 KL)
 (BSw:Azm MU)
 (BV4:Byz MJ)
 (BZs:BXh MJ)
 (BeH:BgE KN)
 (Biu:BgE MD)
 (Bnq:Bvq LS)
 (Bnr:(0<=-1+x2+(-1)*x8+2*LH+2*Kp+KN+(-1)*MJ+(-1)*Lr+VE+Xk\/0<=(-1)*x2+x8+(-2)*LH+(-2)*Kp+(-1)*KN+MJ+Lr+(-1)*VE+(-1)*Xk))
 (Bns:(0<=80+(-1)*x1\/0<=-81+x1))
 (BtI:vL x9)
 (BtJ:BAI MU)
 (BtK:Bvq Ku)
 (B7C:vL LH)
 (B7D:CSo La)
 (CE9:vL VE)
 (CFA:Bvq KV)
 (CFB:BnK LS)
 (CFD:Bvq MJ)
 (CPA:A3c MU)
 (CFE:Bkc MJ)
 (CPB:Ckb KN)
 (CFF:Ckb MD)
 (CPC:Byz MU)
 (CPD:CD8 KV)
 (CFG:CAH Ku)
 (CPE:CD8 MJ)
 (CPF:CAH MJ)
 (CFH:CSn LS)
 (CFI:CSn MD)
 (CPG:Crr KN)
 (CPH:BNr Nk KW)
 (CPI:Crr KV)
 (CPJ:CH7 Ku)
 (CPK:BgE MU)
 (CZ1:CH7 KV)
 (CZ2:CNs Ku)
 (CZ3:CH7 MD)
 (CZ4:CNs MJ)
 (CZ5:(0<=1+(-1)*LU+(-1)*Kp+(-1)*La+KV+KL+MJ\/0<=-2+LU+Kp+La+(-1)*KV+(-1)*KL+(-1)*MJ))
 (CZ6:Dq2 KN)
 (CZ7:C8m KV)
 (CZ8:C8m Ku)
 (CZ9:Dq2 MJ)
 (CaA:C8m MJ)
 (C2a:CSo KN)
 (C2b:CSo MJ)
 (DJp:CSu KN)
 (DJq:DR5 KV)
 (DJr:CSu MJ)
 (DJs:DR5 KN)
 (DJt:DR5 MJ)
 (DJu:CSp KN)
 (DJv:CSp MJ)
 (DJw:DHM KN)
 (DJx:DHM MJ)
 (DJy:D52 Ku)
 (DJz:D52 MJ)
 (DJ0:Gk8 LS)
 (DJ1:Dq3 KV)
 (DJ2:ELp KN)
 (DJ3:BiC KL)
 (DJ4:(0<=-1+(-1)*x2+(-1)*x6+(-1)*x8+KN+(-1)*MJ+NJ+VE\/0<=x2+x6+x8+(-1)*KN+MJ+(-1)*NJ+(-1)*VE))
 :False:=by
 have r:present (jYN x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd Xk pQ sN) LL:=⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨r9,⟨NG,NZ⟩⟩⟩⟩,⟨⟨⟨OI,⟨OZ,Pc⟩⟩,⟨Nu,⟨Qg,OP⟩⟩⟩,⟨⟨LQ,⟨Oc,Ot⟩⟩,⟨⟨O6,PM⟩,⟨Oo,Pr⟩⟩⟩⟩⟩,⟨⟨⟨⟨PN,⟨VR,UW⟩⟩,⟨Qo,⟨PT,My⟩⟩⟩,⟨⟨TS,⟨NA,Vo⟩⟩,⟨Vg,⟨WK,yk⟩⟩⟩⟩,⟨⟨⟨VH,⟨Sj,XZ⟩⟩,⟨Tw,⟨Rk,RC⟩⟩⟩,⟨⟨Sl,⟨PZ,Oe⟩⟩,⟨⟨Rb,TM⟩,⟨St,Sx⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r50,⟨r51,ZM⟩⟩,⟨r53,⟨Yh,Vh⟩⟩⟩,⟨⟨Ux,⟨r57,Zy⟩⟩,⟨ZF,⟨Wi,r61⟩⟩⟩⟩,⟨⟨⟨lS,⟨r63,r64⟩⟩,⟨r65,⟨r66,yU⟩⟩⟩,⟨⟨iW,⟨kQ,oL⟩⟩,⟨⟨r71,r72⟩,⟨r73,qJ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Zt,⟨lG,r77⟩⟩,⟨wB,⟨r79,lF⟩⟩⟩,⟨⟨r81,⟨zO,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩⟩,⟨⟨⟨r88,⟨r89,r90⟩⟩,⟨r91,⟨r92,r93⟩⟩⟩,⟨⟨r94,⟨r95,r96⟩⟩,⟨⟨r97,r98⟩,⟨r99,AEd⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨AUs,⟨Adu,AeV⟩⟩,⟨AZq,⟨Af7,Ajv⟩⟩⟩,⟨⟨AcF,⟨AmX,Ak5⟩⟩,⟨AcP,⟨Am3,AeJ⟩⟩⟩⟩,⟨⟨⟨AlZ,⟨Ar8,Ar9⟩⟩,⟨Agm,⟨AuN,Atd⟩⟩⟩,⟨⟨AuO,⟨ArY,A4U⟩⟩,⟨⟨A7h,BDD⟩,⟨BDE,BDF⟩⟩⟩⟩⟩,⟨⟨⟨⟨BFQ,⟨BFR,BFS⟩⟩,⟨BHe,⟨BKV,BKW⟩⟩⟩,⟨⟨BKX,⟨BHf,BHg⟩⟩,⟨BKY,⟨BMv,BMw⟩⟩⟩⟩,⟨⟨⟨BMx,⟨BPq,BPr⟩⟩,⟨BSw,⟨BV4,BZs⟩⟩⟩,⟨⟨BeH,⟨Biu,Bnq⟩⟩,⟨⟨Bnr,Bns⟩,⟨BtI,BtJ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨BtK,⟨B7C,B7D⟩⟩,⟨CE9,⟨CFA,CFB⟩⟩⟩,⟨⟨CFD,⟨CPA,CFE⟩⟩,⟨CPB,⟨CFF,CPC⟩⟩⟩⟩,⟨⟨⟨CPD,⟨CFG,CPE⟩⟩,⟨CPF,⟨CFH,CFI⟩⟩⟩,⟨⟨CPG,⟨CPH,CPI⟩⟩,⟨⟨CPJ,CPK⟩,⟨CZ1,CZ2⟩⟩⟩⟩⟩,⟨⟨⟨⟨CZ3,⟨CZ4,CZ5⟩⟩,⟨CZ6,⟨CZ7,CZ8⟩⟩⟩,⟨⟨CZ9,⟨CaA,C2a⟩⟩,⟨⟨C2b,DJp⟩,⟨DJq,DJr⟩⟩⟩⟩,⟨⟨⟨DJs,⟨DJt,DJu⟩⟩,⟨DJv,⟨DJw,DJx⟩⟩⟩,⟨⟨DJy,⟨DJz,DJ0⟩⟩,⟨⟨DJ1,DJ2⟩,⟨DJ3,DJ4⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 101 (bk 22 (bk 83 PL PR) (bk 16 Pe Pn)) Po) (load r)
private def bKF:=XO d (fun i=>[JAi,JAj,JAk,JAl,JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv,JAw,JAx,JAy,JAz,JA0,JA1,JA2,JA3,JA4,JA5,JA6,JA7,JA8].getD i JAi) (fun i=>[(uEB),(uU),(uA0),(uAu),(uPr),(uSa),(uDq),(uOB),(uB),(uOC),((fun t=>jU (t%268435456) (t>>>28))),(uJp),(uMR),(uWo),(uai),(uN6),(uIb),(uY6),(uEv),(uHj),(uKx),(uMT),(uBr),(uD1),(uK1),(uAv),(uKe),(uIr),(uAf),(uBo),(uJk),(s 4 10 23),(uVA),(uIo),(uS2),(uVK),(uOb),(uP8),(uJX),(uKn),(uDv),(uCk),(uU8),(uI6),(uIk),(uBj),(uZ6),(uDp),(uAn),(uGl),(uHq),(uCr),(uBS),(uEk),(s 4 10 21),(uC5),(uDt),(uOv),(uG4),(uHe),(uWE),(uMH),(uOa),(uC6),(uD7),(uRU),(uNu),(uJY),(uJj),(uFw),(uDi),(uC7),(uFg),(uB2),(uF9),(uA8),(uB3),(uQy),(uU4),(uFL),(uS6),(uGc),(uRS),(uE2),(uN5),(uNX),(uRl),(uJL),(uJd),(uZ5),(uRM),(uHr),(uKl),(uTW),(uA2),(uaS),(uHO),(uJv),(uNt),(uC0),(uDY),(uDo),(uLJ),(uCy),(uJH),(uFA),(uEO),(uBi),(uAX),(uAC),(uUl),(uCS),(uCE),(uCl),(uHk),(uFJ),(uDs),(ua0),(uE9),(uVR),(uBX),(uQl),(uBW),(uFC),(uBz),(uLf),(uEK),(uFX),(uME),(uAZ),(uIa),(uDC),(uKh),(uNx),(uJF),(uTa),(uEi),(uZm),(uDd),(s 4 8 24),(uOo),(uGO),(uLL),(uAt),(uJT),(uS1),(uUK),(uSS),(uAV),(uA5),(uKI),(uLP),(uIi),(uDw),(uDP)].getD i (uEB)) (uEB) 7 5 8
theorem SZR {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa:ℤ}
 (r0:AC6 NP x9)
 (r1:sX NP x9)
 (r2:0<=OV)
 (r3:Avo OV NP TG)
 (r4:Af3 OV NP TG)
 (r5:BT8 PK NP)
 (r6:A9P PK NP x7 NJ)
 (r7:BMc PK NP x7 NJ)
 (r8:iX O9 x7)
 (r9:iX O9 PK)
 (NG:Azl O9 x7 PK)
 (NZ:AyO MD Nb)
 (OI:AxD Mq Nk)
 (OZ:ABR x7 KW)
 (Pc:BC2 x1 x2 LS)
 (Nu:Cz7 x1 x2 LS)
 (Qg:Aa5 x4 LU)
 (OP:BnL x4 LU)
 (LQ:Aa5 x5 Kp)
 (Oc:BnL x5 Kp)
 (Ot:Aa5 x3 KN)
 (O6:BnL x3 KN)
 (PM:Aa5 x6 La)
 (Oo:BnL x6 La)
 (Pr:0<=LU+KN+(-2)*Ku)
 (PN:BB8 LU KN Ku)
 (VR:AGY LS KV)
 (UW:ABR LS KV)
 (Qo:AGY LU KL)
 (PT:ABR LU KL)
 (My:AGY LH MI)
 (TS:ABR LH MI)
 (NA:0<=LU+KN+LS+(-2)*MU)
 (Vo:Ecy LU KN LS MU)
 (Vg:0<=x7)
 (WK:0<=NJ)
 (yk:Ar3 x7 NJ RG VE)
 (VH:AUk x7 NJ RG VE)
 (Sj:AFD TG RG MD)
 (XZ:ABe TG RG MD)
 (Tw:0<=NP)
 (Rk:sX NP TG)
 (RC:AN7 x9 Ms)
 (Sl:WB Lr OV)
 (PZ:0<=VE)
 (Oe:APf VE)
 (Rb:0<=Xa)
 (TM:ARH RG x8 x0)
 (St:AXK RG x8 x0)
 (Sx:BD7 TG NP x9 x7 x1)
 (r50:WB Ri O9)
 (r51:AV8 Ri x2)
 (ZM:0<=MD)
 (r53:iX VE Nb)
 (Yh:WB VE Nb)
 (Vh:iX x0 Nk)
 (Ux:0<=TU)
 (r57:0<=x2+Ms)
 (Zy:0<=Ri+4*x1)
 (ZF:Ap2 x4 Ms x7 x1)
 (Wi:AyP x4 Ms x7 x1)
 (r61:Ahc x5 RG MD Lr x7 x1)
 (lS:AmT x5 RG MD Lr x7 x1)
 (r63:Acp x3 RG MD x2 x7 x1)
 (r64:Af4 x3 RG MD x2 x7 x1)
 (r65:Abo x6 RG MD VX x7 x1)
 (r66:BLT x6 RG MD VX x7 x1)
 (yU:Aa4 x4 x5)
 (iW:ALU x6 x3 x5)
 (kQ:ALU x5 x3 x6)
 (oL:ATp Mq Xa)
 (r71:iX MD Mq)
 (r72:WB MD Mq)
 (r73:iX VE x0)
 (qJ:WB VE x0)
 (Zt:Bbf Lr TU RG)
 (lG:iX VX Xa)
 (r77:WB VX Xa)
 (wB:CYM Ms TU x7 x8 RG KW)
 (r79:0<=2*Ms+(-2)*TU+x8+4*KW+2*x1)
 (lF:0<=Ms+(-1)*TU+(-1)*x7+4*KW+x1)
 (r81:BT9 x1 x2 LS)
 (zO:AuK x4 LU)
 (r83:AuK x5 Kp)
 (r84:AuK x3 KN)
 (r85:AuK x6 La)
 (r86:Czw LU KL Kp MJ La LH MI)
 (r87:Fyo LU KN LS MU MJ Kp KV)
 (r88:0<=-1+(-1)*Ms+Lr+(-1)*TU+x8+2*x7+(-4)*KW+(-1)*MJ)
 (r89:vL x9)
 (r90:oW KW)
 (r91:vL LS)
 (r92:BNr NP x9)
 (r93:Ar2 x7 KW)
 (r94:vL KN)
 (r95:oW LS)
 (r96:oW KV)
 (r97:oW KL)
 (r98:Ar2 LU KL)
 (r99:vL Kp)
 (AEd:oW MU)
 (AUs:Hoy LU KN LS MU)
 (Adu:AOl KW)
 (AeV:vL MU)
 (AZq:AOl Kp)
 (Af7:(0<=8+(-1)*MD+VX+4*LH\/0<=-9+MD+(-1)*VX+(-4)*LH))
 (Ajv:vL LH)
 (AcF:oW MI)
 (AmX:vL KW)
 (Ak5:oW Lr)
 (AcP:BAI KN)
 (Am3:vL NJ)
 (AeJ:vL LU)
 (AlZ:vL KV)
 (Ar8:BiC Ku)
 (Ar9:BA7 KL)
 :False:=by
 exact Gap74.uci (jYO x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa)
  (MDW (l (q (a DJF AM2))) (l (q (a jVz jV6))) Bbo (l (q (a (a jVt A6t) ALV))) (l (o Bne (q (a (a jV1 A2Z) ARJ)))) (l (q (a ENo CtV))) (l (q (a (a (a jV3 A6t) kH) jVv))) (l (o (q (a D7y DTq)) (q (a (a (a jV5 A2Z) (v 7)) jV9)))) (l (q (a jV0 kH))) (l FT8) (l (o (q (a jV4 (v 7))) (q H0s))) JXJ (l (o BUJ FT9)) (l (q (a B63 ANQ))) (l (q (a H0t CT3))) (l (q (a (a (a (k 3) jVe) (v 2)) B26))) (l (q (a (v 4) Bd4))) (l (q (a E0b Bsz))) GuX (l (q (a (a (k 3) Zx) CAy))) (l (q (a (v 3) BzW))) (l (q (a (a (k 3) jVP) BwF))) E0c (l (q (a (a (k 3) jVQ) BRI))) (l (q (a H0u AY7))) (l (q (a H0v AeG))) (l (q (a tG Aah))) (l (q (a DAG Ae8))) H0V GuY (l (q (a rI Aid))) (l (q (a DTn AvN))) (l (q (a (a H0u tG) Ahn))) (l (q (a (a H0v jVN) A0Z))) Eeu BAS (l (q (a (a (a (v 7) jVv) Bs3) AUz))) (l (q (a (a (a kH jV9) Bs4) AOu))) (l (q (a (a ALV ARI) Af6))) (l (q (a F5Z Am0))) Bkt (l (q (a jVz BXs))) (l (q (a AM2 jVV))) (l (q H0G)) C13 (l (q H0H)) Dsv (l (q (a (a AL2 AOQ) jVj))) (l (q (a (a ARI AMU) (v 0)))) (l (o (q (a (a ALV jVz) Yc)) (q (a (a (a ALV jVz) kH) A9S)))) (l (q (a ASO jV0))) (l (q (a Ds3 Ak4))) BCG (l JXK) (l JXL) H0I CZe (l (q (a (v 2) jVV))) (l (q (a AO1 A1D))) (l (q (a (a (a Acu jVs) AYL) A1D))) (l (q (a (a (a AYM jVV) AV9) BRK))) (l (q (a (a (a (a (a Aie ARI) Af6) jVX) AYL) A1D))) (l (q (a (a (a (a (a AdO AL2) Am0) jVm) AV9) BRK))) (l (q (a (a (a (a (a (v 3) ARI) Af6) sC) (v 7)) Avt))) (l (q (a (a (a (a (a jVP AL2) Am0) (v 2)) kH) A9S))) (l (q (a (a (a (a (a (v 6) ARI) jVR) AYV) (v 7)) (v 1)))) (l (q (a (a (a (a (a jVQ AL2) jVU) APW) kH) jVe))) Ds4 JXM (l F5a) (l (o BUJ D79)) Eev FUB (l (q (a AOu jVj))) (l (q (a AUz (v 0)))) (l (q (a (a jVm B28) ARI))) (l JXN) (l JXO) (l (q (a (a (a (a (a FUC H0J) AYL) (m 6 (v 8))) Bs4) ANQ))) (l (q (a (a (a (a A6r CtX) (v 8)) Bzb) Avt))) (l (q (a (a (a (a jVV ASD) kH) Bzb) (v 1)))) (l (q (a (a jVe (v 2)) B26))) (l (q (a jVY Bsz))) H0Z (l (q (a jVP BwF))) Eew (l (o (q (a (a (a jVL Ab6) vW) jVO)) (q (a (a (a F5b rI) Aid) jVO)))) (l (o (q (a (a (a H0u tG) Ahn) jVO)) (q (a (a (a H0K tG) Aah) jVO)))) (l (q (a (a (a (a (a H0L ASD) (v 8)) AYL) B64) jVb))) C11 CfW BXt (l (o (q (a DJA jV6)) (q H0M))) (l (o (q (a kH ANQ)) (q (a CZf ALP)))) COu BqF DTk Dfn JXP COw ENj (l (o (q (a (a (a jVk jVo) jVN) A0Z)) (q (a (a (a CT6 jVM) tG) Ahn)))) Eez Dfr C15 (l (o (q (a (a (a (k 8) jVR) APW) Bsy)) (q (a (a (a BSn jVU) AYV) BzZ)))) CJP DTm CZa FUD (l Gub) FUE Bbq Dsx (l JXQ) (l (o (q H0m) (q Dfs))))
  (d 86 (d 67 (d 87 (d 11 (bKF 0x1114316c3e2e657101387c2a27060f4c880c034b878320a2152816057b2b8babcbe17cbebcf27b68cf50e4526a4ca8b20449e9f4e2a909cf90a54cfcecbd8ae69f949d10c27e0200c44d00e11f0a3221fc6fcf1e5f5095a28f1224478112727fc7b8f1ee14a9f7664d472459b75e43d07f0d219188241211cc960900f1abdfe18e72e08298c390ee864066022abf5c43cec12215837bebe61aaa89d04113a59a68049991432010f029a5a7f319b0890cc17dd9c3c3f4e09149c8d1f9c4a0b708c5f4f03e91c85009ce8e1e1fa7048a4e468fce2505b8462f9fb881f502804e771c7af362d19b24a7e3b0604621d146af572cdf1d24c3b21801f03103165696c463042486462010082423992c1502e34485036431696c463212432310482423992c1201e344810a30240a0429144dc56838ec07749fd4422151a2849c03869be8180070233) (bKF 0x30870ae8503822cb2328be5fc7f1f9f56e1cf9fb225ce1fc4eac2871ea4c17f764cf9b07e79c46ef054e4411bec59843b371d7c4fc3e13510e6cafb1153a0612526128573a25ea44bc0c6240173746420b0d71fe9f7d8e79eb9761abe0107c7d363d0c0201964fd33f9c9287e34a10e067df3fae1795f53c562d85044c417c40ac896420650ea2a4e404052320ac87431d1f1cdc9bdf42b1adca616267e65a521266262ece9ec3045e8c8cb40cc3917f656c5f5dff27d4faf32148b0b693e749123383a2dc5b7408529cdf5cc94fc3ac27a7472fa2230b7088abcc0fc9fbc3b3361418f266c189307e0983162d1fb1fad5870e2082b10d457e263192783e1fa3e1993c5c20a1765d02ae25e205d009802c8b3a1f21e760910e4538fa7be5fa7bc17079cb3cb307e11e312c9f14be8f8c428143c86427d88abfdbf6fabe7cfced6c4ee1e1e2770fb9d8791930f985cbc5ca4ed5c952ce4e9fe3260289bc83949500a215ef1fa783f6858c72d930fc2cb1d1cfcfb1e31085c42712ec454fcfcfab87a7bac5f195e02107c05bac40da534a9f8429642f11ef9fc1e9e5f132cce268da41f16b0852a6951e6442c21e168871f9f2e1f4f972e4cd9cb2724903e1754913296cb5c3212044f90cc3fbefe339f4e7d72674051959da5cd39c97d2d47da976ab836684d0da1fcee67ed1358e65a9585a090b0a215cf3e4c7d87583a9c4c5110a7d7550307f5453a3aec0e05d6ee110a1c370ef75696df58fc5a29f94fd8662922e0c333a7a640891f3cc345ce1044557ebce64789144ece2186f8a0837c7c731b4b84142e4a92e815712f102e804c01645d7f5c41e760910dc3388f8e62670be02029e2427d0d547d043c855c5d53eb8238ab0a06617c6fb7d316780bd2050d92acd822489315f0a7d1aafeb84e2d7c3203e2451ee7b8a3951d8a2d24b1837f1135a0d339ed0df451ee8f568f571465c24a6a4c410ae37)) (bKF 0x2cad18ae838531a5fae4f827d26a097616b6e698262d8cac2054569502aa0824fbf27e397f13b55112a5f35444a33e118571885e3fa3e795b0cbc1668fd04b4c20c3c217864f43f542ed093219197cc624de8f83cbee8b197c3be500198008875228e1221398f1fe799f93fb68563cbe6262a3f5011f2c050f33021b43b8b927a528120540f0c3adc2faf9f8c3d3e47f1998033d6090d85b53e8cb04809cbfa90823ce1baa619be5b0e1c9f2118cc5328764dd5127c52748f250e8e0d4bbb1de1faae39a7ebd3c383e0d0dc570acfa9faa649f948d03c05676306e5dc230b006078bf36a1bc5f1cd8797934f14aec31045e9597d26e3e03242a550f489b0fe159f84641c84a744c0ae7e7e7c1f4cfa171c591d814e3fa3cb0136212ecd81f0d0001281996f1fbe7c3f34c7265cead829da27a808e4d277f1b267d74112b90c873ad181f1e3caa3ae812879f8f05945cf8a4becfc0540989fe16f8f5c7837266de470af21662416469ead7051b0b27fa3d0b13fac0c28c3187a59d488758fe12f07b8d8f8da24242416aafe092792e85aa224fd2a355d89ee8e25cb88057ee822d8fb10f19f5cd709cf43c5c8c7113ea8f8dc6170c272af803e4cf570f0f923c656804d1fceb102e14d137d1c92151370e143f6d587c3f34cbf1d5b04782ec814f58507d3049f7f1b26fe082ab90dca79fe660f83e9935e1d5d8130ac4051e58281f8041fbf8ed1fa0b4a886c51df6cb0f0faa24c907ae09ea478520b4c9df8e4d75c068741424864350ae303a3c795475d0250f2c0f1e0b28b9f1497d9f0e01393fb61f6163c67d733534174f173264faa3e371c90510a130ac2be01f267ae8787c91e32b40268f87588170a689be8e0f00564ddfc783c1e92414246d9a2027e5cc90c34453f7e3a8bc7d02e25e9c8f3289f13f4c5c49161855cc244e62654626189eb918a0a07d3e8e68e601e92713682c308702e8212db3f1a3e3eaee0edeaa0e4e968e481aa424beae66e0c63ea0310d0a86a15f09f17cbd4e17079150a158f04f3ec525044fe189a14274d26c3924351a3a703c23f14fe3a7260c80f0083a08141d23e474826b4486101d4578f53fae138d6281d1173f8e90e983203c07e90283a47d8fa6b44fe132bc7a9fd709c6b140d487bfab1522be0fc78ba892b83bc66e06225e8e8768b730b2fabd9bbb86c17e2820fd78c32080ce04148e1015c5166211f9631cfcf8e32c592c2e43320f7840b0040c91840c820810b821192073a88800423020a5094f04108e42081d0ff23c9fd60c84508cc040a61e3844535a26308622bc79fa7c709c6b140dc7b8befcf83e9950a8547426599b104974473916a34fe7c7689f78643bc20f99ce3a29d9b2e7930544746cb26533273cff4649f33db33334331cfc300811210086c190540c224a082125389de1044c8f1a48178071255)) (d 97 (uBS 0x8384e1951d) (d 10 (bKF 0x62bba08e801d0074047439004062cb009f6660c7401d050612c094330740cd278a49f127ddd083a04742ae8143133685b39f8c103fae3c0fda6cf9c38691699e83fb8f83c63806063862161c7b2a3696c3f01cc25f0fc3ea0e12189f4b8f100d480c1352414057ba888cced0d2dadedce09b15b0f648de0cc7df03cc2a5e95bd360db262242686f99cd9f849ab8304d4a06c15ff1d1ff39fa60cb97068c02bf0e70824229e0dbb8fd0315c2f37f160ea6d6e6f45627c3fc1cc25f1de32248627d0e1d403520304d4904e15f826ec3d923e19fe05f051acf5c18e3cefe9940a2451a118578a7c323fa027c12e2d1fc18e3cff8f7940c2451c1305783adb0f707003030f60186589615d1612804028c11090c73358e310a03303436ffac1fff8e6eaa713a48608f049299329b7e4fe6c9b0c956178e7723f3d7a7e3e7964862aa713a68a2a60124a64ca6dcff7c9b0c9561a14f6b18377797df375b93d09ed2a49e9d10356862e64a8d1395ae7a5978d32560c42534200576a5cd1b9e31fde5265c3434cd93f69d89d6808035221485740681468229d0c438029d46a9a9c014ea4088d78e779e8dceb9cb91d1a73921b50dcca91949a922d3c8c92f8a6e195515841494a08215ce7e8dcfae7cba6740a6561db798990f26e4fd3a87f523b717136d0b443e679a4d6733a8ac28e4a58500ae3d) (bKF 0xc57600d7e4cfbee1e1d786bef51e456934c5a7957d4702d510fa61709267ff3f93e5188fbe386eb22664cf86179859c90c8ba15c590872efbebbc5df5d57451225291221bb63ee85c56960894a6c11b34f093887a9fbbf1dd2720c2525d0c1302f848aea5d2fdfa5f097d4b2961ac4292130f1879cb04a21d361f9539851e08b3f97f1e5a3031b0259b006098445151e1d10107f467e9f97b132b0cbcc994568ca2f0f51e1ea0cda1b9749e5944e482af21e287ba8cced0deb2a24ac9c4090042a0207a7f4dbb4371565a564e43c66301dcc40fccf5929b3ef103fd40bd3bb917ebdfe35fabf4b458fd2bd4fa2a57aaf330af8b2f87c84b52612bc7de6c557bb5c96bf1a9090a421793151378df476f2df7e8ae4c0ee5dd21c30dc6c48b2c5b321d88c0f43b45a4be114d8ac5b0b188a99c5d8bc2f470484feb21424c1d888ebc1590afa73a5122c544304bf147e8e7c9fb4c81505283222c209140c6a22e04da11a8762c938a289883621da57fe8e7e4feda15834b5b0913140b1b23142f43431b43b8b9278b1427123310f127e40b21087f8dfcf8f97d935b16bc64640a64c0be3da3e3da16567eece4ea3c989802026af910923e22f8bf473b077bd0b419bd444a904b8d81d0c4c4ee1ec8dc50890931388728feca8c6c2b8822008a8081e8de73f5dfa3bbe2ef8ce62fd84e64089346092b57a73980762301ffc6892a0e0011088a29289b629cff71dd3ad512404941c04354686c6a0ae1db5659caffd93f49fbe1511730935efd724cab354fd55851114c974c3ba57f13f8eb94e6b9ae13986bdaa89eb2079922c22f08b8c4bc7f47cf2b619782cc176626904187a008bc327a1fa215684990cd13e63170fe1f3f43ebe5d726d9cb272419f54a1324a1b252e3330b90fff9e67e4feda158f2f9898a298a179582879a818da1dc5c93d2138902a07461fe7e30f4f578c9e9c2147d5a2c81b49474a9f0f54a2c9202e42e39f9f6ae39f5cf974ce814cac3b6f31321e4dc9fa750fea476e2e26da127f0f99e69359ccea5a85cd5a29a0f897dff473fc9ff7b42ec7e2fa16878aa2b0fd62fcb81b5061750ef8be48787c562596d111d0384626757600bedcfbede279e4c7f93470ddf4661892279cde3730109050d97deaf4a9f13e79fc44288c7fdfdb7fbe7f0ff1d1c6c996cfab3839191179912fa9848f8f48595af937fc6f2748f848492be44b3eeff6f8fb65a6a87cf1e3f267c584888429327e71f313c64c8a189ef3fd34f95f8f9e43f07d761ab0f80a3e3f4d9650802039e4ffd93507e34a10f0f3bd3de5f7458cbe1df2800cc012ea3e80085884877cbf46beaf9737269617a6e4cc4d4b961f645f17862d3a9d9b49e1bac995873643f3ae43)))) (d 100 (bKF 0xb43046fdfcf040da360da6430cd93a48d80a2ec9da6c14840101cf2def66498facda50838c91009015c5039bfdfe7c181bd1bc1bd330e1cd94e991bc13a4078529be82706940930e50ed6fdf6664c3f4290102542424848885a0ae39fdff3f07039d1ce0e74ce1e1e6caba7239c19d900f0ae9cf409e0e96064c3ba1dd73efd99c987f42b80404b4321452444318573ffbfcf8301fd0fe07f4cc387362fd321fc13e40783147fa09c1a52e1050829ff7d999307e83100ba930a2121f1682b846112bf6afc75cd7054095c257012543f0c519522560a27cba925169b10550c06478c16cdb295ed74d5f3952fd0adaa4d8c464859c9108d415d896f151fc751e5478a2c3c688249069f0b1a24884295107a62d0d38a2251f2f15e6a3e28f3fa274427fb78a0d1f5ad2c8610db0f570f4f1468c6536a09a7f384e205c1f3f347a1f13f2485ccfe28bf1f1c02174b84142a4992e815712f102e804c01645bc57d71079d82443a58f7ed758e010b056008285493209500ab8ad880402600b22de2beb883cec1220c2344022057f63f8c38f1f0321530707621933e0f519983c703216c30821921bf17573619e3091986191219b89b8bab41843656c3d5c3d3c51a31949a52624f96e138c1327cfcd1e87c4fe921832f8abf1f1c02174b84142a4b92f25c4ba4502e90105916f15f5c41e764910611a1c0fc2b97ed758e010b056008285497209552e2b5228048082c8b78afae20f3b2488308d0f88615d28957cfacd357d57cad2a3c535849c34db54d68a4fb9334cac906200ab732809cce3d5f4afaeb6e822ad14593fd37679f4f8d12ec71cd92d04ed3778668c0f9e012479f7ab64dfc6e557076c7e29fdfc70031c342e1050a92e4b9cb51653c40ba54791e4f9d9c41e45e501846870400af643ebac5d5c80401381616dc6220f9299647058aa694e57ce277c65a61bb17b4b618438421f7bd7438d373705103e50b0b4653002265026434d60a42105d25250edd3de7296a28c682625b0f14e2b3cdb5885fe197e6e1f3924fa4f8991a6271391a68925a21d3ce13310745c4220793ecd32b921c4151ba2627307e40e61ffa4f24fae61c780fe0c8c0160b8004048814c20a00186781b308018889b79319b30e7861403c30a20579787a8af90a292231982b92ffdde77d74b85f1fe59b04a8b9050a4899152025bc5b3504540aefb36973c4a90f12a47cf8f42b8fe8a6bfeaf0e786ff1dc5c0403941bc103032388872005880a8473860244bc3c6e4ab837c9cf8474bc698902486a80560ae338f7c165f2f8c8f89faf39a617583eef878c49d0c6fb3e7872de1aaf7ab89c567987fe19fe6e1f3e5e5e064630707231a09791c0411c0c98145c0401ef3319f921c7a80b944c495df5789f6e8e38047010523060534910046043d31f86035bc2a5cfc9bcef3d9cfc3fc762c01701d8008141d23e408ea6b44f6100457ab3778e138d6281fadf187a7b3a4f127e9870f1188c0058500040222060412000c29e03670800621167a0d8c3b0c24061848817f1415d6b8fc77e3b160018b01d8008141522e408ea6b44f61004578f366ee47f04e358a07eb3c7f1ebac70031c0ec01050a92e413ab5165ec40254791e4f9d9c41e45e503b58e246218503a8fef9f33e09c519a31468149388b0c26fec939a30264ac861f0c4c209c0421926d45dca8fb3ecc9c9939a51e0620c2e3246257e35fef9f33e09c6b9d71ae8149388b0c26c97d273ae04c95b36104e0890c93842ee5afd9f664e4c9cd35f3c3006131922fab742fef9f33e09c085d10b82178149388b0c26c65e93910b826514861f0c4c209c1e1f9e33c50becfb32726273485e062b1815784597eb362f5794124127417323a48480f87cb9511189e44c704395f9d277c815b64646886a9cfaf9a0100b73e8c0e41026c28190affbd7abca092093a48b78da49562f3d788f972ab6b91489072bf3a4ef886b6eda620a9f025f) (d 90 JAk (d 87 (d 12 (bKF 0x29b01c1165945c7f7e35e84e7f1e98fc950423d2017de3f381e66435c292183a7cc408c808b40558442204083402135e84281089cfb11d307afac3c3d7e33ad96e89307ca16e33130831309cbffea98f1ed2d26b4d1c3d2715001e10d751d0d3460d0b1828850c06815dfdf1605ed04884bbfcd14fd288480d24c9dfcf1c302e524a04c3372e11656cff3e6dfc708fc9af836f863f98f366738f08e7860fa59fb78f0db2c726d4708108460f98f260fa3298f93f33e63fd6db38f2db24ff9277859fb085082e329a1a924444285716dec633154ae7c4f4fa1c3993c8c30688da30458810646882608de4a87264481f240105622038f295cf89e7fbcd0e1cc992f5834374b822148af8cc8632150e4c91f2589310f1c3b15e603e4fb86ca408a3f50e92002626c7d550c11f84884edfe222b2b18c970fc6faf8666f1f08287d9f1882ae23e207d009802c8bef9e380f3b0488308d0f08415dd9dc3e9c1452721de110d0bf7a02441e6eebf6fff8bf02fee60fa7e17a7eb983e228a0e815e538f2048a62388e37a9ffc599643fd20482f22146033a2a8573f7e7c9f0cd8742e3ab46053d911e5008744a7d9f8ed0fd40849710d8a3be9fd968fc8e0e493d119e18030288d4684215d554259109108de108098146de07f7cfebb738ebd869d8f251f49a618a3d97ebd8f658f1578159a674366cffde6c36df2654c79f63c907c2cb041a72bd8f6582e721049321935f33dfefef8bc77c9c124d7b432488944bd3bdb2476442eb34bc249e6dba5d1f3abec927b3d871c3bf314593840fef9b06f1786464f664fcbcc400213150afb362c1970e54081324506ed5c47ef318636f2408be6c91df88f4131f32dad80abaaf88f89882e8474c5c24c3e69e2f) (bKF 0x31b3a2a18230e84459510ebab67e1c24c09dc3b31170c3c1c49397f01f08784061a2900b02bc66f6d700fdf960bd9624cc71d10521fc713cb87cb087f204f0bf60528f2de44bc3e7373413a0789e9f03544742184ef64c18a2847e1ffba8e462336d9f33d33d73cc647341fc224e848a88fc4054daf3c91e9e4f07844d0a82e51a27c1f78fbb3c3cd964cd8b4b9490a5589ab6b4a528c652b0aa0bc220259993919020a32a13912083503d71717d36854488e2902a43f5848f1de7f092091642980e3feecc33c5e251a1705e0f02ca45c915a1962e3893cf9e3837045f881c3ff1fc3ff733066fcbd0a41b5939384a41fe1e298992afb9b8b813883fc40e5db8a04613fdd309ea9c0b522481a22290e2912259c99121c11fc40b5fb9f1f3f1f4bc3d5dc1c149dcecdc0c9cbcc9049c91c5d19495d8ccc8c8c4004c9588291e064a9049908d01a254e05109244c4444c8c462ac108444220a01b0367df803edf4fbfc3245657d0481453f521997c7bfd0f0abc215be786140e6fdefeb91c11d6c761b538916e7b0d90424330b248a284ba4068c9fb9be23c5864525259121efa7b9f5c9826a0c080921fa381080114110944e8eefb9386c412457886e51f79fbeb361bb1c30229e3e84fc3187922627d66f4fb3699331eac347ae281cbf73f5f0c85c8b817a82c3ec5c2288a4e42462502485967ee4f03d042a20e234362105737eebf5f8721b91b81bd60d88ec6e18b10a5f2098f268172172efee5781f4082b1109e7cfcf7fd78d09d138275d09b1b9e271390b91d1241af84508aa7ec7e983e15840890c08815eea18205362eb3efef5e1f07893367a12ce8c85265df2e23381e7e338f1f5e539c2b0bbfa1e87eefdf83eb2e173d43d3275e809316f8b53047c127afc7e703c16a1499243774e3f8ff5998667faf2652fda74e249e1fc2670b9934abdc7b9704e61fc261d3c70814d8bacfbfbd787c1e24cd9e84a68d190a4c7be5c56079f8ce3c7d794e70ac1efe87a1fbbf7e0facb85cf50f4c98a7d01279f167c11f049ebf1f9c0f328526490d9d39fc7ab99833665e8520dac9c9c2520ff0f14c4c957dcdc5c09c41fe2070edd5f15f5eab4d5f0af0af2a6a4d26a1753a8ea2a94143c20af7ceb2a3dc5cba7a3cafaea3ea6a4afadc45275e45)) (bKF 0x302e83a1852c82188634dc651f63a1c1e0f53a120757809f000223a1440b81a1e705d08540509a9b0e02bff9583e0fa647e1d89b0220b8ff8f2e14311328766c1fd2242a06735cff3b07c1f4c8fc3b13604411c812e5c281d44ca1d9b07e8912e04c3699fcfdf3fe6670e7e1cfd1ccd1fc814995c785b2e6730398c144b0c730661784a84c9e1b5973dbdce2731ad82b9a6613317322169343a350571cfcfe7f7dcfc73f8e63d1fd02a6573c26f2e3ce60e660a4b06ce6198bc2a846d3c53cb9eddce4e66b615ce662b0b4921a1882b8a045c59310c69caf1f7db7e2f17c68ec5ab3044159f936ac40a403cd3b75225c5f5cc988261dcc74fcf6faee8db9b8dcdda4f00da7148c491e18f4583019368ef0d98927ef149a53308110c86579bc36d14a5f97e7ef9e6e7b78df08f2b4d3437ac43153f218323789c906e7c872472fefa6c9990f3292424989837d27cf83efa0f107b64bd333e1076c95c1d291bc80368021441eba308f425298e927de1cc13249170dfc8521441c423c5e96e103be7d7df578af6cfe9a5c2bb714721372036a0b457b6124d21e4a9df79cd4f499c2fd5094929262730f13fb7fdf9fe0ffc53c34c7ed790e438562031e0817e5503aaa0a849fdf1c5f19c48f057a415d413657c50c1f9efef9f87f18fd1f20b452723e498822bcc9ff128d4aaf6ee4cd84725987929c518be7e783d4c7702c0e6538c2839fc47111644979c0f140182e93e7f3efdf5f17e31e5e7d8470bd27ac7d93164d13ae000392f2c93a6e4c99fef65c938be13a090193320e424442c057fcf3eff1cdd278334f920920d80534d79fbc9259a18a4ab0bc73db0c0efa37cf96529ff53fe4fcd8a4cfc211c5c133b8f9f91d86d90ea26ba4897cbf64fd1ae0ae13bc27feb1d99f91d922f924509139862490e8de15c50f7f8fc7f41fd83f841f4c4be9f920f8e6f137eadfdb20f9ee441ebda2d3ae780f126fc20fa9bfbcc8f3db3df907fafdc907df7297f377e2dfd3c4787c7992eff1ef8468fa3e346c71cb42e7b2c72d0baf865c33d79f83f5f2cf28e168ce561fc8f1f2e8e0e850a1450b013e920d09721e809108e43f7e7b97e80ac22b517e1cbcc70622a4b9493107a70ab71989a91164750e5d36d2655b0c490e5b90320bbc63b3117a764487d8c8abf62ea18503a2acb3022977edb07c3f34cbf1d5b04782e7d0ba6283e7d0cc3efe364dcc10551b43a63ffb6dc3e1f9a65f8ead823c17642eb0a0fa6093efe364dfc1055121ac7f2afc707074204c051418404f24021a047ef8e44ef0409a190c02bc1bff1e7f6e8e7c7d0d0c9dc3c3c9dc9ddb91879f928be519e2e526ca4bb3c99fe3391af228c515d468a51dc7ce7f7fb0d908847a706a08344713108b0567f161349039420c49e8bbc7308c86f4c262e444a8df147bf383a1026028a0c202792010d09ef8e43d012208134321785715f7eff0c82d50525c13171092074043f4f1c41a821710b5ffa3efa7e7cfefa7e27f1344d0548b984df71e4c13314d43f5161548d8e2394f273fc69c934f1d51589f19ef02052cb30391e16022d012c4c55044908c0c20cc0449e2093884848ca04308be72efdf3e1f9a65f8ead823c173e85d3141f3e8659f7f1b26de082a8fa1c94f278440808644604b1e4230104310111788249812210aa2be7febe97c787b6a703b09088089fa38e8f60e2e4e9ec2262222028f6360bc87b13d5bfaf0ecd2836ea819fbf1881890227f47290a04283102d7ee2d82c020c846021a0a6043b11043052944af08223e14816c472bf3e47d4575e789eb92ca8128a182be40492a86131a34d81147dd976857d352f8c995684e770b3921814c2befdab9373c73ee51a0d23a65445d5f21c13ac4f91345e32dd4eaa5328fc7e8f943d48890fc8dbe9fcf9fefa7f13fc9d27063d02917852eb4e13926cca5db8c5315362d913f4e7fc73ca749a6f8a45286e51)))))
  ⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨NG,NZ⟩,⟨OI,OZ⟩⟩⟩⟩,⟨⟨⟨Pc,⟨Nu,Qg⟩⟩,⟨⟨OP,LQ⟩,⟨Oc,Ot⟩⟩⟩,⟨⟨⟨O6,PM⟩,⟨Oo,Pr⟩⟩,⟨⟨PN,VR⟩,⟨UW,Qo⟩⟩⟩⟩⟩,⟨⟨⟨⟨PT,⟨My,TS⟩⟩,⟨⟨NA,Vo⟩,⟨Vg,WK⟩⟩⟩,⟨⟨yk,⟨VH,Sj⟩⟩,⟨⟨XZ,Tw⟩,⟨Rk,RC⟩⟩⟩⟩,⟨⟨⟨Sl,⟨PZ,Oe⟩⟩,⟨⟨Rb,TM⟩,⟨St,Sx⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨ZM,r53⟩⟩,⟨⟨Yh,Vh⟩,⟨Ux,r57⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Zy,⟨ZF,Wi⟩⟩,⟨⟨r61,lS⟩,⟨r63,r64⟩⟩⟩,⟨⟨r65,⟨r66,yU⟩⟩,⟨⟨iW,kQ⟩,⟨oL,r71⟩⟩⟩⟩,⟨⟨⟨r72,⟨r73,qJ⟩⟩,⟨⟨Zt,lG⟩,⟨r77,wB⟩⟩⟩,⟨⟨⟨r79,lF⟩,⟨r81,zO⟩⟩,⟨⟨r83,r84⟩,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨r94,⟨r95,r96⟩⟩,⟨⟨r97,r98⟩,⟨r99,AEd⟩⟩⟩⟩,⟨⟨⟨AUs,⟨Adu,AeV⟩⟩,⟨⟨AZq,Af7⟩,⟨Ajv,AcF⟩⟩⟩,⟨⟨⟨AmX,Ak5⟩,⟨AcP,Am3⟩⟩,⟨⟨AeJ,AlZ⟩,⟨Ar8,Ar9⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def K6:RArray Lh:=(PjY (l (q (a ENo ALP))) (l (q H0N)) CZe (l (o DTs (q (a (a ASD BwG) Asz)))) (l (o CfZ (q Meg))) (l (q (a Ds5 BI8))) (l (q (a FUF DTt))) (l (q (a (a (a AOu CZg) WI) jVd))) (l (o (q (a (a jV2 AUz) Ee0)) (q (a (a (a AUz BwG) (v 8)) jVw)))) (l (q (a APW WI))) (l (q (a APW AUz))) (l Me3) (l (q (a (a ATs AdQ) (v 2)))) (l (q (a (a ATs jVu) (v 3)))) (l (o (q (a (a Ae9 As0) sC)) (q (a (a Ae9 jVz) jVP)))) (l (q (a (a AT8 Avs) (m 4 AdQ)))) (l Me4) (l (o (q (a (a ArT Agg) Ee1)) Me5)) (l JXR) (l (o Ee3 BwD)) (l H0P) B65 (l (q (a (a (a Ds3 Asz) YL) (v 8)))) (l (o CZh (q (a (a (a ENs Agi) ZA) WI)))) (l JXS) (l (q H06)) Ee4 ENt (l (q (a (a jVX A5H) Bd4))) (l (q (a CJN CmR))) FUG E0c (l (q (a (v 4) BXq))) (l (q (a (v 7) CT8))) (l (q (a F5d Ab6))) (l (q (a (a CA2 jVg) Ab8))) (l (q H0W)) H0X (l (q (a jVM Ahn))) (l (q (a CA2 A0Z))) (l (q (a jVL Agh))) (l (q (a BzX Asx))) (l (q (a (a F5d vW) Af6))) (l (q (a (a (a CA2 jVg) jVq) Am0))) (l (q Me6)) (l (q (a (a (a CA2 jVr) jVk) Avu))) Asy Bij (l (q (a (a (a (v 8) jVd) D70) A5u))) (l (q (a (a (a WI jVw) BwH) AwZ))) (l (q (a (a Agi AZ4) BFI))) (l (q (a (a Asz AS9) A9T))) BqH (l (q (a jV5 CtZ))) (l (q (a ALP jVa))) (l (q (a jV1 AOm))) FUH (l (q (a (k 1) A5u))) H07 (l Me7) (l (q (a (a AZ4 jV6) (v 0)))) (l JXT) (l (o (q (a (a Agi jV5) ZA)) (q (a (a (a Agi jV5) WI) jV8)))) (l (q (a (a Me8 jVv) (v 1)))) (l (q (a Agg AYV))) (l (q (a Avs APW))) (l (q (a F5e AkV))) (l Me9) (l MfA) BSm (l (q (a AwZ jV4))) (l (q (a A5u jV0))) (l (q (a (v 0) ARI))) C96 (l (q (a (v 3) jVa))) (l (q (a Agg Ak4))) (l (q (a (a Me8 rI) (v 1)))) H08 (l (o BqG (q A5H))) (l (q MfB)) (l (q MfC)) (l (q (a (a (a (a (a Adp AZ4) BFI) jVt) AMU) Ak4))) (l (q (a (a (a (a (a Adr AS9) A9T) jV1) AOQ) A5t))) (l (q (a (a (a (a (a (v 4) AZ4) BFI) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY AS9) A9T) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) AZ4) jVm) A5H) (v 8)) (v 2)))) (l (q (a (a (a (a (a kH AS9) jVX) A1E) WI) sC))) CT4 BqB BzY BwE (l F5V) BgR F5f Gud (l (q (a AwZ jVj))) (l (q (a A5u (v 0)))) (l (q (a (a jV1 DJG) AZ4))) (l (o Dsw (q (a (a jVt Cta) AS9)))) (l (q (a A1E As0))) (l (q (a A5H AdQ))) (l (q (a (a (a (a (a (m 15 jVa) (m (-20) AtY)) AMU) B25) BwH) AOn))) (l (q (a (a (a (a A4T Cta) (v 9)) B26) jV7))) (l (q (a (a jVm A1E) Bsz))) (l (q (a CZZ CAy))) FUI Eew (l (q (a jVY Bbp))) (l (q (a kH CA3))) (l (o (q (a (a F5d Ab6) jVV)) (q (a (a (a F5g vW) Aid) jVV)))) (l (o (q (a (a (a jVM Ahn) jVc) jVV)) (q (a (a (a F5g jVL) Agh) jVV)))) (l (o (q (a (a (a F5d vW) Af6) jVV)) (q (a (a (a Ee5 vW) Aid) jVV)))) (l (o (q (a Me6 jVV)) (q (a (a (a Ee5 jVL) Agh) jVV)))) (l (q (a (a (a (a (a (a jVy jVt) AwX) (v 9)) AMU) CT3) jVs))) Dfv FUJ (l (o (q (a (a (a Dfq AZ4) (v 9)) jVz)) (q (a (a (a jVo AS9) Yc) jVu)))) (l (o DTr BUK)) (l (o (q (a (a Bs0 ASu) jVy)) (q (a (a ZA AVF) jVa)))) (l (o (q (a (a (a CZd Bbr) C99) Avs)) (q (a (a (a (v 2) BZe) Dfw) Agg)))) (l (o (q (a (a (a CfX jVw) AS9) AwZ)) (q (a (a (a tG jVd) AZ4) A5u)))) BqF (l (o (q (a (a (a (a (a (a D7y ZA) ASO) AZ4) jVX) jVP) vW)) (q (a (a (a (a (a (a jV3 YL) AO1) AS9) jVm) (v 3)) jVq)))) (l (o (q (a (a (a (a (a API jVy) A6t) sC) jVP) vW)) (q (a (a (a (a (a (a jV2 AOn) jVa) A2Z) (v 2)) (v 3)) jVq)))) (l (o (q (a (a (a (a (a (a (a (a (a ArT Ee1) jVj) Amz) jVm) A1E) Cfa) jVO) AwZ) jVq)) (q (a (a (a (a (a (a (a (a (a H09 (m 4 AdQ)) (v 0)) AkV) jVX) A5H) CZi) jVb) A5u) vW)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a ALP ASO) WI) jVl) AS9) jVX) jVQ) jV8) AwX) A1E) jVP) jVN)) (q (a (a (a (a (a (a (a (a (a (a (a (a jV2 ANQ) AO1) (v 8)) jVS) AZ4) jVm) (v 6)) jV7) AtY) A5H) (v 3)) tG)))) (l (o (q (a (a (a jVN jVy) jVP) jVq)) (q (a (a (a CA0 jVa) (v 3)) vW)))) (l (o (q jVO) (q B29))) (l (o (q (a (a (a (a Ds6 jVc) jVO) jVp) (v 5))) (q (a (a (a (a (v 6) jVr) jVb) jVf) Zx)))) (l (o (q (a jVL jVq)) (q (a CmV vW)))) (l (o (q (a (a (a (a (a (a CA0 jVm) AR1) AVs) jVl) jVO) jVW)) (q (a (a (a (a (a (a jVN jVX) AVG) AWd) jVS) jVb) jVx)))) (l (o (q (a (a (a (a (a (a (a (a (a (a sC C99) jVQ) CZj) Asx) AZ4) (v 9)) AOQ) jV1) DJG) B26)) (q (a (a (a (a (a (a (a (a (a (a DJC Dfw) (v 6)) DJH) Agh) AS9) Yc) AMU) jVt) Cta) CT3)))) (l (o (q (a Dfq jVx)) (q (a jVo jVW)))) (l (o (q (a jVk jVn)) (q (a CT6 jVZ)))) DTm (l (o (q (a (a jV5 (v 8)) AZ4)) (q (a (a Ds7 WI) AS9)))) (l (o (q (a (a (a (a (a jVc Cta) AS9) jVt) AVG) Aah)) (q (a (a (a (a (a C16 DJG) AZ4) jV1) AR1) Ae8)))) (l (o (q (a (a (a (a (a (a (a (a (a (a F5h API) AdO) jVW) jVa) Bzc) AS9) jVt) jVP) AwX) CmR)) (q (a (a (a (a (a (a (a (a (a (a F5i AOn) Aie) jVx) jVy) Bkv) AZ4) jV1) (v 3)) AtY) CAy)))) (l (o (q (a (a (a (a FUK jVT) jVS) jVR) (v 5))) (q (a (a (a (a (v 4) jVg) jVl) jVU) Zx)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (k 1) B66) AS9) Yc) (v 5)) jV7) (v 6)) BFI) jVt) jVP) AwX)) (q (a (a (a (a (a (a (a (a (a (a AT9 COx) AZ4) (v 9)) Zx) jV8) jVQ) A9T) jV1) (v 3)) AtY)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a Ee6 jVP) jVo) AZ4) AtY) WI) jVm) jV1) (v 4)) jVg) AOn) jVU)) (q (a (a (a (a (a (a (a (a (a (a (a E0K (v 3)) jVM) AS9) AwX) (v 8)) jVX) jVt) jVY) jVT) API) jVR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a ATt COx) Adr) jVy) AS9) jVX) WI) sC) jV1) (v 4)) jVg) tG)) (q (a (a (a (a (a (a (a (a (a (a (a (k 2) B66) Adp) jVa) AZ4) jVm) (v 8)) (v 2)) jVt) jVY) jVT) jVN)))) (l (o (q (a (a (a (a (a (a A1E jVL) AZ4) (v 9)) (v 7)) Ds8) tG)) (q (a (a (a (a (a (a (a jV2 A5H) jVk) AS9) Yc) kH) DJI) jVN)))) (l (o (q (a Bs0 jVw)) (q (a ZA jVd)))) (l (o (q (a CT6 jVR)) (q (a jVk jVU)))) (l (o (q (a (a (a (a (a (a (a (a AT9 jVm) jVL) jVM) jVT) jVi) vW) jVl) jVR)) (q (a (a (a (a (a (a (a CT9 jVk) jVo) jVg) jVh) jVq) jVS) jVU)))) (l (o (q (a (a (a (a (a A1E BzW) jVW) AS9) WI) sC)) (q (a (a (a (a (a (a jV2 A5H) BwF) jVx) AZ4) (v 8)) (v 2))))) (l (o (q (a (a (a (a (a (a (a C1y A5H) jVk) jVo) jVg) jVh) jVs) jVU)) (q (a (a (a (a (a (a (a jVS A1E) jVL) jVM) jVT) jVi) jVV) jVR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a F5h jVN) A1E) jV8) vW) jVT) jVl) B66) jVW) (v 9)) Zx) jVa) (v 6)) jVt) kH) AwX) jVb)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a F5i tG) A5H) jV7) jVq) jVg) jVS) COx) jVx) Yc) (v 5)) jVy) jVQ) jV1) (v 7)) AtY) jVO)))) (l (o (q (a (a (a (a Dsz AZ4) (v 9)) Zx) (v 6))) (q (a (a (a (a FT7 AS9) Yc) (v 5)) jVQ)))) Dfo (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a Gue A5t) vW) AdO) BwF) Aid) jVO) AS9) Yc) A5H) jVa) jVQ) AwX)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a ATt AMU) Ak4) jVq) Aie) BzW) AvN) jVb) AZ4) (v 9)) A1E) jVy) (v 6)) AtY)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a ATt jV5) APW) AOu) ArT) Ee1) Ak4) AS9) AwZ) jVy) A1E) Aie) jVo) AtY) jVL)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 2) jV3) AYV) AUz) AT8) (m 4 AdQ)) A5t) AZ4) A5u) jVa) A5H) AdO) jVM) AwX) jVk)))) (l (o (q (a (a (a (a (a (a (a (a (a F5h jV8) vW) jVT) AVF) jVU) AZ4) (v 9)) Zx) jVa)) (q (a (a (a (a (a (a (a (a (a F5i jV7) jVq) jVg) ASu) jVR) AS9) Yc) (v 5)) jVy)))) (l (o (q (a (a (a (a CmW jVg) jVh) jVl) jVU)) (q (a (a (a F5d jVi) jVS) jVR)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a CZg (v 8)) AOn) BzW) jVU) Guf) YL) (v 9)) (v 5)) (v 2)) jV1) jVk) DJG)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jV2 BwG) WI) API) BwF) jVR) (m 3 AS9)) ZA) Yc) Zx) sC) jVt) jVL) Cta)))) (l (o (q (a (a (a (a (a (a Ds2 jVM) jVT) jVi) vW) jVl) jVR)) (q (a (a (a (a (a H0v jVg) jVh) jVq) jVS) jVU)))) (l (o (q (a (a (a (a (a (a (a (v 8) jVN) (v 2)) (v 6)) jVm) jVt) AwX) AVF)) (q (a (a (a (a (a (a (a Bbs tG) sC) jVQ) jVX) jV1) AtY) ASu)))))
private def bKG:=XO d (fun i=>[JA9,JBA,JBB,JBC,JBD,JBE,JBF,JBG,JBH,JBI,JBJ].getD i JA9) (fun i=>[(uM),(uVC),((fun t=>jU (t%268435456) (t>>>28))),(uON),(uD1),(uB),(uCB),(uSP),(uBI),(uAn),(ubD),(uZZ),(uBW),(uOu),(ubB),(uHV),(s 3 13 35),(s 4 10 28),(s 4 16 35),(uDq),(uHm),(uEZ),(uPA),(uVF),(uJx),(uAg),(uRC),(uEb),(uTu),(uNJ),(uEV),(uGO),(s 4 12 28),(uUB),(uA2),(uIa),(uFz),(uKv),(uMd),(uLP),(uOz),(uSn),(uPY),(uLI),(s 4 11 27),(uFO),(uIR),(uXz),(uMq),(uVW),(uUL),(uJd),(uJL),(uBu),(uOl),(uGd),(uCr),(uB5),(uBs),(uGS),(uHY),(uCf),(uTl),(uH7),(uSS)].getD i (uM)) (uM) 7 4 7
private theorem Pq {c:Context} (h:known c (follow K6.get 114 false)):False:=
 Gap74.udp (d 89 (uM 0x460f45e) (d 109 (d 3 (uVC 0x1f046ac006ce815690714080149316bfc3) (d 67 (jU 7479957 0xbf0b1dac9c14c5ef60b61bba84026170d8582c065590bc8befe63) (d 112 (d 68 (uON 0x17e58b3b27146cbcfd8b2f3746a409973658b0616765f17df30f) (d 111 (bKG 0x12130239dcf8203e30dde0454cfd05564fd10648212ceef91efd78ac31461713e2de5e9e139f1d85dcc45f5740060060609c080670146814690540780028000a3432d96ba020cf303452d880984a3460c8139a490c2060746863008ba0a19c04683d002e04293c9034060052d940c820f824612f0fd3df8fe61d241c15786770cef1f7aa4f823b350f103f0eb9544fbf8ced5439fe47fe8cee310a73b21cd9ddbf43dfb5404dcc83948326770cec7f2a875fcbfa3859cd1210a0bbb82e01004010748080d084388022b86815001806a83b0b0710541300c2207410641b1822311e45f42786f9868c1a70870b208e19eff3720e03c2be4e440189dfaa15c20680684c44e08fc4c421a7c26de84ec822ca5a7a2a11be5c2468468ce0214834483c02f0fd5007030389090e207161089896102378e3a559d2e21091b30e2b8e2702c3d0e307f58790399c4c708146108b2ac50838838171c8e047061c48e243ba2c79d28aa0e559acde64667ab8f8cc3c65c62cebacea9bb8e0c2142c1c02e4090740f088ca85b9021c1e0b8fec972f0a11eb86869fab2b0c2ee79fb8027b13b944c98515475aee2555af8c6ef3e08310d0d88e0bf64e7c116f92725a6ac9e68cd36aa70c7eff734331cd7654363bea36cd0680d13626626989b116acd1edebcb4b653c9c9a8d37d66a344686e3885209110e40b9be24e25a35699a19acaa386b11cbc06f3955dfaab254236ccc5bccef96314cc89858c5169669b7af968b6564e8cc1be5bcd6f96fb4708520d110e80b8bf0083f9c9d14db0eeda08cabba6d6f9aa453e93ba3f3bc8fbbc95265f7a98331a4be3bc3f0fb6c838c9108ae0bb3cdedf138443f13c9a9e9cb12cf830dc7bfecf0954b1eb4f960a4bdefbb54cfa51e48791e48292a4cb1e7d5d351d1bb0fd535648a52300eef13270f30c848f8034bb3d22706fa090410c4752bd2f8c2f204c72fb030321e75687453bd54cf4f36f20e524442d02ec8bf0597207ddd9c5ca2e5b3c19a61259b357e70e9e2365055cae838450b8760b90c9bb38c1084619f8c7a909307291135fa23a6245908200d4b0660b8a2317532e2829f14da204ba4d73e5b7754e7a095e1621696916daa1a6dd939336620c025362482ea8c09f000f803e3890c79007c2b421d8e3b00f98b408c0a1f08aee4a892a02080f9c7c11f0f2a22d043058a837fe30dd904df3ec34e0ff447d1e482000ddf5cfb01dd2c85a338be93e637488866d24df025934dafb486cfa1d0dbac8e3e7af49be86c2ffd9ba79353792595de8bb0c11c0b1963ddc53deba57a81a1828850c06e0b937374750b771108785ce1fa7be3d87b3f5ecb58f2dccfdc83d57e60ec9fabd26d4bd4895fb77f64f53ddabf2c02811e889e2ba2f83c4ccc0c7f6c7e09539b79f9bb3f178983b8313225264ef4d1ee47871cbe5ec622089e6be78080baef98dd9e26cf7f0af94b485d2556513f77a53c5e51b485e23ceef604139bb3c1ee02844018518603a0ba269259ac46de1896e7e0a0ea4a52d671d0efe7f018a61407e10f10791895b8351e68f3fb3dd601f1f59eb46fe78c0521606eb7a01080385e363c887cbc2f4ce1ef76f6f3c192a74ebe2678f7c1e081252c1902e5c583f87375f30234dec4fc01ccdfb9b92344610f9155dd3cbc89c13c6fee83221f84e2825d) (bKG 0x4c2de1d0f8480f70e08778f939f9399c792973695132db4d3eb926209ab6fadb5f55a4d665355957df397244e9366db9f4f9b4c8a89f840be93f84e29cc494766146b20273fd1229a84ecf5d9be2af8a9c2be7596b4d5e0b474ea242794f47afdd76af95f2ae15c958849cd108d60bff78f3245f9f471cb9bf48b6efeb27e78778e3cb8f2efdfd498fc71f7d68fd1fa60cb888c9bdebbf07a3cf539d348f4eba489ab5eab7f0bdc231e85f78f5d03ed9af14e9c87c979223184d2f869e3f4147ed187f532d7f0a210a4f0f7f30cec846bf27c7d8656c9d1c8ca4ba8d280677d65fa1e1894e89fdceeb1bfc9e5f1f96c52325845117747ca3ff1521480563838c50b8700bbe127977081f319da11bc7d0a9a43843f112dcef479f5d5c65948548ffc4e5c3e33cbe826ba4dae814978f47101300b25afe991e7ebbf8288628b8b7a7876117d1747814fa215028a6e064e69c7ac4a4c92dd3f9810c9672905c106190b7e866fc90b24ed00c660a1fd39af8f59948068328a4fb8f4433053fbed04a248ee87a781bf634483c386778f11363044c3bdfe6407067360d4900627634d50bfc45c0f107041a7fbce38f1336304594b9e8a841bfdf887108d877d3f45cc06d8ce012832864b23409465e42caa809e21c4c0c9549465610c46bac8a4a0380183846c0895c562ac22a20e4f86fcc363074e18f0cce02831c3aa445ba5aaaaabef1b89891045aece14df961da70a3f4b0ec86ddbe7735380a0c594da7d1c21bf5df96fd9c2216903463e02f297ce7f1e2f31a9ccaf1f667e8c4cb067cff98000bf3e833e07f261917efbd460cfd7787d80404e989e7ffd172f85847d786c766625b341a6d2beaee1a2127b47f526a64a2d47abed4c032ab6bf1a87c88907b91762781bfa41e1c31c43799b182261deff32038339b06a480313b1a6a4dfe22e07883820610c3c4f79c753630459bb9e8a4c1bfdf887108d677fb0fe04fe29f84bc92f6948386f392e6585e24fe1a95b5b654c63bbf22b4924b396079dcb0a634d5f992fa940a7a23f1c8a824a4921232452c6588e673bc2171d665fb4750fef438c2e98eeff50f679267f89e50b338b8eaa8b1d6d9d7c4a131f83cbe56518a06ff613e1bf583a70c7866701418e1d5222dd2d55555f78dc4c48822d7669a6fcb0ed3851fa587641a20d56f9dcd4e0283166f69f46986fd77e5bf670885a40d18f80bfb1f813f14f84b925da44186eb28b229f8a0541f6a7128d243affe4d9a944323cd366691a55f325ea4053a23e7febf97ed288c46bde0a7a48e1e90952517029f84b9fca6293a6925e5c1249e8122595491e5cbfa8a928e905eb795ede88a267f60d258c408a3e971b9945e1e6902cdfe9b76160847069fad08a9fe967eff5157f294cff424b622a22eb88a663949a620fee8b27811f536bd383359a49c4b4d273153a37d1d4e923648705fe5c47cb1e05c11c91d8450bf08c08db7529ebbc08c80bbb1d3b508cc351124c4cc6791e844015fbb42a67b1d31f2648480d0f0ca0b9fc5fa7bf1ec7d99e25ecf41e99a1477e9df5edddfabd1b02f51e812d24b67fb53c07bd16f7f2ddfde03c6789e98b65bb2b4fe577f007f0f1798cac1f62d3a3857cb804fa31881dfd48710624e40e790b8dd969f4f5183c67971f3f199d02d22bd58a351644e21a534463902ebfc3f878bcc69e703b13e8c6207539fd94b10e2f1ca642e374f7a8c1e11f3f3f5fc761b0b262595ea83f8c3d979046f8fb0d1fa280a1e482002b627d71f67f4b21714e47))) (bKG 0x4479747778760b5c5ebe0763afc26ba4dae8325cfd74f9401302ede3c1d57e188284d4c06e0b882e71fa7be0f767bcbdbd0f4ddf473d77c7a3eabd8eff5f493d3ea44bbcf787baf5fff2304c09e889ce3be127c734e117d09e06fd8d120e89f9386ce1b82261deff3203819b47360d4900627634d50bfc45c0f107041a7fbd1381c3b0459499eca841bfdf887108d8dfd3f49e1be61a30653e3c27c2682386a902dc5c6d557bc6c4c1100b5b3826f961d4e08fc587486bb7a13870aa08b2929ece01bebbe5bece0214803463982f28f719d0bc090e3b5bdec0c735a1ebb11a4bbff3f1e3d8f47e88284d0d8720b9717f93cef70f7881c3be931ec8b640c207bb5ec9e4f40e1ea81b40c392bb4f77ea67d87a547a5ec2f7103c791e8819a1c8c0db8a47e878d7e15f77c11f08fc462fc29f68cac859ed97483d77c3523e478e220a4132ea38fd979f464fb88bd1e3945ae41486ae232b5e5cb25ea7ce3f9662cc99622336b20baec9f2191d98593663d6beb2f41216bd2eb8bad32eb9ecd39602cf8b0e2d70b5d3b5f6cbd179bb523634ffb868117c8643c755bef70aeae7d7718e58e5de7e9e18f48283f1f47f621db3e590bd57672772cf167932cd0466d67004aaec79666b966672167bb0bd168f0128091ed0f7213d9e9cb3059fc599fe17a0bc9fb46d121aa243a3902e2cf21e5de30df1de1de876416cee7de9e7603a3de9dc9ffc9eb28b28fde9e7603bf4257fe2570586584b262b32eb1ae27c91a70654709f346e4408d28c5895a0bd488fde16b1e4c88e7c082d5f0c7ad026ce8153d0e1c08f12379312aebd4185850828914b8680b8b4e3e7a170bf0b863ebe1b86e8692eca10d8b4e7ea68b001b3b4e564da665175570daee9e680e58f6bf8ed3cf988a4c3fd117613f037fba4f920fc3878387c708c1c4c3ef7fe7601c318cabb842204830c4fbe1b4653165c336280dc98a4a170a87aa8f89f4708c1c6e5ee7ea6ff519576298fcbffb3f84f9778a9f92e12e84a40e0de6ffcd90259389ada9288d0298bdf696d9a7e9694ea46196bae9e4a14e483e7bf966bb8520d0f0ce0bdfc53fd23ea17b0bf9d3c4bd5ffb2f37f193e9a5fbf2f573e7bebbec00c05c737f2f0b13b30ff48fb6bf5faf349f3dfcbb01301185a490e8de0bf61bf893e3f78d5e99b866e8668aae387ac144bc61a33955fa668a784956237a7e8ccefe58c74cda26658c75298336a9ef9e66896e30cf64faefe5a335bf96fed1d88628d119120bfb0fe27c9c6765d4b897264a81c3797632bf8a92707d7253e81e507a7a06bfa59e9a9a6c72cf54ca997d74e4a3cd47a77f540e7f4fe6e5c85209110e80bb884782a2a4e724a296cefa09682431e13e725cfc48e0cb2d1e3d5cb2415f957f49cf91d0e1b68585db8ac7ac7947b6f88c2bb91097c7f10e091c2077f0e1bcdff926681a031f93358fd5c18480908720e3fabf325e9e43ea4f7fc81948290c95c8b4b789808041049003e080e2c21400e11c3c22914e050137a6e405881a6904b28d0138240481a58896b3d082075e5097208d63b049e51c08180d878440bb83abfc787a1a7b83b0fe98e87b780010fd398adc9bafa7980fd0fdff9f81020acf8888afb2f0887d3bfe3be1df43b905d9de0ef63bbd3b8e843beee1f5778d944a470a46095649577be9e7703bfa2cebf957bfb40520e9045236352ae2ffe9dcfd3f8383930abb79e2ff9c2e8ed49ccb84a00d9d4f8c833d0818f085959b5f7c610734ff1e7c6bf02fcb9f9556123218524443602efce39326d7c74688f4eb9244697ceadf679218f20ba5d7e9c8e8fbebd35e14e4b22129e4b82402192c4101e221c805481400c2c197911049731856a3ab7e163b5938298bdec16b37850804c2e1b0b0580cab217917dfcc60e4452a1e02e47)))) (bKG 0x3790b74437713785c17af81d8e05784d549b5d064b9fae9f2802605d7c7a01d57e1886703920220b9c769ef83dd9ee1e3b1bd0f4dc1483b785c11e8fa4f1fd92fb5f492d3ea46b7cf7af01eebd7fec8b12e27a22c3ffd8f831371d05d8b844c0a750a7a2afda1d11488a5f37596a951a597bc5ea32b8e98dd1be13223a6e365d8c371d9f6071a8ce9f603450ef6708d15d91c20a7ba43bf3a62cf7f6a700ef43be39cce93a8e8f622a3eff865b309d1e67806779026d89f7309c1df485d86277c96044506a7defe87ded2d873d4304469d1f9f70bb7e5fb1ff22f3de88e080fe9efc1ef67bc3d3be8f454c8f62efe1cf6f4ea07b676867fafb16a5ed0b195cf3cf7d7a07bd3df7f63e3bf2f43f91833053d88cef3be7c12117617945c4b2f16f4173d8b9e1724b70212c0a4d7e2bea8b98d3b7257f6b93481496d1ee654ed92cbd4f4eae69d329e9c8bc45ea173173eae4ca878f73017953b68b2f4597e145c86a4d129260bc7a218f0a65c95cf445bd916f116998e303e845e51f8cbe159f0e793f7169ba711eab3fd932863d706f84592a9b5c1bca3628da88e645bec5a03d5d1a1f9e4797d934863d218fc573c8728d119320b97fa3d3fdf3df037429f0268d4e482c59fca3f66e69ced9d968acfc97faa8f4f296e551e4784796fcf7d4dc57c4bc63ad017fab3f45fe8bff5b885a0d110f60b823f47fcfcf1207a3933adc20b205d47edbc6200f43102100c2042c1a82e2d6313a5cfe2e73b9c0b936758afd0b98a0570bcf65c9d2c17391729e815989c8b7f4b9914a85bf93344cd4fb9d4b902e7d1466fe7d440ad44e513b5be21aa34404102ffb8fc2a9d33539c8e44c529ab7b15b8646390b8cbcf964e29f7af4aba90d860c314382282e494a10e6870f9be0395fd144487643b1cdd07c872796f912a87ec0b04f7d470fcaa6f888ef928ff4f3780cae704797fc21b19b81e431fdc9e8f4811612d944930989ef5187cb4bfb188eeb91f3fc79f81abb83ab9908f918886d9886b9182a281affa980fd6bf8ac21180129884afaa3fe3e7f0395de0f621d9cfa1f238fce4f792c05b2e07074462327fd4e03fa1fefc5b622b9e29))) h (by decide+kernel)
private theorem Py {c:Context} (h:known c (follow (follow K6.get 114 true) 121 false)):False:=
 Gap74.udp JBE h (by decide+kernel)
private def bKH:=XO d (fun i=>[JA9,JBK,JBL,JBM,JBN,JBO,JBA,JBP,JBQ,JBR,JBS,JBT,JBD,JBU,JBV,JBW,JBX,JBY,JBZ,JBa,JBb,JBF,JBc,JBd,JBe,JBf].getD i JA9) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uGr),(uPf),(uFB),(uEV),(uWv),(uQY),(uOj),(uMr),(uFF),(uFU),(uPr),(uEw),(uK0),(uKM),(uRB),(uA2),(uFZ),(uDu),(uG0),(s 5 12 21),(uM7),(uGF),(uG2),(uaI),(uQa),(uD2),(uWQ),(s 5 10 17),(uVf),(uCY),(uBp),(uCK),(uIa),(s 5 9 21),(s 4 9 26),(uGb),(uFo),(uC0),(uGT),(uJ1),(uF9),(uD4),(uPn),(uV9),(uA1),(uS2),(uRM),(uHr),(uFr),(uIG),(uE6),(uBs),(uB3),(uGU),(uAh),(uHU),(uA8),(uaN),(uBB),(uIu),(uBY),(uNw),(uEI),(uZF),(s 5 11 15),(uWa),(uBy)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 5 7
private theorem Q0 {c:Context} (h:known c (follow (follow (follow (follow K6.get 114 true) 121 true) 88 false) 125 false)):False:=
 Gap74.udp (d 109 (d 18 (d 67 (d 19 JA9 (d 126 JBK (d 92 (d 8 (bKH 0xf8113f9cd0a1f8fc0f19e68fd04f5cb0484cee9221a77c74c0f292b70b48781372203fcdce68f14766cbccbb732c79c23d326238425e249ef398f997132e226c0fdbe7cc291c81828b96c0605f122c0ff0e7e12172fb5c4e14e89d60819cc49c9842551b393118659e991fb3f2106222970fc073b08874415c7d83b8bef19fea7f6767e99fc6723e79f79970331f785190b93e5c55c7f9e59e2eeb72814f1a7f9eee2298ee37c3514bea8ee9724b99004912a3e06e48c0ab24ef28a50eaa7ee4dc08b89d0fd42106452c2500e9e4af4b74e53c25397a218f8a4f3211750f669cd1995bb0ff67921a8de74abefb3b9d5cfb9207dfdb1cc5c513fb82127edb53d5c5574152486633c205cdc783ab9c9d1c90b099704a2b794c127bd3c215a855e10ac5f8517ee5fe0bb5d91fa229d5a541102fd1fd2a30621d734c8509d1ea1e08702bab86de07fa743bebae7e5f136d1c4dbb80799506f26d928186e6788fde4f31d41d73e710a1d60eb91438ea45413c6fd3d3bf7ee7f2fd0d1fb443e65a36d963405e67919fbe4f9fc0fb5f1c7e78868fb0fb92387f844e11cc955a13f0866abc3e42235119cc4682252f86d63fcd1c9e9f491c4f73218c75c7e88408d4d08a039ce2ec47d10480df3edea80aa63ed1838854604a03b702cfe2bfcbeaff806fa0df2d91e0180afa16744814625ef726c44bc065a8d43dd90fbb177228449f3b2fb3d5b31dfaf9d8162585630b390b31a221c007e3c39c27eb1c16f16eac813e58968f407da96280092ebc53f6ab5fa1f4e5d6290e0296b93f156da653099b27d1643f7f3ffbfcbc4d03f41bb030df1886e3d807c484776eae9e2e467e8fcf330fdf90b03239181af88490d0f0a203c1095a67892b216ac92100370143d83d5116048c5ccdd5287c97a3883e498199795e8724450dd6902834dc370de2ff81e84cefd05fb4c19a53cd324f09c43d53b3345c91e6abcd81b60c5099fcd4f89417ff271f8fcbede9bcb4aea077af159341e5212a3de7b3f774eefe5fb93d5ecad88b7cba87f8894139112b47f05a7fbde6f5994c82023999d260d21aacfe645390866ce9faf3ffa79008842234c44007dff58d978b9fa381a184047cc949184881cfd59f9c048090880015841c608683e01e01028222f8a786bc3e1f0df0117e5c6a00f045b2f1986ac325e0b7d56aa7b90de55ae6d9788b95c45f1bf4bc82d4875387b908be0b8dc52070d96d7db4db3e00dadd6d299bd49f9a8d6d9f86e554d140e1b0d8a6b68d876c8300d4e09a03911afe7ece3c679a3aa09e3a64904fc9e90224c40fcfdc7e3e5c014490cc0f13781b9f3c6ff0be6be7be01bfb08653b863bb8b8b7a67918de77057ca5d0bc30658e2e8e373a1715f630546ba97898de8c9f12eb2e02e02ea5e21a834423d00e45) (bKH 0x87396f431691a29b20c8379c60115e1896a282c4710854208a4922d20ace75709eb507bef763c2f1b53601cb1108642b90ba1f674e711c753fdcf4183a021e84397849514b89603b7083a8808f06b1f8f83c26024c8b43c6bd450898dea0b357238c64fe2f0a0c51f5e9703140ce69fa2c45137efe881fd3979f072374f211670f1ded8883a6946647f6562c659d9dc7ea11e0dbec644435ec71014a8208729944501422845a53cc610485509505042d2bc2dfd3e7a6c82791f0585cc5481c5205279f38fc7bf843621692efe9f3d36413c8f82c2e62a40e390213cf9c7e3dfc27e21691f0c813fa24b48a2b87e0a4348347bb6b280d85b18ea34ad8bf10a723414b0d39a23474a43128260ec4ce88bcbc28c8a605001e2d08884684591b8d8095fd0e9080c30c537145151c7937dc9d84c32768d41a3503ec55cbc4033cdf4b80aafec3b1ec054b474e9160b26b84cd4f8cced1342fa3131b4ac54e2b6bdf444431e30f06e4692efa743fcd87d0f964ea5ab0eae25e5329f4cf3fcbb31f9fa392863c5dd1e5e5c412fd0e1c5cdd8ff5b79789810b35270e6eb1b498b8bf86357973e3f727143286ac7e7e9e60d3ce8644d2de354422441109038c022bc302d450588e210ae50047245a41695ed58a706c301823a61312d9ace460c1e8cda71e689a0518fe0e1236fdba793ae5734c881c4aac84372838094e8aa039545e12f831e2dc84beecfe25e29798962c4b97823f919e86c92862890a3ec2a88ff43fbb73863cc8723f809b2f0a022991800752b569148b08b1782bba8bfa7344d314917f2b48a55b508b580aadafae59fd2549bc932bb285f448d2d7a38b5cb8598d4b8b003d00880ca4105cc44e0043410a82440a21c40971183a81aa3283ca684928016907e53a94ab418767f3dbf1a8b3a504a16277175f3f5fe0d7911c3f10b09f4a842cfe9f1db6413c8f82c2e62a40e29029ea7d3c7bf843621612e7f4f8edb209e47c16173152071c810f53e9e3dfc27e21611e3b)) (bKH 0x2d1fc16084914f1ba8ff0f0081451646842c8508718c3738d47629cd69596e93846039be10828217114078a578709eadfd1bc086e627c3c13e0e2993b5a7af57a646a0f174f93e1a7a0e5252a2100efe0b042094f1ba8ff0f0081455c34216428438c61b9c6a3b14e6b4acb749c2301cdf0841410b88803bd120f)))) (bKH 0x7e07219028508f6baee04f34f329d342614b508623008649992de629a9e9e3119411043e25f080b385a34b4843705d79df9e3a5142f1177b584374c9ceea76746504768ef2c2f57e8954a105717f6fe7e3e2cec6c9f60a36c6744745f0338006d620aa42923bbc5f6f8b51babd9d970e8730ec89aabb7269fe7f4fcb97279f0c57e4697a9e14d68bcaf3f6544e92ac91f91f841786775e88902c7488ea7ab8dda1e22f3e699a1101a7129a030b0cc8c41496e10b146852c0fc62186347a1c1a948207760881200868c45551ce7cfb71fc738e2e49e8c8462d1e44d2b6a5909bd468e7968cfd19231de978e8adbfb468d89b036dbc4524fd690857469b8477cf9fdff5cd4d5a5d865dcb14a68267cdcf29c9769bbe8c884930e38ed95e1fa6f1cfcf83f2e3d0f39393ae1ab53040b394f4dda4f572d7e44270d1e3e4be1d81edc10fbbf09bb5c9b675c971b0103b15402c516d06c0c888119a96843944fcb22ddd7477e0a190123dd17714d2f21f41f059c5ead99d725c6c040ec5500b145ba1b03221023352d0439447e59169f41f050b0048bba27714d278d370c5a3d0481114844a502088e4362116ca8846139089c883008443c8c18b83b47c62224824251cc04121c868ba2a21188e422b98047c8c19383045db9347d19f2f5ac9d112d9b565ea454ba26fad9f524d4da6055fb6ccd43543caa54216087f4f9e9b608e97171c45481c5205279f38fc7b3e410d885a4b9bf9ff83cde670db3c0e3b3b8cc42b3d8ec44a7218cd065f6f978ffe67d9088c0359888a83bfa7cf4db0474b8b8e22a40e390213cf9c7e3d9f209f885a47bf82c10379ea70188ea678bed58f5e2d1ed5bb64f6bd8e8c2c9b710bcff8f9f571fc7701011a21a73d5f71334113b3113945736747b74f75f6218d1424613910cf71bc7a9e01847498f2d95879785b3a9b9b4b2f31d0c169e10bcef5781c09f4ff0f0087c14c7c5cc276bd3ed5ca68501e54f24f3e038b4f1072a295104070a39)) (bKH 0x26029c844104060913202014a286308501a34035142c846c11804138a843045e20dc86058207fceded1f9b7df8e51cd6a7a33fea3b516f2c42977e4d61dc0b8a8d97b3fc44053478e11cf691106a0d9891e7f09bd2c6b8571aef212734463880eb3f30bf6b7f90bfbf6f95be657a7ade7fc78c2e95f8ad6081f68976b79b1c0c72ade8fc3afdbe16f9c2e45b844e0ccf0e1f9c3826bcade0b7b34c20b834ccd37218a34444400f57357b8e90fdf8e51ccc27a33fc030d318ab0685f33466bc17aa366dce7474648d21908046082879e67053c88046cbd3db7212734423580f661976c8a5eaffcae7c359eb052e8380f052f6f086a5752e891030fe7bc1c9bda8b74fe5b47693df8eb3296d17dfe2f8e3ff88bcb795aa15)) (bKH 0xb86e09220fe15e478bf2fe5746f1be7be71a01e066cde7a6d6645e48c8de69a00e4f6f4b6126d442242a8bec8fd8f88599ffd7f24d4393691961f4e0980bf2184f8f6e17768f34790298ce9f15483867025cdbe028a05466e828b008213551a209c17d44582e2810fe822a42e3a38402948204010615e2842015929d124429532821541eb9caf9190cff91c1c3df3a5830f3364e993eba3c214c0e3e477f3f35b478f97d22031fbcee6727ab013c1cb66f2bbd202c2eef33a5c24efc9e876122484e26030cf98d1d2fe78230fb184c64d23fc137a22250c57d0928a3515e3d10d5ff0805b2e179de3eaef8cf0256186aa84e63d04aade8a45bc35f9ec69cc9baf86a790e9f785379ff95dfc797a780b7839db0aba69ddc9c644b4a91fcdce44cb413e28497a1cb4884f7ad234367ff95e3d1d340d9e9f161302f86c565b57853e411093de864eafc99e1fe21f3cefe0b042496f3d5c7e397125c000b7331c9c83d187933621f61f6d59110bc27ec76d4989ef4f6540a89c896ebc51f1fafef7c97e1ee0722b3922c531722e85ac422613b844c6beef576b8940ea5f9f319119df7e3f82c1082b79eae3f1cf812e0005b998ace41e8c3c99b10fb0fb6ac8885e13f5bb0bd2627bd3d9502a272263aef44e7d704f5797ac290281857d0b0584d2188f44f09f4e9eef327fd53e7d3c8394d4a884038904c06109c86442ece532be4d7cb4594d0453b8014fcc49a090e13698350aae2e4e9cc70d4c9a05874c8300d4d89403d9aa560427bff3e0509d00cf9b226b1142629d27b2697ea44993fbe17b9efc86210b04328de351f0835e6ca0c0e7140473f2974820c48828810985803e118245c208098109d942b730120e0a1079c77b42973cfde88415ecfbc1ef67bdfd010dd83d90904077d920304053e44c6239bfd97b33c2f4ce8b5fb17a45cc3e38f54e784606fe182413018811c7ef476e5f6fdb7e0997f79ad6d1744c56b097a8a925843d6f2bef6402b52e945b8230ede2d01233c37a1d008b4db93e63d1ce5ff9fc17e27db50f3898c97cc428414431137bd8e4f179ff627187a71938f38890d7ad1f9028d0baf9dfcece05125855e6a820da9c9de54b9e14043b47bcb8602faba6d0f133993ccf339824086954824dc8c149a41aa94993d2494f97e101c191ab7c4169c87c8e8ecbe3ec7c30214f131cda62896245ec2dd138fe9fcb89b93d252ec194362053e7a44967d0e120a8254929a0b0c820828cba2115082391908804110470215c115049050848c7858209b8e57f9f026279833ec47836424f9a564478b22313d7e9321a53d1261321e30e3cfc77ab8bf01fd87f0f2b80f7c90f98d7cf11ae035a59d843bb1aeecbf2788978f17a7c5faf321f5e9f62b30b722e2ff371caff3e04c4f3067d88f06c849f34ac88f113444a7afd26434a7a4f1321e2ee229c95ff3be39f0243b9fc06339da449108318b937a7b2660499c11a444d24dc2a70212335362600e5f)) h (by decide+kernel)
private theorem Q1 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow K6.get 114 true) 121 true) 88 false) 125 true) 109 false) 126 false)):False:=
 Gap74.udp JBK h (by decide+kernel)
private def bKI:=XO d (fun i=>[JBF,JBD,JBO,JBg,JBM,JBh,JBi,JBj,JBk,JBl,JA9,JBm,JBV,JBn,JBo,JBP,JBp,JBq,JBr,JBs,JBt,JBu,JBS,JBU,JBv,JBw,JBb,JBx,JBy,JBz,JB0,JB1,JB2,JB3,JB4,JBA,JB5,JB6,JB7,JBT].getD i JBF) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uOe),(uGE),(uM7),(uC1),(uKx),(uMh),(uI2),(uBB),(uCJ),(uTI),(uHD),(uIg),(uaJ),(uF9),(uSe),(uBM),(uF6),(uJA),(uIT),(uIz),(uEn),(uCE),(uEN),(uIr),(uT0),(uQQ),(uDP),(uPW),(uVX),(uLE),(uPr),(uHo),(uGr),(uJT),(uCR),(uGB),(uOn),(uEV),(uIj),(uBF),(uOQ),(uDA),(uIF),(uRB),(uXA),(uPo),(uO3),(uFC),(uIl),(uGm),(uA2),(uFo),(uG5),(uBC),(uMN),(uKP),(uGF),(uDI),(uCd),(uB1),(uQj),(uFn),(uFj),(uB3),(uFP),(uEQ),(uMV),(uJl),(uD0),(uPM),(uB5),(uD4),(uIo),(uU),(uOS),(uSs),(s 4 13 29),(s 4 13 28),(s 4 9 27),(uNu),(uVK),(uHK),(uET),(s 5 9 22),(uOk),(uTt),(uAY),(uPC),(uN1),(uSE),(uNM),(uV9),(uKI),(uLM),(uIK),(uaI),(ubC),(uZB),(uDV),(uFd),(uEa),(uQw),(uHE),(uJs),(uYX),(uWA),(uTV),(uE7),(uRn),(uAH),(uQl),(uGT),(uCO),(uSk),(uGg),(uHn),(uHI),(uHz),(s 4 10 26),(uZq),(uCp),(uHM),(uLb),(uLx),(uG3),(uCo),(uAn),(uE8),(uDZ),(uId),(uRI),(uGM),(uEI),(uCa),(uQa),(uLQ),(uM8),(uMO),(uSa),(uWQ),(uMP),(uDU),(uH8),(uHB),(uJQ),(uE6),(uZK),(uQJ),(uXV),(uFU),(uEk),(uVW),(uXw),(uJd),(s 7 11 6),(uFf),(uWO),(uQf),(uZn),(uWY),(uQL),(uQe),(s 4 12 26),(uY8),(uNw),(s 4 15 27),(uY9),(uCl),(uJJ),(uRt),(uVV),(uCZ),(uDu),(uLX),(uGO),(uFG),(uAh),(uA1),(uBt),(uMz),(uA5),(uH6),(uGs),(uQp),(uLn),(uRH),(s 4 13 25),(uHH)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 6 8
private theorem Q3 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow K6.get 114 true) 121 true) 88 false) 125 true) 109 false) 126 true) 111 false)):False:=
 Gap74.udp (d 120 (d 92 (bKI 0x271fc1a2605843720cfdbfe75f1f978302fc43e486fd10c1ca94907367f2f23ba9e1cfe53e1c0171587c7cdbbcbc61cf39d71103e684f8f5a8f193856a72873ca7bbb4fab9c27dffa600e0cb9f41cf13c07bf7cdc5c84e00c6999226184489856b53033fc8e77a9f828d14a06801c244c0a020f) (bKI 0x1302a71fc421680480655c065ffbe788b91702f9047e811b1700a45f1e8e202600590b6be7fb1780fbf0510f86b8eb82243d7b27a7fdafe07f24d061005473f1b0945122c2466805e1af153521f017b4fc37e7ff0ff8deb9939c7c48ac2bcea267e308cf030ece9f3f23c9c278a50da12606ad00a869252e48ef28cde0b8499a1b2130717e6ff8180cc8310d100a001e3d103bc376dd19fefe3c992bc38fb8f594d3551494336a76376e49d35a8dd7779cc8a4b0fdf41fcce913863b66f7a33edf8e1edc21eccbf7191975ba4135144ed9269591b8e7c79f3fadf9388822ffe25bfdfc7f2f0be712058b82eeb51e14809f54ee5dd04b58637cbf4898df7f4c4016f124cf65e8fe0fed7e07e49801e08403873e33ca8a144f28cc00f0ef133931ed3e1fe727e24fcd33997515309e730b3f17457ad8211e88310f789b2bdf93c13f7cc269e0d0643ca9b29370c699449f02466567244f22a448afcb27a6f79e578dd04ffe42232445c14e597f143c185cfebe15f37abc15e96507703a00fb74b7e4ae671f87512413365015975c5a1f1e571af8ff6e3b73597ca1a61511f60f9fbe3709f0310687e2d088575a08504f83105204363d3c80404085225dc6df9fe39bb0c3cf933a5e1848cea7c9b411c9a4a6ba3e0171f7afc9643a11e062af23afc2ff19f17c17eac5edf0ba0cde033f91849d1f7450b279d8648e71fb456113bf2782784f9140439c2b77bc5fbb2e17801086a14d25e508205d1f4e82b486ed99c8c0defe98761fc9effc39bf874800184600ccece274c0c4459ba6f62089c86c53bb9507e5e045264420efe84f04f6b9a609948179a2048ea0c8e8018b2088aa100b2e4a9a04a0e730480877327e2306f115742a192013d3e8fc2c56e8e449cbc4004fbe2a7a8e1512df0a0338fff73331f1f0f610133417931f011322390278288b0fe060cfe7e6c3f0e7f02f88217d0c1cfe03f8cbd041c9c9cecc01d7f01036a3f364602ce1ea01071a2950d403c8064fff798cc3e1f0798c028179f88c43f1039840a203031e03033fb9987e0ec3102c410af20198ffbe7888c88c08f409a8332888c03912d3d1fa20f3f09909b479fec4700fdf0811a981180389f9fe3c04e84ea813e01712724390485421ae2222379c3dd1dc5838914b07801e147f97df861ca5ee811a3a1f893921c48e2242a10d7111113d23e83e01eff160e2453022007704418827f6bd7f6ee1c98825bf374c79cd3b23f44195477400a302e668ff1e6e334c6e7bf05e2304f8e3a7eefa9c08dacef66a60d4d06a1ad2106ab40c9f719e32f2c23501a990f119b1df8b33d032a06479de7757bc8d4108c2fab9fd6b4f86acd4d0e401d13a67513a6fc6bdb0d9b7c180a3f4b952a394c648c370a0c1598eea54fe0a965c821a3f127c4b08edf07f7838db811b35ee0c6c85c5f89030d150801402b09573a277cf99f7d6e160c30436238078d473fa79908c8140f73a43d309f2428a79ac3a476212b5ea75d3cfc1848a543a00f00883105557bf955e6e1bb76cd8367172b0fd8e58e8ed10fa460d8d265d8e9f38b1e1c61988e027c4707e726f75e0bf6c1636e44162bec150b45b8a834421212b942e7d0eb841436ef667e0c4453424007115b40220c4158e19e2c8e07293b980ca02e3979793827e461314499b0bc8befe8e4022f74d9f87c0dc68ea6d67e21c21f24f10c10dd508dcfde65e7000dfc09f0ae0867272ef34f2f979c384097f9c2406a5c5300e064f3f1e07b7e19a7896d3091ce94e81c847a23c88013245fc880879fcd3f0020c310417fe7fc39bd8333f0ed86091ce93f1904791a2578f3fe005c7ef5fc986c09c470e2178c33ac0a8ec108461c02820ce086021090029fcc2d03e025b)) (d 136 (d 90 (d 139 (bKI 0x267f0c43e1fe175c42c47a9114990786184150a12709408a3f2ad47c086a3be00e01a3e6739f0b84386f97c19c1b81b8799cc06947fa6512eedf70e2655b26bcf0a7e941e5392be8fc39c39558a3c39f82ccf4e46e4f874f1b47398f6dcfb871e5fef0c187b6e87ad92fe54be4d364eee26d50c2b53b4839a5f6ca8cbfccd699397e7841094d8ae01c46aa3bfb56a0180468e94765989d198e24d11e48399e141fb378322beee7c3b1be09) (d 92 (bKI 0xb68a2ba40fe0b0437fbe6333fda94127b1d90c764d10a204e7b342a48831420b4e62dfde4ffe8243444432ae6ff3fc1e2f538ed42073d8ed364d21988567b3129c863341abc5bfbfefe22300d662221872d892bc996457829d1ccf6718acd6a92f6c3ff1b294420c5a06c89f2f981beddb4d9fa672b1b282846286398a65fe311a13090a4faeddecde1d3979a17889ac6b384374c9ceea7e73e78768ef2c332ee4e6c65e27b72970e1e2a4a5460c645a849853f73133742774041213ee7e7e0c345342200715aae0d8795747ebdb8721d550309cbd80c3f40de1ed0194e4c50fc5cf89d72706819fbd746a84a0041973158b78dc2a6b08ba3cbdb8a4544583290242e7d868792320f38a4264699c4c13b351a6ea965d546e2073d8a059ce5fc4b0c8d09848525e78f7d33a72ef3f11713c21ba694eeabf43b47996081252c18807f6f4f6eb9b1d1e5c07ae5f321e8a4aaca13453ba8daf1cb0063f6cf050929c0f803fe3c79f4c7471e4a7887d294288b62b144dd4f526a6d764379a828494c87401cd620135c0705ec41903180142be108718c215d207f0586ff6da6333fda94127b1d90c764d10a204e7b342a4a431492cc5bfbf2fe8243444422ae5a2e743287163f71f2bf8189921c45ace0cc838ec494908f136f379919d81fab99b980109253f3eaf134a78910f9497fdf23a4aac1821c90ede406c64388cf308c8ad08088bb1ec57d9074948ef7b0cd02441b03858e9b25c5828f1a6f95c265eff1320e0b8b138c0a3b88306c53229ca129a5116fbcc4d094e0972f082a29711c03bab2ebc8f1edcc9a7024fa144c5a3ec72c3a245d4ed529fb1d198f00380919a5841094d88e01d9f3ecfc5e6f9e8819a330666f8626d60510a1d8cb45f99db4c6c5e5dbebc2318dbc2064a6c4a00e261214bf89600dc8d4837d66fbd9ef0c98bf96171022ec4d3043aa44c4ec509baf5b9f94c748ed2c3c27eaf5b37afe57d72b894063f0532c16711d2209b027a78bca59dd64b657aaebe52d827a3812e251371f6e7b71e1d01d3c43d901e98f96c56289ba9ea4d4da60ba6b3505092990ec03c6a4030f229e371ae0c3f30f06c4d90e71c0a680d2e04c01104c3222d0d71a23565858715bdc8b00c3804c3829e5e2c12f9ebc8ebd7d3eb2b2014e119414e079386815a916294eea4ac9ea75f2290568e09710893fd1cf97cb2c9e826dc55a2d856a8fa7a489a4da7015e73485e47c44bbfaf464b8bb903245640128ee232ecbe561fde7c2922e12fe3f671e31d51d504f1d324827e4f48112621713ede3e5c014490c887b71e4bd1efb7af4bca38aac42768c8a273e0c423a6a764f4e9859cc47d8595f97c0c56644520f08571299e3dbe5115e1300c75fc83411ce8e011e5c0588523fe7ebf975f4bece00576ee6651198a78310466653293d5d4858e611eb0895fcbe030ac64461ee1251) (d 132 JBO (d 87 (bKI 0x3f82c10bfc2f47c63ae22f504c5e0791748a8293b15285415b8afef5fc21910711a1b0f803dfe6a5e18b5a22f4013179445d22393234f28d2ab15f6fa972055886c89e7f83743e31d7113e4c4f02e44eb1d21cc7ee54960ddc53fbc7f97c20468603d00ee09205820a69e5dd38ff5facc1f07dd0665538e3f22a8b0e3cad920c8e579132d2dc7e062b9fc9166224a1fb69e5ddb8ff5fb2c1f07dd0665538e3f22a8b0e3cb1900c8e17971697e3f0315cfe083311210fb9a7977ce3fdded307c1f7419954e38fc8aa2c38975ec906472bcbb778fc10513f92f88a85e41127714cf80c4dbc113b27f9bdede36e06dd889aee311b7ab221e22f2240b31303c51edfbcb7891192234f2672a7e7e543d8a04ef91191a907c387278259fbfb3df8f87cce07188fe4133678d177270a1145ddc4e24f994c52edd66ff9e9644940e268e1deddc9b94dff4c9f5d9bf45d38ba733b1ee576a6d1aecfa6d39dc7989c64e3e18b2cfaee78947fe55320b042ff3c5af87fbdbfe1f481219e3f231c08c300788ff360721aed3ea37dda8ee5b7276380c25003f9f8c7fb2db0de45b3ee8f478f373bcfb3af84f09ee21b2880566232a8a44e591884c55e40c6373820d61edd2172873f18fe05068722b9ef4977b9f4ce9e676e9e53d0cab428356c27ba7674b042c92753e45e3d3d27b793b33ab2030ac99fdf0801a9a154039c8d93e5a127ef674f511d3f014ccc4a4b82209a7e9512249fc5b9ea4eb5c887c79e7d22321206b94a4c103be8312804c88befed1c259b4770fc43fdeec87c21f64a1a2060578f1fcfd24a3a228e1a0d219819c77478f28f26865a1af7545ecf581a203ad768646c3af204fc7608d9db309fc6de021a504230ce5780413135c56dee4e24a4951b28a59fa018a2ef929128e7c4e8f75f2180f9a19a2f08bf34fd1611661e23416447cf36871ce96c602459c90c67fb8737e7967b34fbd6570924d0cd738c471c442026804707a297f11840a3116884f24485f34387469f9e210b52df4fc3037e2429954802d324fa3b3f0f9fe1b6c766321b3472db4183446b9a27e9326011aed94472cfa78de86b479b68b4c35913cdba2cc92516481627c9fdf9f6de1bf53e3706f0c184db4351ca59868e95e964f65d2293a9337d9df4f06a3a2e6266d1140d7b656f95fefdbed4f0a7ea7f14e0a78b8282bb520da3c46b852253ad6cb69edab64db53f4bfcf109f53cc3cdaf8b269d055f7a693e7eb5e5b210d660768eec19b12b9f769d97172b23a72c4f4e9f2e1dc44031e220617bfafb0cd78bdcc247c5740aa749001301779bcb68fef7f0510cccffdfcfd099f0fb0811c727ca9c4029ee6f1d7df7f185265e010e7096f0f33bf0e0e664a22b0067e88ca74c4228da9b93cc8c65afecf910e4c7898f7f161e07e2f8380ecfc3b61891ca93ea3223e94371e340a3f6aaf0ac41826a683f00e2249) (bKI 0x3f82c10551bfcff079bcce3b5081cf6db2690cc42b3d9894e4319a0cfdbf5e7ff7f111806b3110cab9ff1666d7b13e84793108859f34a488a1444fcfeb3fcfe93d086493c4cb690448ff8ee08ecef23f9d87e47e846987dbd04a00c7c1c5c4d78aedfe5e24b24b4e47479fb840a1f7c9645048f1cf5e0eb54c8ce892e31923cd708e1fc9f0309b1109c03890a655320b041449e2b8f76fc8e05c4b950111012d217626241425d2158e293eb79624ff050c9c4186086c4700e319a74d623fa3e8310642c0b91702ea045d92b42029c4b8011ce89cdd8eb34e8ee7e8e5953b74f60e045382b007457d9e87017d1ebf9711d9d86717411db81e6327a7ee571389cbeaf91b2c003f278df0e7111d1f9c890a664dc4d23db8637b89c5eddb4da693436594d28370f10448a50b378be6933f91a6871a45d18c16310dc7d34f144b38ef37934364727e6d1c6d6cada0d2fef13934a826c42a3923664d3fbd778da38d8d949f3eb20180a05910a24c8cc3e58be8dd6c0627a3bfe17d9e04f05ea98503de22e8154e92002600ba39fccc4da3f2f7f0510f86b8fd1dff7626407e75410139b1e854e08005e473f84f97c7dfc18668bd9e8effc47d339819e11eb74251e671239783046af029bd249623a39fe4cf2751fa6e7c4608e25))))) (d 138 JBS (d 87 (d 19 (d 3 (uGm 0xfbf9fa323e1f610238e4f95388053ecbe3afbefe3) (uA2 0x17bfafb1c978bdcc247c5740aa7490013017b97cb68fef7f051)) (d 18 (d 127 (d 8 (bKI 0x10e900f1fae48fbf6761cba5701565ec863e495825908ba87b34e68cc9bf8f88a227d9e488699db8f1fcf3a3ebedeeae5cc090808532faa2c7d29cd08a229787c43ded3ad2cf4ace5ff0f5fcfd225a5f5c3f3fe04ebf9f060c5836221997c7cb0c4453ba749ec9893573e7fcc9303f9e4c8802de45025f12be2fdbdc9c57c5f7083531325e0c588554d9a79918c9bfc1c7fa263ecf91100939e13ef94af77f737161204f14900337338d386215537982926325733ba91e47a43c888841e5a5d651390a8143170124ae7a0d) (d 132 JBO (d 135 (d 152 (bKI 0x4338234bb77b73873713f1177b5271ba694eeabf041b47996152d70e1fb73edc783c9934e84cb3369e575115cac4ddaccfeb26d374d0bd4dd9b33687cb3e19bd5c87ee3fafb3765e0bd16b4726805d1ca959223209fd2ec54d6f42e1844b8ef56ebee3e0b0921c413a7c92de054eef6de2322c70317a3e3fd1fe8d57047c23f231442368808f3f5ae4606cacd593052f423d11e5e766192cae8fd8caf086d7ef6bd0c3061879c8c8afe17fe0c54fed9f887e29e0a7b020a4610293b674cfc84a022a42b894fcf6c90bca654c298217a41dfa17453eaa22b610bc741e90b8b6a85e53142e47656e169008cf9befb68f6fdd72ba355aa0b3fa2341a5d2593155ba4cb489bcbd25df2dbbe6818080d0a8bd197f463c5549bbc8baabe35003190086a010a20839008ae14210385411113884573188391b20c95388ae248061797ebebd7dbed0d432366061fea18323f8f6261d3606ef47ccfa2e1abf6060d1104938be5fd7d7d7dbf686a393b30319dcb49fe3d898195bde89fb39b9f63b1874a7d05b89cafa76f9fe6be4fa4f94c3427a6139e36314a6338cbc51d1253a50e4e93929cbfe2e8f4c2525d33ce758d60a7cff22f297668f3afb79349a313c904bc242c93488693334f252e5b86c7882197349a0dcd910147872011a5f1e0fd381d407b94218e2275c94c429a78abf94c0dc64ee040a2980dc03beccf0f6f8c4f011a225b370cbd48ac244dd5b3ea49a9b5d94376d99a872a1c452f247304a222a2ace42220b20c6a2949958ee8091a0c0c290288c061631843d4ff1aa09182048571c6011501516a282c471085221084922d20b40fb7170acf0a45618c0c5822c088085702c32019f48c046c12c60b095882c2160ab1498e5480d91301010c425632b195822da77395fbb7bfcd8fa3e581d4fe1cecc8259e716d11fd33cba72e32cbb6d0ec2a9a67edda5911c3bae2b3c286b04ac31818b0458105110605865633391808d8258c1612b105842c1562931d5901b22602021884ac65632b045e4deba2b) (bKI 0x8a64886e53f763e57f7edf7d6f9371febec4c99ddf2b4266e266e69d1bf934c06ff2d18b06e3fbe864ff30fc1e2e6e3fcfd837f3eb4610a61f8d4dbefe9fe271fb77d3ea35189c65f270986830f7d7e2640fd1c5b038fbe877a47d18e1b318fc7ce28120fc24c4a745900ffe7bf9f6ac4ec99c133461ee4c179320eb0d871ff43f4be9ecd91e12247e1e36793480478c477c878e8fdc64684390423fe48b365fe6484306342beece4e6b6dfe5477e220624e8c870e4e5ce9c556be887c37059fb9f08f1e67a6afebe72047c7fa1ccd97617ac8494a99309fdbd05f3d6965d696fc7021022c0ff18cf3e7d6567c28a48846400e5bfb68ef7f57567d1f2b518c7de20d973a4925a0e91289934eec7ae63c5a168d70e1f3e780205407ec7e8c5de633e2c8b3e1872440350079f83e47c427eafb4cfe9f384387e32c5080406031043902113f723d201017e17ceaf89f40cfa1e28c664e1f9c8f403bc4bf59f0be70b302201c403d39f7ca1e2993fa7e7e3a21b214fc452214e5291a941c852234ea1e9dd38c50654e56713d3c81cc1e11f7ca36c29cf4e1a73862114d8d601d96451c27b3c53edd57de1384e5435d07e7a8663506e1d33087e17734f4f9e2c93f0e277248a3dfe14f94f7141abc5a4cb66e4685dbbdb9e3a513f11306b5271ba694eeabe508368f32c2c69f1243a79d1de3bc7f6ff97c5a8669a34d8c1d361125969edb5c3d994c4a326a1e3ce010775f874f87a51145a3caa6488900586f1e3f6fc3dbdbdc9c441898216c45ee0c018984c07f3cdc45ec7f05f7cbe372a7471026af1fb8faf93fc45667e2fdfd1ff27994c09e89eaa27f1face63505fca19fcbdc28be87f231fde2f99cae7f2a5f8be253375c05871fe7c39fe7fde5e26183418c4e1ccf62a94538260e51a7ea20cad5c3c6da1eb3af991babda9998fc5129e38ff9f0e7fcffdf2f89c383a0e311c3cd2b16a54a78230b94d4fd520e4f5787c5e67287d73af9c8feaef5399c7e2db2f9797283b7a3f2d88e88e500474201ac4665358672813a97186fa211bd4c78a8f32bad565f402fd5e69f14c43bab6b8c69a6250e9fd1de7bcb9fa3f34a88ee2794dcc7437046925a7b7d70f49d139a326a1e3f8bbafc3a7c3da227327954c82dfcfaf5f57acad9d55854334a0d245394e4957b8b5495e971e408584f7f7c707c7e2112744493573b7c9d7cffbcbd81641d0ae8ce4aed46c92a4c9eeae4e664878f3053af9b41a9998fc4763f20f91df93e586592278ff3c506e46797c05a1f514af3cae791713d10d58bae1054f1e6d4731d23edfcf6e8d235ad471b2267a6fc9aa23d777e873cbf353ce6e8e7a1f74f3a3103118e473d3c5761eea860e3675f8b91bf56258969431381bda424728b04f5988e19716f63a7fb40808347237f086c1ef37e3f3c4f5444721c9003ddd3448017ed173c0913f479449117e1934781808c5c4200e3f03a40edbe4d72637d3b5fb887843aba80f90f6f364d51caeab2d9fbc7957472779f1d0e6df2b5df5c209f047dfbc8e9c73e32aff7192785f71eb7ed7b0f5138322f0322a457960c389196ec5997ee49228343397830914d08601db92a992e136f9b0a5c7d9803d3c8c45446ce5e962626f4630e7e2ff4f26346f43ba37a01b187988f8fbd3c4b5eeda3ba2175b1f7d0d5f21f72e8b99a939f80085a63479d70fa1a5b1bedfb9721710b3fbaee8d09ab4d8558d3951dd3f73e2faef95469a571b3afc5c8dfab12c4b494271378379c8730a9827acc470cbc1d3fda04041a3a7e202e7d9d7e2e46fd589625a4a1389bd2439854c13d6623865e0e9fed02020d1d3f072a29611003d9acf50e3e3d0daff1fb91a232d68d0fae8cf26363d6887e86caa98f6f665f3d678fb35668de3a3e6c2151a7371669eccf8c4b7d944eb4d3f82732e47bbe0d97ed83b24e44c750043223fea11c7c550b0222ba89c4d1ced1d239fb77a32520c2f09f3d2c2d04a746500ec257)) JBV))) (bKI 0xb9e57016085fe17a3e33cf117a8262f03c8ba454149d8a942a0abf5fb9fafe10c88388d0d87e01f7f85f4be39f30b91bd60cc6f04e46e98b40a5f615931682f7edfbcfdbf820cc4406ff3fc1ba1f19e7889f262781722758e90e63f72a4b06dfa7ee7e3fcbe10234301f0076e0ae57f5e6ba6f55e05bcab022e5100a1003e95785b33d7300a212a2087906b6d137a7db2b635d378fe77a7a2114285dd75f8c6ddd795eff37a52c5d928c16429deab05c682c9ccb1046a012e441d3ee2b86f4a57915fc963f080501451d77afc5728e0b)) JA9)) (bKI 0x210b8083f82cabe8f9fe4b2cd60741df14c679711dd6c5698115d8fef0a522b24fd9fab319c9ff0be21bd713090a638dea683fcedd980c1f119379b8518af86ee9ce5d3c406ddd1d4864c0c4462a1e807992da4016513e07b8f87f2fc0890251e38d1a142886a23c23cd265022cfc20d59d481061229c10403be859b97f3e3ece8f0f2788c2251638bcea4b0d84489e0e3f42054943b3223d52a44b91bd1c6510f8fd43f21119222b3cfbf4ff48fb39bc3c9e5128b1c5e712586c22447071fa182248199991ead5325c91e8e32887c7e81f988ccd1159e7df0fb46fc8eaa08141ac3636010bc002c12743018ac2bccc9687d89bc108116735884f1e7ab13bb9fb772eb970f80219fd0810f1643f2ea6e43886deca7cff2e031148d272c433fe16e3dc6304c2711c5f4068205c21c444104271146228484614cb38ca7a9c4211881105df89fe5db0e24e89d668281e29c848e4c22df2a24c5d759334eedf5830810b87801e410e3e7df84e9af39e8fcca72f0461f46d584e4490fa1ebd3b4c93ae47249fce4d0f85f898f47f3f97bf9d53e3e3f24ba58adece43cdecb7071d1156a6f788889734873812c9c4ee7ee357904949645210e47cfecfeece2e4a023223023da063f801a9511185423b3379a3a5aa7d7c88762d2e606ae224bb7904684c24298617cfb97e99e9f29f5173cc5d28814a37a7279deb5fc053ba3be5868a1e6d5f6faa95c345ab90ab180c6d23f0344c4325c9e6233555aaaf844d37c3b75fd2bbfabd2324ad28abb8422822b281844887742465764ae214783f8f3e1d3a7173ccc84cfe4cdf5fe6bd2654ec0a8c951b043af5500a832a3832650a3b04316a10fbd3ea0aa06bd2654a8cabfc5761513e975ebf179cfad85a3267f23aecc58952040d8955884c4240e2fa48b46a7ab4604831f53c3a72e2d1933f91d7662c4a90206c4aa04262120717d245a353d5a302418fa9e1d3977fd1cffcbbf4eeab7c2df6b7cbf26e0fd7203737568f0ac215248eb3b194dedc9b8bf4ee673e0b7e232a0edf9d2b9f179c7a5f5f4de38f6eac559714e2aaf856da1b1c0f10be4ec7ca11049dbd5b4adb7eb27ca070008388896f8a2e1cbf7e2f4662c8b02f00630116340445d0ee230bacddcb837c1826a5c3700e1239)))) (d 147 JBw (d 127 (d 110 (d 92 (bKI 0x4d081214c18ddaf84f73e0fd7cc0bd17b3d0c0568ee4d6e0749ac23a755f2e2e4776bea686f9fba7c467feae8e7d48ee3f4dece8f48f9123cccf6c00a0491ec11d0c7e534f93e6535b94ca05a09083ef88c11d882ea477f4bfb3ac1e4f32019b633399806e530390d2677994cfebf5f2f8991cbf2e213f77e9fb9f1cf7c756c9e93e09e4f27e9e4fa27cfd1f949292991dff31e3c11c31a3b7c3a49121f7c6953e50ce0bebdd42eca1e943e280a3d0c7e8da5425fd07d7496f28677a1950d82e4f3daa8415205011e82842edd1d3be5c617cf5f1669f4e67b95caa5759d3c7d05288cb87bab4af4f592c7a3d338d4a220790102b5fa223a07091242229bbf65a9564ed2770e91e71a675112662b90e4c0044a715e713ca93d2aa212a24811042a7ef42725c527be125215) (d 91 (bKI 0x4342048373dfd7d4366fa6fc6c8fb9abc27d1229927c6e4908e5b9ee57dd2a1a8833fb62688e0d866d1f743d4229c270e1af7cfddea0d9cf4e7c728fcc58f26d6798f23826cb9b31eff997314028081bfeb10626c3586571c99b1f9d008b307c737eb33f2e8539b4c8aac604136e3f64c4084bb300c1b4707cce043682e1308120b73a3f5fd48d947a51f1448f467f61b68765b611e45023e4f674644e3fa34741742233fad89188f82d847b47a343ba08c071d5cb0f7e4ef9e67ebc4cc8dc3d45a0082d5833b71f74e7ebcda90262c2f46e961e93f8d55e29ef7faabdaecdfa6fe2e28fbcd51b6150480871d771544fde3fde5bdab9fe982a01a2a829864e8e96cb8af03dce4cbc7bf97b333f8fe3957e1f8a5f8fa92141d728e21fc17c7fd796b5ae5d9113a10b6b6b44b80e1211) (d 14 (d 132 JBO (d 8 (bKI 0x21d0a124827488110c3e43f10a275d3e0878a1ee4398e22a4c97625c2117605cb28ca91386090874855f843782b0a67054820104a09e108bd1fc2c8ecefe8eea7cf07e4fcffc8cfccdf1b87233f6f10205f43f369f72715b47f0052110263f224c77bd9dfa3b53cf07c9f3fe5cf9f6e0cb822edc4915e864919f63418a747e05493cc91090ba766fd1b53be1f4f9fe37c3cb9b2e34c04c6f9647c4cea567b2432ad1f433a87c23e14fa3eafcf14505804cbc5942205369257509211cf3fdb03d1d439243685ee09cbbd9bc3872631f88794dc8509e1dd49d2cb1287a3a19d040929b0d803c304b813b2adc1209309d008393209040191239048a9425920e808021894bc3b87f28914e91022890b3d1de022bbc3c3e5de1b2547cd45e1ebf2b3dbd1db0ec5279287a3c2b2b3c8204d4f88801c7efbf2f8e39fb27627c22f288bb1cb30c1be5ed52c723e08b92784368dfd1b8082b71c796e3d91863cc2b8ebddbbaebcc780c8ce90e8c61ba08025361e80785619c4e9102213c1cfed8f80fd57f84f070984c9e710a398c5e172991116210bfc9e2e04b9b80c7e0340fc111f13a3385b7bfe1fab31b71ebcddc9cc4ec197922177165cda99930e4c791d821724437641884a6c4600ef9d6df97c72cb2321ec9d89f08bca22ec52cc30fda6a92391d045c93c21d45f17bfc3f1f8eb9bb0f256c0448d91b4ce392c92092134750f10c62bc292714282a02831124902513f09c68e3f4bbe4f8cc438ccc79d063927d36438d06b9fc4f3c8f19d6e31fecf9c44188e263d8e37b58bd4677139043a72f2d31b938803166ec2f22f28094cbd4c446a6e671f808810fe41123fdc49ae8f7e0b92f68f6a7db83163199bea1d2655664f645c9f97a154e90f0f3ab98936810b27d5fbdafabe5e1d2f26debf8f5f26657cb25eba2f489c85dfd149efa83876acf9f928920cf89701c4bab9bdafabe5dfdb89b3af63d7c99caf8b372957252728bbda0496e53ec35a5999f953e8fa7c4d4bf36814abae5b720a56b83071cbb3c6048a49f7884d3e165463cbb873f0401a9a0ec038ff93a1c160353d5e1e2f4100d246fcb323e0b247f1f1592d3eb49a2d8df635f95c4473ff95d60b5988a50ddff7cf14505804cbc5942205369bd42484a9e7fb607cba0a9243285e3d) (bKI 0x1cc241314aba246f2dd7fd3c4fd1fce23f91d90c4bf19795fd11c9f970f47b89b9372e4e4e1e873f221bff624282d2037eba7e7ba4c1fc6c76a118ab41a7b688345a4035a6516ad4e1a416db4748349a2ae52493cb2c96d710729a2216403cfef8fef91e18f97909c8bc09f3839da10cd889c38a119ca26222ba51880f6a7ef9913c688909e32123488ab3bd3e0fefaa2b9f2f433f7073b4d0737142b1e474e574a32b0afe4e4c89c1c92b456ddb97c479ce20283421d048801ae08cdfa44b47df8bc960a02689b1a54db244c1ac0867069508e255c4c24d282e8edc8089633114a549589970701a9e16003858ccfdf5f6381e87c2b1f3671295eb1c999505c574d15ff442433f3605e496c43e9ae4acd03f7e05f7dae081e881f1172c0690f3975c7f498dfa6d8f2ca5d64de90f437ac3d3e05ffd2a23624aa3b48c43d8debe31ccf8718ab90c16f82e7e56f0dd23a1f50efc43610e387a0f92e6fc81080b263cb811a74b991988c023ed8a3edc051e23c1a48fe4e654405644c472e4b84b0e4739b93a92f894c7c60e7dfa7870d960600fa36f775b7b120fc97cbc1c68a3c2e00e862550e2012321862082236105822124870e08a5f89a38bf52e9764d00d1fa6a9825d3203db62994d1d3b055978c839cfd38f821ccb722eb0c75c95dec8ccac4ac31821402916c88861819c85c20576cf6c56c2b42b448d0aef63cf24af0f5a11525794c38c45c24852ba49200b09cdfdf27be2f75c639f97d413d31c05ca2a0920aa282b95e78ba172a3cc10c88388d0f08e01e00c637fb200ec40b5a72c2043027237c4006940431b693942da011bc4d82e441b221906ca869102d90bb911bc846fa4330dac350086c6c00e064fae5c1faec1b72e50704660d09e08517b35766c39b06a9e7a12464178eddd8f110653ffbff31190f0f07300040b9f1110fb050182f29fb930fc8701838d14b07201d893a0b2f2bf41f8f19f8b3e8879f06852a1568d4a7461fc2623d62459886927e41fab911fef811c78fda0b967d06cf0242e311128d0ab4020de14912bb624f021f49791859d271fd2fa4f5fe3e3865e2c87cd081f45e1433dda990855e972e87b43c841868a583f00e9392465809a40254820925785e9f024f5f24bcde195f0127412786a1604ee84f3483c43c92afa6a3d4920fa795e7b1b06e24977f1d394843a76dc1ba4f439b119a47b7c7cae102a339793c76431db1cf6cde9e411d9bc8e573a447c1912a3c67b2c8650e87f089121d273e60269008488104124af1a41))) (bKI 0x42049b9efebea1b37d37e36a9f5b8a7cabd925d96e4908e5b9eeafba5435106fed89a2383619b8fb9a7ca7ebd422b507991e87737f278333f979292225894eb48a838c2fa79dc8488ee49f188808c03b674a52ab908913fe40c44f86ee9d65e8e4ccc4dc2e2e80daf4a0ac9b707172f9471e937eaeadf439447421a3831e828331367bcf3fb993e43c7ccff1584cc0d7078bc6e30620104eb7793cde7143e5810981202fa3bcee373389821f786ee3ce7d9364e49d12c2f352c840689725c2dcc3eaf25e2784f1137f8701a0144681508b0fe1e7841c08a745900e120b)))) (bKI 0x241314ae2387bbbd9de0e8f2250c939e8a83d733ca492997491dcfcb1e92188ff4e2d8213a574290c1c1abfbf77e15ce1ba6f147fa1a2f4b30a90a94f4215a4f4ff49e27f41624a2fa3e9bd7711893c802c2eceffbd78c71f8f43da9a6390f08e42443c8aa2a2974fc70c523c63d043221f55f3fc7fdf5e1c3cfc4bcd90fa1f1625e18848c4bc495900427a584d83531af22901061a29c12003858ff7e2fb3c43c8780fd82471761e921f224588a866a0ad3f3fd87c2478f2086441c46a784700e727efc817a04e04472647260726800e0410c8e55f63934e447272368864da236a860da47205d7279fc0b1c9d3d0cdb486cbe32557924820bfd7543ca2d1fcf1068574142ac281e00e47efc4fb2c4011911811e81310665111807225e491fa4f13d479c9e111ca3f52e1023536240077f4be0f71384448832233421e45e0a19efa25ee6410ab39338acc2cd4c864821062231a11c03cc85b239fcbec703d0f8451f35f1095eb1c9b9505c574d15c785863f2e05e496c43d05e4ad1d03fa05f7dae081e881f0f6ac0690f38f3c77298dfa6d8f2ca7de4de90f437ac3d3e05ffc2623628ba3b07c43d8debe31ccf85904e90c1c23d94fc65ca81e5bd715c14f8a9f4404f985478878ce032e153121844c097cfcc7e6251efe6cf87814c22006f0ba78f31a8fe196a7858beceffbef83e4f9ff25efa1f87cb27e3a04a4fc85e1cfa143b13e18f23d37e81202bc446a8e76ceff7ce0f279fe51bd1b8d94ab05c122ac8b866a087457088478eb41002a21fd3f95857fdc74390461604c9c5980a829b9be849154f23a788707cbc2a490509a9c0f0039574d68faf023a7ba6f0d74d728041b4760b5e06e42526e035a0682fb60b60abb053cf71e1a2080961094760cb8480d4d8c201c065c8e779362eee2e9e13bc9dd02426473a1e8f4d81147a51a0933aaa405a9d2b9d2777472824c2683db3eba2752c2904a6c6200e860e55916400c8288851380b20964202782c82a4141888a4303840b04b211646520e5908b23088f148201c432020809090150d4870cb4dd6c16083f1cfce78cb381495a94cde2e430ff722a089849318ee6c441f1d97ba0862487d4bdf477d9df07a3da1a26f46e4f0f2983fbc8b836714c972e5c4c3e8edbbd04326440a4e3d1dece70747610189638d938720613fb90d1869194144b96243d1daee829e820a0353823807508a002c51452005025040842132844945d24930442865072802f128614f1430b03c080807350e13a8fc704cb813ae85f8bc0b917417388db2721e50679e1c3a329d13b2f3628e1be8f9d10f077898bec8ebcb99abcaedd61f10f4a09887a21534eb1f5a59c1c25c48c944c55a36a1e088b45ca472f45f665e0e2e16228e9660be7e2e1222449a0fd9702707e1e44436a1e3f)) (bKI 0x7171e8f3fcb5278f9fc8609159bc9e2f123ed93c888f4ba7bc9e341a12cfd3f7e27539e778bd5e82265e70b27034202efbe3d89c3d71607f4da889443c8dc887359b89bc8d88d8108c42b107102160f403b72f23f4f39d27b18f4cc093db8d8ccbeb0e2288be825e81a63441e9f8cb18e749e3f81f1981272284008c14cef3afc5cb2eb48f9fce7486c61d1902a6821506c265e58b12c45e412b41530a1df4fc258473a431fb3f264998153258c60a6379d7e2fd8f6e3a47400c164407413a102307433a195d0e807421a20b38e8474148674243a2181d0789044802464808a377c5d9f954335e83cdc4b2eccba71047f547d45b3e1c9b34f0541295334ecfadd1912c78d26cb0a7b35e0882008d8b22d5d7fa3dff37d7c9fa27fa7b4f3be67c4795f0fe43cc800b4be6416794f128f9d7f927e9790f13e22c50fbbebe4088343117ae7a2168224e068b95c2f8fbf063037be876874a5eb205165b8e1645b04326bec2404a434513a4379edf9a087367e2c1637aca4be10434402e8079fe11bb8dc427929ab5cbc04f16b923c1c32f9258d028a6229d3dc24f427832496b4b116e3afb7cf2169e66c365cc349d576a95282a91929e77c4bc2e07bc342b52f8756fdf47aff15b67b2396c8576d4f7a0cfce73051295a4d1d8ec8a7eafdd8bd4699ea5527ec447b6e3d1ebfc6b467190651b22758d691926c50866f994a8922318c6469fabf6311d481fe527c62255af81431689c0d8a0b95c78c42c25a4fe6667e9a90969856909225f4a3a5249124fe65109966ed37e0a03534218076e272f91fdeee1e879fbca61b420015c36b8794e4cd5085803cc64f2723d1ae9725a2bd3c5e4c7442100c2e57afab8b769cbe447cf1afc8becff3f15cdc264501975aa64fc35c4484b071104ec9e4ba3d4aa2a224d3d5f335891412a499cabc5cb3edc3f23e2f35d1bb11f4ac31904284d1ce629429813ccffc2391e3947123e5b9371fb6f8ac3189431426bdd757b7116acb8e48f5fcd745ec43d150e24209d343398a70a604d33f3086478650c48795e4bc7eafc952561c44e18a132eebabd788bb63d6675e35fef35a338c831acfd13ad472ac136284337cca5449118c632357d5f3188e838103fca4f8c44db0fecaf9aff1ad18c6818d67e89d6a395609b14219be652a2488c63191ab18abefc741c081fe527c62279a75c0402de8f1feda9c3e3f4180476cf311f6c9e4033adcceaf2b888260535f8a3efcea31ff391d84122557f7a3c7f96a70f8fd06011db3cc47db27900ceb733abc9e22091052d7e28fbf3a8e7fce9e20912abbfece3c63aa3aa09ed92413f27a4089310b89f6f1f2e00a248615bfd1e7f96a4f1f1fa0c122b299bca6047a7223879111e974f793c683425afc53efcea73cf309afd044face37))))) h (by decide+kernel)
private def bKJ:=XO d (fun i=>[JBO,JBM,JB3,JB8,JB9,JBF,JBD,JCA,JBv,JBV,JCB,JCC,JB5,JCD,JA9,JCE,JCF,JB1,JCG,JBP,JCH,JCI,JCJ,JCK].getD i JBO) (fun i=>[(uCR),(uBB),(uJq),(uOD),(uYe),(uBn),(uG4),((fun t=>jU (t%268435456) (t>>>28))),(uF0),(uLN),(uAn),(uCE),(uQt),(uV3),(uJT),(uSM),(uGz),(uTG),(uMb),(uB9),(uAY),(uT8),(uDu),(uMN),(uUu),(uM7),(uCo),(uVH),(uGT),(uBw),(uF9),(uTO),(uWa),(uPo),(uF6),(uOQ),(uLi),(uDB),(uNv),(s 4 17 28),(uMo),(uU),(s 5 14 24),(uB3),(uKq),(uY7),(uLo),(uEo),(uTY),(uJs),(uTg),(uKr),(uEd),(uL2),(uTI),(uVg),(uIF),(uYv),(uG9),(uaJ),(uYk),(s 5 15 22),(uB1),(uIj),(uZq),(uK0),(uIb),(uV4),(s 5 11 24),(uHA),(uA2),(uH3),(uEV),(uHj),(uPQ),(uCl),(uJm),(uEI),(uK1),(uOz),(s 4 14 29),(s 4 12 31),(uWs),(uEQ),(uD8),(uIl),(uEN),(uQY),(uDo),(uNy),(uBF),(uCa),(uDV),(uCO),(uBM),(uB2)].getD i (uCR)) (uCR) 8 5 7
private theorem Q4 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow K6.get 114 true) 121 true) 88 false) 125 true) 109 false) 126 true) 111 true)):False:=
 Gap74.udp (d 132 JBO (d 127 (d 128 JBM (d 157 JB3 (d 78 (d 8 (bKJ 0x372342bbfd9bd78b2f785795d52111d47d0651a0da88e8aa59dd540a44c88660a220a1272c8082e92260deb88611622fb7edccef8e2c188004178b3ad840f065d1ec88b425fea4388069720558828cd4f0861fc3a5cf8bdcfc62e375f66f1f2b1324022b0217b9d9590894493e5ed6c92d21af37a33a902fe725a250cebde7f260fcfcf05cf06200911f93439192745abe6453c911270ebea062011e7932210be57af370ff3fe07e4fdb93ad8f8fed1c6c084d2fe8724c5797dfeb811a5397f0f5392220aeaf7f737af84f5f70af95ed414acae3d066ea4bedc6d15e889fc9caf78e44d88f506f122a18f2d8182f922a09eb88d2eff91efb97df0ba5e6472da39130648008c796a12e487021063978252c87623c308b12f6ef9f78c73085c539a10704a1f84f481502fbe819297005441046a6c390fe1d2ef17b3f107e6f5d9b8f3e1e65418bd9d3335049e5ead24a90af5f89cb9ab05f9c95108372f47bf930be7e782e4bb8a1fa68721318b2cd8f64d3d2449b7e4fec18808f3c991042f1ac4be3be5ce8ebe73399227159de563812adf08827872b88f5d56f2fe66de6ebdce87d878010fb2e14acc9f56955b6140cbbcea43907e2d0211b1ca1ed177d7ec609d47d5e575e82e0ed0481825e160b4ddf4573ea09e48a2e769110173479bda2d43d37dfd0e90f763f3db53cc1a9c1c823b3399c9e7b47b28bb780687610bcf4591280fae3f6be9f11fae975f2ce698889632ba4fcb63c04844fdf0bc071a25) (d 120 (d 19 JBF JBD) (d 110 (bKJ 0x4418888110f53e7cdfe5e7e47e7676b131770a7a484c12e68eb08f1229939cb93d13c1be6112193039114c89a1f858ff7c776ecf489790861c67b8f43e850a1181428a442a0fc5f4f3edf8f321c7f3cb27a7444f8a2dd9564d581f38e9a2bf34e8b94e193dab24298443dc8e91dd684113249623218b9089310898203be38265c37cfa8cee2720874e5e5a6372710062cdc24626705eb012935729888d4dc8e942a480839010d8981fc392c09bae3092adfbfa2e917c4d1d8a91fc514669c9105f36e77524a47b0b02ce8bdb62245b8ccf9fd844e39c5fa972bdfd9340148e9aa60a8d06407b6c5329a3a760ab2f190739fa71f043d37ca8f579fd1ff86a70793c4645678bc9eb61013e5de4f190c886473fafec2acf9087e6ba218822c62124090b304a7119402048321428208b810142224310b4cf4349a441cbe3df2f391eca30ca324259a78ac78092b2e090c78617dbdfa79e279a83473e442886147993e043b1e817043b170605fcc15c163f9a7cfcb8f43f084ce3f425363182149e2ee42f28f40eb3ea9a3f0d8b7205f1a07cb207881d180a27b61c7cd81e8b9c99ca5dd0f0d8c23717870c661d8d001c4b31817372f140af0b33f9fa5e3795ef137d7cbfc7f95c372148503d0853f91ed3145b91fa3ea289664bfbf81664bfc7fc7a60d1b3fe459a7cdf1f8c853f3f8fd178af2baf15bebf7d8ff92e05bd0520a03d0c29fe479a6145dc82ff1fa8513667faff03667f9bf227f1ecc1b1b3bf23669f9bf1f8dc4f85a4087873f7fbedf37f7ecb69e7198b4fe8672983455d118260469506aae5f8b7bf38181041c6abe533139aa20e534422e07eae1b37fbfafe6da6b9c39f27d01b3fa2581f42705ca4493c5cfef087c2fc206c90fc979209f47f7c3ef53b63786f1a337a34f8a5331a748dc57ac9d8bea14ba4d32bfaf60615c6bf64c6f489c479f89f93e17611bb23b2ece13a73bb176bf8f43f21f5df03051888681fb9c6f3efd7d5bcbc9ea4a72e3f96561f9529e61a4be3841daea1cc119633af1a560e29f5889243a12e6fcf97c270382c432a426030051210b211ab49ac111bf040a2980d83ffe33e58f0ebc963e1b341595c7ea44a606f310947f3a374e76f5fb1d1cd2d2bcd60aaf091e5108a8f82f9c2158ee35) (bKJ 0x10cb687258b22248f6dfed7e1e4651b11403360a47aa217a8400e459761ea10ee5114d0d7d1d102e249be0e035322607e0630e89f443f7f5de4ef1eaceeedf2e8aa2308cc751fd27723b8d44d5b733740d0f417dbfab415a151114547890722138944a446c00a60a098646c123610223046c1428281dc442860442062003300668446c6428391b088d8c098a04e208504022214c034003b3310a1c3b27f28746540f417742e7b2c4d7315cc3182178cb909ec4002c5c7f304d445211ec93809eceb912e4cb1504ccba07bc03d71edc16904383507e2f5452fd391c4789c9147a4c0e254de006186a7807080d9e4208145341c87e22f8d457989f5d47fba78b4f09a68b1c57b1d4711a634cc205809173d6ca260cb123ee2bd9e73f88ae634c0e786a3012b727f04b1296290d5021c1cc3f624337b679b3db9ee32008d371f5042b85a85277ac2be86c0015f43c334dc2d2690086fce1f047f51ff383cdaa7f72cfa07054f5524cda888eef4d9d5aa42351f0cb3957a151b4425997b3a21bb672eb32e45f3e3e81e91a1560b3e234d9d3a20bacd2ccdd9c86249131201fab989dfa784e93fb1bf4ee3f06c26020482acc7a8704c1405de077a7a7a2e83ab190e03fab80d11431fd18a297a27082022809a91108411042f83293c827fafe47f9c9f6c9fdc9f44f04f5202820ab64b344fad24252b08b4c86dca65c4f3e44f52529fe3de09f5e6117cdc5e69d2424a488c6a0fe60ae62778d7afafdd9b1f25c3100891a12e7a3f10285f82f5ca865d78193cd975760beb05f9fab367e0c334462987e28e5a3d7dbf58bc97b5253812d363f54514506e489ea6a961c322e865f5faa09648cea6e0232ce227a3e9fd7a0d62673fe09407e43f1719ad5263e73138d2622b0b4bfc5e3369159c08717012f7e10445322787e1c8e2d43e9bb1ec933c4f0c9710a04810829244060f0682a0083c4513250a7818201eb50e082821a1283f3fdcf6e3c3a1f447c4d5a5326b82a2a784cfc0c894c0f46e9b3105092990ec3f4b8e8c79b37c5f197b313c9d85e07fa8260a0563aec201e6cfb33640a12ef0f5170e4907a8ec51ecf5681c8e24450ca52121822574533e3e03440b21b01028a6c3a0fe38b5b1a76386ec7ec48dec5ec34500857c37d03477006c29477cd70f7c57cc49089c4e98f01b87a02fb2f8413028e08705d0fe483ab8b789379b7976878e8be27454aa6234eea36f8e0d42de1821eae891e8d9164bf87d9f17c27148871bc971c80f15c030eccb29cef13de7f83848e1704d877041410d89a1f99f4ba094aff202178af096324708d724236c0a8a10da00cb09150da75c0585747d031622c1ab2d70a083deaedcbbece683d1e5251b7a66984b17c6ba2e5f3fc11d1e6e490ccefbb8762389a48b5716f126f3732f50f1d17c7c81f0562a9e3f522538e0d4d6208125341c87f1c5c0ff9fd4ce62376898de2322f998682e8d298646473762d10195bd28824430839010c8881fa9df4f1bdd7f619be2f866bba863b80c1faae7b8ae1c07021a0fe2731c0d0ec1967f01110ff2a41)))) (d 67 (bKJ 0x13091cbc16cdc8e2e24a943769ddbf37237ebca55e8c9c2232268c62a55a33e8e46c18528e610b04e861c1105ff9743241de379de365d6271d02998d274348142ca93c8a5ba5d2201086851c125e0c445302087eae8b105c22f3eb87fe5e7f9b7d3ea2350887cf0f344996a972c4072ba574f9029e3e7a3c8e4747f9745d39641451eb1c849894e8be1fc6aaf450e703d557aaf99af935f450b1ae7bc0d0890183872ff5eb9f5c5ae65f4d596840aa01a0aa8284197e16fcbc2908a68620ff7c2ed7de673e8fa36afcefca22951ce27abdf3c7fcb8af2bd9dad1013410ad75e4427dc6e9cedebf63a39a5a579ac155e31fca21151f05f3842b1dc65d0f7b6dc38c0a00f902020505359f16148a7b2835c487a441048a64390fc700ac449501a20e2a045438706a3013802dc8c7008e010fd0383c8818782620a040260086201c0e384c537be19243d46de31b7ab40e2732a72a05144ae8a67c7c06803452f0b9e78e2e09ba7de7dd1ece04f14f348e679898c0c57d18026118bd4e61985c626d7bb8a40704836ef34fc4c77e0c22eddbd33bcf17408ff63b3307c7247592abd2318488d9ecac52475bbd156f9fad3e223aedc15dd97ab70f7f1ccd3e4f6f63f6bc3ec22574e4e7ed59354d65b9f0563830c68dd0cd511837810befee5b1e4f68d9d360432b3e2c28563dd02c30be043d085ee7b6768f3edfa736f8f33dcee1e6959656893496064ff3e19cc7cb45980c05f38dea6b068044a2d6780841894e8b01fa13458dcef3fdd8c9714b92b41252fe5c1241e00d85fe731b83afc97e2404816ca142191206e04c0e26643c80841914f0c01fc3a2608821088240be92828e399934d0482e704805397e1ebc1911a181702f045aad088830917a222f48c2d2be5010383049c543d84426fd70ae9647e1fed703904e38011b98cc83113089c440a22990984e6163d06868fb1112c29bf115b75f3f0feb812600797df307ac0073dd86f90b487e7c9a4530b7329149dd81f3157c9f276f19bcf919b515e0b747671d9cd7cf5f1f08cdd1ca9dba366a7d5e11f5af7b2e862e157b6ff9f27d99fe9fe3df2bfc3f31bccbe6b152cd061f3aac7ff1300900f2b95cfdf05599940c79e4f53a19045969db83efbe666ba799024f4698f64d85d177258f5cd26ad336053e200563d294270c20a2253e2387e6977e337ae58720348fcdd651f0bb66f8e5cafdbe8ef3fe1d2e19b3e41eaad0fafd95b2b815f157cd5895880939b1586b8260559eb8ad9f993807808d84da66755608226ce2ba1fc022d32edfd5879874bd3ff14f027ea9d5bda8bc4df8b653decde2ded06246260e20c947c590379de27e147452c2987f0adf7f3f2e9e3e3f3395de4f991c6e08539a4ae3f7a384c2f028949ff3989c22330476f079a50e611398f5721cbdb37cbc870b84e226c02324d9675806f126c421482a158c2649d61d1c4d1134ce738c23f1d1b9f8a4c3c51c120830c942e05b47f1daf55e5fe97e703f02719352d481625028b344c08ea0f301cf281b3ccc2c470dcd589ab354f664060262c309d5ccfc645fde987c15fd206d0fc56acb7816f402a2ceeec457c4084f86506d9b40a69cb3a521c904a0ca45732d05502b02d01d93ee0923d0978ccbb88fcf4df817adfeaf82f9a8345a72f7b1287425e142f3688bdcbd124524a432372afad810c640ef1a87a4883911500ba1fce171285d0ef7fbbd5f6761ec7608643a2d08b7042958153846c90e42994ece892ef686d37683808f1380f9e5f3f15507863d19eddf172e7b7cea4186cb1f87c9d03a2dd23595969d291e2e00c4f47a587ab7963d7cf79a7e7401021b47c410a028f891f44e32087e0924fe0438820894f87a1fee7797b75c5cba27a1ed93747b6744a4d9d52bae70a159f82a5866b38ae35f7d3c27b7cc26a427a48e9b6e0c2f93ee3f488c8c6d068b4daeb596b9a1f844da0d5b894af97125044e31140b1060a5228f9b25080b810b803c1d080b8122948a7b10e2818c400708501fa3a9008a90a8abb96b2582965c48440a3ca60929e5b) (d 112 (bKJ 0xe4920cb7d1ad3406797e087c0f5f207c0f94ab124d820c602cf3201e25468ba966d18a36bcbf11c0abe167c28d2f0c126351e5f009e0041400386d802003818e52e0b150e08f00812615001e1259313ae488888f89050011008076c259b170bb478f2574bafbe6971f2f92fb763c4bc5e1e2c191b4cec6533562c4d25535f2c64d37c6880dd23490eb70584a2a546898f4cd4cd9849c94f8da1fd1862b8483cffa1475c27f5b3f059f81cfd8b1fc167c084fcd09ce03e2b1f0c1f98dd8684e183f01ef96c7c763e01270c1f9ec7c003e9f85198afc1f1005f700b38199fc58f8e0fdc1cc453e4787ec412fdaef965f8bf4e654f5e1de3ba3cb28065387a8d4c3ba0cbd562ca73751e538b0653e288a3a70b14744b0fa9d0930a9d1883f8bff5a1d739fd69f829f80f3fe2c7f053e04e7e739d058fc4b1f899f36ce1ce70997f0dfe1bbe828e133e72c7e458fe3ed0cd0fc0638408b780a7026bfc33ee0e5a29d2183f88090aa7b3be0fa93f072a4b0f32a0484645c044c5ced9f2281605e18fb81468a643e0fdb8712a2456005862b04ac20630560a60a11889860a105423a1158c983958456084c2136838826080a21601f012c4078698604c232d0eb466224824690606c111b0a00452341c845810288990e0ae7fb4b5ceeebdb18e4c730410a310b9cd411a0802a087092120589020b9df1162b7ea3381a82a78e7e083229b1583f6ba7b1fcf13dbd384ed44481a4659b953562490a518647f24cc424877eb0cf27710677a2105b430aeddf9fc0f27b5937a26914d22d8d766cff0c66043fa098449676ddc389bc0c7db79b7b7ce1e207d134d94c1d6578fa329c3d27d3cb8320ccf2b4232082253c2007f243bad6f8e979e279a24f9332439921cc0f1aeab7c158c0ca044bea8232195d63051229d1183f0b2b94eaf0ebf7f4ebe57d8b92202e7e5e8e64c5ca380730e85e8b94722f4bc2395b2af4ad3d0c5fd176d6ce8e8ac8982bcae42006a80680fc5eaefd7cfd38f23da27c2c346475ed15a317e95665d957076459d5279f07ea799dda496c41846a80500fd5c7f57e5f3fa71f23ed933577d11da0474c57c0dc6ac57cb5e0c789126f607f5818bfafa64f2225ccffab9f5f3f4fc799226adb4a65c5222bc642a6caf25581162041bf81fa409fd7a24f0222cbedc78090497f3b7c2ffc2ed576cbfe0de2a3e5463f541dfd10665a09064e5c186b7f3bf822072e3fbf83b88ebb47a1c133c0b817e0bde8f7f3cb9dc6f95e48f5795be56787f3f59078c710bfa69165946b3be5b3f2ef94323932e1bc9eae890f23ed168fe3e67f97c4e52439bd2e720795c063b17a2cde271fbc9ec738a38384cce73b8912399f4ba094aff202178af096324768d724236c0a8a10da00c458a122a1b4eb89747d031622c1ab2d70a083deaedcbbece683d1e5251f7a66984b17c64968b97cff2d1e6e490ccefbb87623927e7fc37f9bf9be1f14f94c7f19ee8a79f929cc6042a9c36bf8ff706cd2148f70dcfe5828cb619b67fcce908b11f8905f1df973d1e9f9e992396380b9e58ff48653a19268f9e6784318de4824adbb7ef2fd79bb89ea46ead0a456ad0a6ee806d8b1f98573546e961c03eae890e47da53df99fe5f4a21cde973a05cae031d8dd166f138fde4f639c51cccce73b88317e8a19029258960604c1451ae3308891112215c0115121615ce608cc0c0384db177085138bd2f68fac0e47411e7246908a1784b22c5ef158f0ec7f05cf3c39b82453d7b8faf872f9f17db8b92828fad5caca4a51c513dd239fb85f1fc243bb8bac54041431a3b87a3b3e114e1fdebb8fbf66fcf5e4c8dd395987d8233b1f709d738514cc29308d1987d99e10f5ff126f5fa27e3f783e3c1c455d842b82291f12efc0b9aa31dcac1451c71af8a8828d14d0861fb10bebc8f8eb87b8d0464b9985531706cb3f82dcc878ba0fb332d9c43585c6f5cd3f8fe3d7979973bb0466e3ee1cb9c30a6615234661ee67843583c4d3619bebfe07f735b781f89f9babc4e9709783150085397f0249f93d1f7068202878920e4f0797c20e4453a2907e6f5f703f9fbf0f0f8cc46776186c04cb3b82c781413adfa981448dcc96570397022140e4d) (bKJ 0xb612072a818afbdf67c0f07c59b7a2e915d22e8cb24e26cff30130010fe82650251e36d5c1441446a80480fccfbdf67c0f07c5a37a3f1f48ce0b59271467f9aa087f417284478e3574c3bb3c0daef3dba7139342b91f524d02a62890287813ca92ac7d25a062820dfa1415a1ebff246ae7de74cfdf19315a4d3955382092b0ed310b9293f821405c6af60f0e2c70e312fefbfa781e8a0d1c297221443122cc9f16c7a05c506846b81448a5c370fd68ff73db8e0e4c473298f5587a72e0b09d33f5225303d138a3d36620a125321e07e7babf4b7f0cccfc3f26e47e7ccbd0e5093c1235b85f213cb9ff5e4c99bb8db85f00393a07cbb33227d7e6eaf4bbece03c1f2d1b1e472351ac176d39f8e2238a1cd05cc2679d5e60a135362087e1c7849106bdbe4be0654aba05e0bd1556182c114300712b2b341ec5664b1f50310002813e4381888a704c0fc4955682fdf7e9c0e8542f368c6b2784414cf78ac780b10280dfc173ceae620bd5b4b3ece19c7132470b343dae5828a8d14c4c9a3ed347236510cce9d8775b917573a5cfcccbe2e27c4f934c8e73394c3c05b900a47b0d9488d2298fcea7474c6d32604c7e6699d841894e0b01faf56dcb7d99a1e1e4d291e5f1edc9ad8bcf9a5626baf9fd68e69b523337dd87a9bcfdeff7b787a195dc695d0c4c008cb818c8687ee577073f9848983b67a3b87957bc221829f991e3f10d552c1047c23f11b222e3a5644857a12800caa9476444fe39476547f72218038100ba0cfb3a22ee2dd4e34e9f6479fcd64f09eda0931b4d124c218cc52c4d6691148fe60919b351f00695333a4ee242be4fdeff1fc7c1f8db9f4e5c79172c01322e1af1ff4428f873fb026583b67e67422053e25)))))) (bKJ 0xb97039e4e57278d8eccc291e2a41a746a0982244279c9ed268904fc1a4f73bba98402676d12a7fe2265eeae27c504990fc9c93b43954093e413271c20a4924f929142927a7be541313772bf102ff6e0d79b9dc7ff1982c44043d28c1e7f43888492362357a5c9ef278acae4f77b3a9c4424f775f8957b97fcdf3d63f24e7d81723c77d4c849322b0d99531e446ad54be4f925245795f27aff25c65aa4116260ddf5f8af77ce97016085d6ef9fb38bc59d99889f2989f09d390988b989d8aa910ea10fd3f6c7e2b7f124025d1112e7b2dc4fef8bcdcaef01fccc0572a02188bbe62fe508d22e275fa15e9ff278dd1e2f55bd9d5e0f01097eeebf14adf1fb1d1f8ff97cbe5f93c09f419bed7991e8e4b87c465bd0af4fbca11a0482344d53fc8e3f5c0d00c51f6fabc8116ad71213))) h (by decide+kernel)
private def bKK:=XO d (fun i=>[JB3,JBK,JCD,JBO,JCL,JCM,JBD,JBn,JBP,JBM,JBp,JCN,JCO,JCP,JBV,JCQ,JCR,JCS,JBF,JBk,JCF,JB7,JCT].getD i JB3) (fun i=>[(uPo),(uD7),(uVH),((fun t=>jU (t%268435456) (t>>>28))),(s 5 9 21),(uBj),(uLQ),(uLh),(uGs),(uE6),(uBn),(uGB),(uIc),(uDu),(uQe),(uYk),(uIb),(uRa),(uYX),(uN1),(uBE),(uOS),(uHV),(uAn),(uIF),(uU),(uEk),(uB1),(uDP),(uOm),(uH7),(uSn),(uPJ),(uOn),(uGK),(uTg),(uBM),(uO3),(s 5 9 24),(uJo),(uN6),(uA1),(uWs),(uBD),(uC2),(uDB),(uOd),(uHm),(uIj),(uF0),(uCE),(uLM),(uGu),(uCj),(uEI),(uMu),(uC1),(uNv),(uHf),(uZz),(uLT),(uDv),(uSe),(uNU),(uPr),(uFE),(uWl),(uCL),(uGz),(uPg),(uH3),(uQN),(uMt),(uRO),(uXV),(uN7),(uNd),(uLU),(uDU),(uVR),(uQX),(uYi),(uGq),(uOD),(uNj),(uaJ),(s 5 15 19),(uG2),(uMc),(uFU),(uO7),(uCo),(uTI),(uFj),(s 5 11 18),(s 5 11 19),(uIh),(uY8),(uD4),(uZi),(uHD),(uGF),(uD0),(uLy),(uIx),(uRt),(uSR),(uEV),(uMn),(uPM),(ubC),(uGg),(s 5 13 25),(uWa),(uVr),(uS6),(s 6 7 5)].getD i (uPo)) (uPo) 8 5 7
private theorem Q6 {c:Context} (h:known c (follow (follow (follow (follow (follow K6.get 114 true) 121 true) 88 false) 125 true) 109 true)):False:=
 Gap74.udp (d 157 JB3 (d 126 JBK (d 20 (d 154 JCD (d 92 (bKK 0x2d85cc439ff9cade11c7a38827576250601e9483028e554124ee2a2468e6ff17406b00521e74853120af862b9aede19f4f1a1eb1f6f1ede349d676727a2642d3d012f5b47dad89ed3da342e59c7ecb4654c4a2bc6b791e1ef3f87e027ca52c2790ca498ea48973c0805d6a134c1044a683907eb7c3855831e0079d18b08888582c52890e180b53a83166abf041848a643a07dfc4eef8bcae573c3f3fc0f4899f3d0045287405c4757d0af4f7c8f15d0f13d51779a9e0780425fb5d7e2894f0c920cadfaf3f4f0fc05e9672d99aacba89c9da51fce3e7ec4c0ec48b36ce98744fb10bdb7d338f38273b220fa1139453bab182c18d94c2825d5cefd275d3f7dec27e64fc13a678678539538190538e7817a9f3c53d1f2612be89c1501bc247d93a9e2811f1a5a2efedf1fa71ec7848eec7186d696290457a4e547e5afc684515fa1d38703791d5e6cafaf9f8f5f0c17b5e05ac78b92e50b8245a9a9fa6f3e5d178f4d4a816479bf90d38380d4d0a00fddfce6dfa678f3c4128f387b24d550abc7e47db4facaeaf4d148b7ae870439d6e431fcf6f7b3f4e6701068c388122e8a186a3c81002bcfc2150fef0883113e9aba39f1e5eb09f278f00fabb3333f0f415afa1a9a99dcd4d6d6a0063e19cdcd4c441de0c5ca745dbf06eac5d603d11317d0bc62420ba4732f7e99d290689fbe1b8dfcd4c3df20ba1b5e5d7aef3c7c11d47eb9c72466902cc182e6fa5e21b0ce67a7f19fa7e764e939c426934352c141f0929294527c94b399d3c80661065be1f8be2632542c10d6efe9f3c03c7e9c00ff2105cc54818420527a7a0242dfc21a10cc573addfe7f873e04f8fd9d023fe4102f30ac88e1444493d3e90242efe083610f04f6b77f4f9e01e3f4e007f9082e62a40c310213d3d01216fe13e10cc475a46a108f8444904845410606817210204c427108ae4011d1a281687e3610ae860ecff3b5fcfdf2ff7c767d81c0495dd3b00e34bb74670955d49c9ee93a9f8d0e17c756f88e1b9fb77e5fc79f07d1fac7fccbc265d05e9c9fca8e1c44493cfd66bf3f087217c7e222482411a8876481907012522624844150ad0415c5085e138d84431e1247569b78d79e5cb07876f3542b5547d3ba8d9f1c0da375305092970d41f8d0e574e3f9f9f81cf8128d1d8f34cd25c907d2e4933bb268f8ac08919f7538780bab9d9fe769bcfdf33f67d81c0495dd3b10f1384e19c252389d4609ee93a9f2fe1c1d85c3ab7c4903cefee6df4ce3ce0155c3e64da88dc8c513aa7a94a9a6150de943201c4c64a911a47) (d 90 (d 135 (bKK 0x26780424d1c725fb11ed9ec6652b75322d65f2b2719d854c56e14d6c27706730c6880e0dd4e3f61072229912c1f703f96aba40c40b2f673e1df6f3c1f0473c8e492325042781d04123947449a94757832023e251c4688284d500920fbbc3e1efe603c0f410a8e1830e14102a8165040280b8b6ea40e8010d205828914e8840fb7665fbe773fb327cf1e1f64f67c8ae7ccbab042e677ebcc182717d47cfb830a2c04e48d8af2e0849094f0aa0ffbf0e47e21f4611a11a7d0f48036c141194602e591a0712c909441dd4251887af7af9048489186538a0afc6a658734fed57dc3dbb29de0c3830e8418800ece89d25476c1571145809634e928891376527ef01600aef7e29aae9e66bd5c878466fb1fa1b4f09e794a191cd7960ed70bb2181405191579f35e8d7e86dac5139fc50263403d023660f4e2fa9eb66201a7bf66ebdb970b936466da3e86d484e43e09eaa10a1e92d05aa057d1a43951c6bbf3376f6e6e1b937234f7490b809996b0de64677ab44afb071587c90e43c3e4fcc377983cde079b646ef1787cc0f23c4e2455c6078019131063ca78ac4c0604c919a74658f089b3e2ae5c04564bd1f8d86a01088a21d0286e320e024422225a4844150ad041611d284364ddfcb600ae84469b920cccd1fa8810ecf310dd9a1b330c964a6b123888cf1e789a200221ec84e23b89446e47d3667f451919a6c67d31612fb99f9e9e67b817f7dae0b1588830390e0fd6326299109443c862854b3bac96df573bb9fc6da4a713927145c7c12d1447440ffb1728f0510280a80971134380db38713804b1322387381383174563921a70212d6d4f15d1f5b448b4e99eb49d7a4ebcdfae194b7b7c19c0fd642d30a128851405e060294ad3893b4eaa426be40d73a0d1c207aa7ad39569c62c63163238b4c984df82d359d780e9ee7e4ed3cbc58c445a6a7c9607d11201118bf3cfd4fc8cc46dbafdf9c14e77c7a7c138078f85d088e93cf0a5e09f30f2f0de715ae794bc54bc4c78149c25088ff97ee9a7c789c89c62cf93cf464814b815386a49111120fb102c2fd7d4c7e17f9be1e0f299fc2e14f2b1af8593c0e464b15c5c172b1cfeec0e64f861319c20e4453a2803e3fa7eb9ff1cce1e07c69803f489de4266c8e8010dc0d932365317e09e49286d04001f09c45d939210325462b03e27d3dc9d86e8ee06f67b58f03230031ad23971f62790002239b4fb939fc5e748c80d804fbd4e2622ef931009c882081721ce770f8a6081261c1083ed1e674a4a8929de077f4a705c498040801495e909464225791f94bcc522a58988bf149493235e3380d1628e9e2ca1fda5392f823b717f0a7c1d8c9826008aa6844fc5b0041cf582f8a686381a966ba68a6b09898bd098c20873c02984fe9e2fa0e3589200b17ceffef0fde707a221cc4e4872011c509e5914d4a79e1780d8f1c4688204d100800fff9f7e7c3fbf1cb93e5d66184cab0045cca129c97699042769c14a0471194e087e7fc902cfcbffebc2fd1f585a18109b2828f3419828a955249e4aa502a906f9fa3b5340adc8e444ca20c434422883e7fcd7ffcef077e77f761da56070d6ce83a24aeb0eb0747b2b349c9e72ba4733fa4e357d9ff1d85266bf25639cbe2d9eea64fa7691e13fb3a54c118231ba120f28650f262040924a0414f94528520a427507bcd01c4fca5e904503bd2c71fb2b4ce6332b9f44c6f11927998743e8d29865c635a20356fa8f9841888a5c3e07e18249f2767bede558335e2a462a5381128b5302689e48b147d1a35be1b1cede725f97b3bf6f6bc38bf7c9856667e4091a686d3d931428997efde0489e7a10f4df5b38086464550822100ac48221291cb683428fc2235dfc4629e3890612b90dd20919edc41913841011404d4b45f050c7802ba10167d8fda27f5f3e9875e3c1a07889101c43f4fc10806122920bc1f64bf97e5b3967cb9933982a1867162832516a65c2e4f757273753e15d88ee5f0fcbf1a20c894010720a29392970bc0b96e9736cbd6fcd005c4853733f95797c1448c302207d0992a5d) (bKK 0x41cbf86af47efd9c78cf01364e6cff93d24714ae7dea18bcfc42d6bdc0d6184f5f217cfdcbebc2769c217e4f993c124f1f252328f34403071679f221caceb66e0706ae44f37ccf869901f04e2261436cfd93944b24ed397080a670c2b643869d0c2f5f9df8f0391c4779c21250e8f08932f78a1ade01c409857e4208145341d83f361277edf5f67bf15f2bda81a18fecd4a2cdadd19d832798f19bed6ca8520a3797d416de8859baa5b051459f7e9f033f4f2f18fa9e53aa2dc8d26a8521b9c0e5321ab09eb1f49c9353eda4ef938e14238102acda89779083129d1701f4307175f00fd8fe60409f381c4912601487382022120f23ec8500cd8041848a6c3c07e1016bf5ec9fc79f07d1f4f4ef8b24f13c7e3a01fbf2178173c7add81f5d9abf40837110597775e93f1f81e8f4f7de293f1f9582e03fac8b8167156e82e8656b413d10e98f1b08574da41268523a7f37bf2ef8bc7b99d96ec95d8233b1fb5654aa51b8fb992214f8766dbcb52880c3cf26d5cdabfb15e3f18569593d0f60eda6a6c38029a326d9278741ca9b7140fa979edc8380d4c89a0f8bdc6f9dbf97d1f3646d9266c0549d8fb4ce394d82899b2978864bfe67bf46d574b5a5ad9e0d8f94cc5e00a63f60e824de3ce6e5452d2b6faf1237951b9a5b4890bbbe9f99c8fe8ff599fe2f908f1f0dc471b40708c6467cff17c3a0d92f09fdc6038460382a6ba5ea089eb7eafd25f1fbc595a711d4dbca16e9c845bb73727a928eadc8d5e7e886cb38d6227)) (d 19 JCM (d 141 (d 127 (d 91 (d 134 JCO (d 87 (uEI 0x33faf9fa7cf0022ba698459a535c22925134f4912492ffa00a85be49) (uD7 0x767f9db5f3f7ccfd9f6070125774ec074cf174e70949d2750927ba4ea7d37870761e8eadf))) (d 128 JBM (d 87 (bKK 0x8619fedabe9cccc0008ae2728c341056105442804f12114143fa7c00a0a6fa087a5fb72110eb5e73f7d36c1d1c8a479ae45a88f6313e513db880bcf390ba078e5ed4fdac4cd0e9941912e4c403e9b0a628c26b02acbe11039dd38fc0828d14c07e0fa1838f640100b17f9ebff978afce5e0fd1f974a27f7e27e9e6349a27f1e8e7efe5d7c8bcfab9d8abcfa0406f143ec7f5fd393b788390d120c40f902f8eff0f40fc58f0207220714025704040aca70e1401244a2038bb8983c39486e75bf1372c380b030ed3bf97702000e5c1dd08055bf23758e2ffa1030bf7dedeba5ca2fd10509b2598832a47f408d17df4ba0a2823c1495f8707c87afbc93fdefe76f64c42b9022852147c9fac90dabe4caf1efe017901d908afe4c3a7bff13f27c2ec236e4765d9c276dd8bb8b87a1f90faef81828c443207f7bb13dde3edeeae4475ff247cf413313f8619fc7feaa5454925236afa328d91dcf91f2d444979c6c70cf4e4f85c679c2327e5e88e0a93f58e51af12f2928e5f6f9a590cbcfcbe7c3d77e10c4900402cbe77df7c7ef3a3e21cc4e472008e284f2c8a6a5393bf00160363c711a208134422083e7ecc7af3f2c7c3cda265dcc448f109045c1b452745f59084f938107408e2349c20c2253c2403e5f1df1ef1965fc53d01cf04b47a40a823c0894b802a2163af240312b9dbef2f5998129c9caa9975265e2f43c087809497e07634da647e14874e78fdbe7cbb26672044fa3e8e93f591fb4be4caf1e7f00b5763e29fc986ee3a91bdd89e9c5f278fb7bab9e93fcfc91f243c62627f0c53faa951524948db1e8ca2a4773e47cb51135bf1a29) (bKK 0x412410e7035844b9bd283cccd3f7c8cc6fc79f0f74e1caec4c41a7508c7cced6a969987bbceb50e69f28bd5ccc0fcb67c32c5c9a3229750d9501a9279188b0b2f2eb044c00404089b2f2e11125f08398b430cf07f3e5c67805fc71931c7fa3f2c7479780e23f697c42da5d0c1c2df91042ce134c420838b6bd64b836e07e8f0b2fe67f199f7fcd7cf3eafc7b975e4fc9a3f1c981f3f40bb8f2e5db9fbe67c19736e5cfe0406dc89b439de67e34fbfcd383d1f59b3f3a3699b54ac16987d5a17c0f72b73efa4b890de5d5c27488d3fc2a3b33f567f2dfc2f7cb99d9f323660d582464f63f6ac94a52edc3d41810a0c9d9bf4b2941c84a744e07ce674f47373bf1c1cce9e0bc1813a3720493acd073c841f2312f7e6be9f65626f5e8482af9e6e44d9dd4f66bf931dcddcdd5c10ebef70d74bf560484b4773770f344d9ae5c3d485f3e2fa7bab9e1e27dc08fc9b79f84599bdbfab0fb7a7fe29e053d53ab7b51789bf16e27bc3bc2f91bdc1c88c4c3da8f8b006f3ef4fc28e8a545007c6c22383b4efffc610049d6a9eb3b1567a7e081451e1203f0c68c22ed8c5913ac89d644e09058e697dca11738b860008a57ae88e3678c8eb1d18344cc2d1737d74aba5f0998cced90b840114fcc95871ba71c66770133f7650c7e0d983660d994e326767177883788378f1e4106a41a80889cf33d5c8ae137ba42e941a4b390c89f3cd4f33e38f8e1f4a6665e10e50cf99beae97e3886ac9501100fc488a3cd1e9a3cea387b97b7d770aee79e845400fa301a9cdc4c31d6ce37ec023df08b856953f372e6e372c6e5b2d34764f57d1e0466e7e618f2f72c43d66a707d07d88deef3c89d3d73326174b8f4a0626b5a7181f5428ad3a08f552493be2e8334f92c91025f0b0417c7c3dfb87384c287083840016048242a282943e702d0029b4020c841048a783f07cbd9bfddf0f4f3f899ee5258f51628f34909c17d67574a6271b48c40de41444a744107c7eccff7e39e3ec4cbac9343caa0a2e64492722ed32084f24f848c91927041864a704307f47e1174de8ae0f4fda60a63d01141de51bf1de130f2d0328011741bf1369fef16f52723a78b738ea8917b987d3c5b95c68f931004c132208218c3b39dc3e2982049878480fc30ecfe71ba7e7df33ec3fb07024add299b04cf3d8754e255da74edd4ea7a272670ec0b7751b4d4c4d93d10dc11410b043fedd731c99edfb96e268ffd36c526976bf09813f11e132fa248ab6048da31aa24f0c0f534102510ad926915449168c45f91dbedd7b72dedefd3f2e5ff14ebcbc081d17872323a92af82f3e2bdfcc3d5c1c9b07f93a5552565e44f8fccfdbbbdce4af6ffcbf13c7e976f8b64ff4f8640df91f1f97e328d5f04397d1e9827e9e0d931806cd946b197c588dc4505892e0b4c82084d0ea798de3078500edeb5906e09980984e1b0a62df8980e8bc392c06f36fc54f445c9e8bab7e56b8c5ea8b9a0e6827a3830541853ec603a3a2e48bb45e23ec5ef37e6d7f66f4ed3840b2b2fb358d818bf8ab6024ece6fd5fd5d501c9fa78ab93b3f22244e7e67a970e3c797d96dc8e1702c02a4cd89b3ef5a344c2d1d1353797e7cfd3edd1d57263f26810a685a179beba6100253e3083fbfdde87bfdff43a3e9f84f0263fd62999fe30593f24cd2b0ffaa23918d17f5fe5fcfe1c9bfa8c3f8c11fc1234bfcbe2f43e2be197e3df3fb7c5d2e67b97c3df58830c7c4df3f92b4bbe60237d3fb0394bcb8a9e0f8fbe9e2642e7dbbc79f5ece73597a6412a3e01a1e4cd253524217bf3e5c479f52c21c39e34768b97868ece4d8d9ec0c572d4345a492b23c22f07d1b2fa668ed2697ce70f922c4cf4848b96ab54e29c1e49)))) JCS) (bKK 0x3c1fdb3fdcdeffefa8fe367b0314c7ecd3c08d3e2d0b9251a827a7b49adf1f9fef685031897be2441f007019fe7e1e0fee0cd210a66488440791628972257ac1a04d93a7828914b8720fbbfbd9de1ede707a02a3c62ce4907a5914ef2afe609e8d385f53a53209)))))) (d 19 (d 87 (bKK 0x27210fe9ac44301843574c4ee704a7e344a1516496284cce991166d9021109f3d2416bec983cfec8646641806c6c4c07db81cff7bedfcb8923904755913804895020d18fdb7c87121d9ad12670d2cf8577bd9edc32685afc8679e81b83a19142876fc81d8e2578f6f1b2087c762a775c988363ad85bbf6abdbcba2e593d0e26049ad05d34a67a206a8107f40b4900d50f4c3a39f7bfd5f6f3d1e627a785441641aa20733e20ca087f41b202d807f8c3663cfe0f9616596a053c18e9886ae006a5410c1440a3c2907db8b8ffde7ece5e07d0f964f2734fa311766e0750fc29c7fd0082a34fec0ccb1f94b81106bf57ddf6783e3d49cd40fc3d49c9a6b598cf27087e84d4126e530c8871ec622850e8745048a200211b0110102295ec01ec71408761c9048801101e2281a748a14122b7704839677e12f189a1b46b2c8989242ab85a0a42706625a99542de9d0439c0c46a8e9c1c82a644807d704d95f0ffb5e0791c100145184e3414c05045c1181627521b8e169ea1a8d5ec62c82a7c27e24d5fbbbdb5cb928eaa3d12db8520d056dca66b741068acda44e0a3152a1b03f20559efdbc69619b0085e62bb1014b0212b499ca0104f5f1a50004291c8347810f997802e0b33deffc79bb8713602585cc987a926f552b130ea4c73323fa743dbb303e247f93c1884a6c4a07f737af6d72e5a36d92e8edb8520d056dca66b980d159b489c1462a543707d28d9225) (bKK 0x25ce04e2d9711c17bb5f7ee27636e0bc2f26a1f63f688cd9daa9141c3b56a8d15979f47544812c67cee3d11239f8548188160817678f57697771c391c8612455a062242e8011cc15a554a8e38fc060222244f623a1209a8893cbc78be9a5efc383a212169a000a009485b191acb8738000103020e33400800330830d14f08e0ff6cdeae96f1e3d124954b2cd240554592083c682f42b8f3c011740c1b910b828854e0880fa9f3be2b9fe7aede1782f1a24d491ac50a228c06054eb1b232241492ef0bd0880b032084309a34bd208a5c78edeae8d3f1c23a1113d83b10136e8350a690824440f12e47dd11152675230c7f0c619bb731c7e204891ed046f29538bca7d527c63d9a71e9c1327422b66151e1c173313a5d703d3a9d9a78e4d38941b1cda7084f070129812c1f43070bafc71b3bdbc0d24851d68cc2048c065668de5f167ef8f3a78c80df3c122ddc1406a6c4607d6bec7333f9f81948897d2b10e24a0c6c60bf1f4b1ff85a1dc9e6202bf782259dc4117de1543088c501a8005046410a5a38c8806624700a052031a3140a810f0ea112848a04442c0650000cc51e1e4c6939205c56afed7beb7cee2e5fb7f156756054470e4c5d5e01aac0544afd30815fb9519533caa1d7bc1f995a7a8150e189a5e95538c3bfc71b83e56764cbdbf2387c70457f328ada8d912d47321ca023e398e671d0d071191ab044a529b9b8e06278abbb8b3f8cdbe9c3e9c148a63b42cd0207c28621f191f04a4ed0552028c8e263b622343efa5f43d67cbd38b94a2cf0b2778bdb7c95c2d8209c854324026c4fcbfdceb4f84c7301093538830cc09184a90a58943c9ea57348081d87264a9e21ececcf7d3cfd3e78002ce18fd39079c45a48fa4ee8a3fc735fb408b817be1c88f2c4337988061597e1f3e5f1c5c6eaf1fa0af963b2cceb3407cf84c27dcae19129641672cbec16170261f112b5f7edcfa71c8ec452f10413c0e4b33ce8f3e80f4f80ff30b3572757947efea3f9f4ab851f951fba32a32312cd1784dd4dd2a314b582319dd52acb3992d3de05e09ef5f451f428f08c74a45c559a71a74f0e10e8882209e34222220822602e5b8187f973f16766e3f5524f636533a9a879f9393ecf048bc0bf297dc5cbc243c43d2fe40163bb38ffbe1e3c7c7ee4578064f63704f264631a26405085720ae6a02a07f323116852ba0204511113f4777b671dff7c35c077c877cffb88002b9a3925d8e0c125cbb230480e091246cbd215cc9b5f46d96eec9d91fd295cd1b1fb6318f3f3ffb9029c78760008e2ef9121f8f02842b16244fddc7c35f830cb37900f33dff7cf83330042f3f43835071b2b0213fac963f1401a3455f869600364762fa0a20089197a677ffb99980078f07b0809820b488f91910d3c47e22c3f81833fd35021f866f88193d9ab26409c854327b7df7eb5e09cd3845c19d64e8449d2309a1348c648060e166d17010a4c43cc7dbc33eddfe07f2e7f07f27f7e5e428c6e47f127811a741eb392e7889317dfedc7c08e5c12787abec0cbe22962ec40b46ceff7ee38f1fb4820fb702500934467695021c8b0239911c08020168874fbf6ceff7ce0f279fe8a90cfc7849505ac42985d1410e8ae111a238400a887587df1ff7df870f3f232b330313000b2b63260e4f4b09030936697e086b83d19399dffdd9b001c6871f93482658f2244f1e4511482ccfeb5043e2a5c005221e09e2799b4809103744088ec80408a56408009612d49c509d31207261a5fe4f3369012206e890c80408a56408009612d49c509d312072618def007019f55f2f2f82fc58bf3643c589bc99cb152c3e33cca63f8cd5f561172a02b8fe84f8414d8b0940fc327cbafe1f7cbafd1fb34785f85e2952322b63fe543caa9ed71ca046ced5b5c9c259615fbc48bbe40de6faa3da9f24f527b79a1e04f013809dc82feaf123c47e24d87f8bdca71f137d3c2ef0f0f9c833f13ae737ea3f3feddecbf04f24f3fb0fdec4f6f2479f89861de4f3bdc48e91f1e2ef0f178fec9f122df66b7b4ff7fbcef1846827c0a227f18228fc77b13e5c12c4d5b14ce295a3f9c6712c53fdbc8e52c5adf14ad74a5d)) (s 6 7 5 0x5681ca053))))) h (by decide+kernel)
private def bKL:=XO d (fun i=>[JA9,JBK,JB3,JBP,JCU,JBO,JCG,JCQ,JCP,JBD,JCA,JCV,JCX,JCY,JBT,JCZ,JCa,JB4,JCJ,JCK,JCL,JCO,JBR,JCb,JCc,JCW,JCd,JCe,JCf,JBV,JCg,JCh,JBn,JCS].getD i JA9) (fun i=>[(uBR),(uJN),((fun t=>jU (t%268435456) (t>>>28))),(uE8),(uQb),(uXR),(uSk),(uHn),(uZk),(uWn),(uWm),(uSJ),(uJo),(uaI),(uC2),(ua9),(uMO),(uF6),(uIh),(uD2),(uIj),(uDC),(uVX),(uCE),(uO3),(uBs),(uBY),(uEn),(uBU),(uR4),(uFj),(uL9),(uHB),(uIl),(uHb),(uWq),(uSo),(uPV),(s 4 10 28),(uOS),(uEZ),(uY8),(uP9),(uGr),(uGs),(s 6 11 8),(uI0),(uPn),(uMV),(uMM),(uJy),(uDB),(uZ1),(uFd),(uFw),(uB3),(uBt),(uLL),(uUF),(uDw),(uPL),(uLh),(uLE),(uYg),(uVU),(uRO),(s 4 13 28),(uTg),(uXO),(uA1),(uMN),(uLM),(uEI),(uM2),(uCa),(uFT),(uNy),(uXn),(uHV),(uL4),(uQF),(uUE),(uAH),(uJE),(uC3),(uXP),(uMr),(uQL),(uD0),(uCK),(uBn),(uEo),(uIp),(uTI),(uCg),(uEE),(uC7),(uGD),(uTn),(uM8),(uIT),(uLa),(uMx),(uD3),(uBD),(uPM),(uUX),(uPY),(s 5 10 21),(uN6),(uFE),(uWV),(uAn),(uWs),(uB1),(uEU),(uMh),(uQp),(uOm),(uJw),(uOE),(uNv),(uF0),(uHO),(uOz),(uNu),(uPE),(uHA),(uKr),(uK9),(uIb),(uVg),(uIs),(uA2),(uCl),(uFD)].getD i (uBR)) (uBR) 8 6 8
private theorem Q7 {c:Context} (h:known c (follow (follow (follow (follow K6.get 114 true) 121 true) 88 true) 18 false)):False:=
 Gap74.udp (d 109 (d 8 (bKL 0x267e2e1fdfe0f0c78d0e5408f36244274a2022461073eb9c7cbc005122188b7874e9c04286902b8390c80378b3d77a28f2e7c1f11cbeef16707851c7a82bb21fb84e19dc54222b923626209ecab25eada42e8030e9e77a424e4a705e02f0fcd6f8d63f5f8dafb5c2dd2ddf04dda6b37938cde16558455a963759fb55a566eafbeb2749979d6cd622a0af111d6e1bd771f7ecf79ebc997b91a930fb049c9ec7dc59738514cd18468cc3eccf087a29d89080b17ebcc8fe3e7c79797e45c8fea561d007f620ae162e2eb73372399d901033887c27c775f223f1fce1c5d7c2d05d4d85203d082b050b095bc8c208e8824843812e2ab63f5f14f3c31e84440a44480a28b84c55d0214225f90bb06ae0105122970e80bc208bd74d4fcbc65f8f13f27d3ce533389b41f7869347b0ba307c6338fcea729ada64828f67399a6420c4a6c5502e2b00d5facbc2f67de2c2d48208ea6de392dd3908bd6e684f5251d67902bcfd10ec1f888ccdfa3eafc71364863ec3cb9b2eb0d029c7b376992281be4fbbe0de72287623e38dc19844285eff0fc7e3ae6ec3c95b0112763ed338e4b2482484d1d43c43110fa680d30f519dc4e410e9c85a66e4e200b73709059c11616f11a97247e020c44530210171516bb73287dff3303236414ae838a134898046267a0540546b7e8c90909160020b387a8111c3f8486ce9fd08874291f597fc13b4ecc7f21269580c1251242927792953a730641010f7c360eedc6afb438eb765c0b12c3b10c3b314f016c47104a71a3c94450b5974887567da10fc378d5f4ef85f1ec5ab26f193736a3e431bce845dc3d1d3aa53ab641e579f487619c34560d19fc6f50cb7832114309004245088507add27e1305f874d9b888117febd03f579997bbe2af2aed45e6a9fb1541e5390a2aeb05d4232ae355a16ea043860a82f68caf143fa08a815c2cb7d7947e4f332f5fc49e49d90bc931f307c6a43318c2a8934642205c9323249a49db90560c12058d1c2081721103649a3004f11ebc8fef2cbd78de6eb17e87c079a6305c2ad231422fa1ce995b61608307e8c408b893c912423e7d74d1ec63fdc635e5e6fdbe9bafa13e111b8f530b66f476e8e86a1536dc10b63186e2ea327869a840094d0ae05e410a47d65ff04e8c3ccc7f212696c125124292779294399f8c080904043df0e41fc01c09dcaf2b8e5d7997af0b85c79120f166f1f2311638543e453eb22edc07813f9c7a2083722f7095b71abc3f263fe61fb71333fa320c3d3e8c3cd9b2b30f30a36030dc50f2d74e6d1b224abcc3d51f26656125be6124279c61d1a81788ee26ab7f7939938d8acee331f93c260011791b9c4e1e0c217dc9d1425e077168790888809db87a7a09f7f3cbdc1fc7ebaf232f1e4a3d139213c4ed309a9397c5ec17b938872a0c27e7022401f574207a7fc13fa7c0f67c5f255171d8600147403cea2253715c2459c2f3840709429faf1001ca8a684c02e2b007030e9f54dc670d0f13333b0f861f8921a491d25dd3cd409e20c390504dc52c42313d25d24b96189a07e3316195d6c27d03703fdef8d003c6f9f60edf8df82bb3b7c37eec284753b4bbb05b5a241bd085a4558b27a9d29cec5c4fd93cc5106848f7c5400e221a120a025f) (d 135 (d 126 JBK (d 111 (d 90 (d 19 JA9 (d 142 (d 110 (bKL 0x9d4a2108690072202c3ef0cf3aa7b2610c7819990542118e6c66468885110b47742486de8408b00c871c8fc0c345382701735d3d9cf8f704e9395456919512535625652c647f24cc4247f704eb0cf2770f487bc264c40b5cfa3adfb66e2e22220222109642140e467216861eb790717611313370828d14e08205efda7a3d7a38d5f71b98c86152a8dc8e5f18af87191338f46e3143884cc2a57c9ab9d2e51279844d20e538ff23f2fbf5ee2e7e2fcbf1a3068c9fbe66651c2d6663febca8aa33a3d83b98d9999a8a2481f89d14f3a1c4ba54f536b960a61a622246a2a63d6956c728a985a2e99f58b584004025af1a63a63ca102040c5ca1373a6c00109382201ac0b92ad95cf93100cc80081721ce77138960c8ff353ccf7a64ee97ebc9064c3f2272acd2428e4ee54952a46dc7d8f9ae0ad1ba1a9062129a1180bab9e1321be3c7f4dfebec5c5e1fe3fd6ac7fccec97c26ab725f3febc9c538d62fe5fe0b720f39c51207ba33e8cbfab2e989fd61f2a266353c48cf08fc298ae274106e0d25883a230bc0a8dc30bde27144e1cc039809134197e665f983a023c140823d03fa0244e32f43f3009063bc954fe9793e1feb799f3cb3c48c29c8dc8f9ed0a06e6155d5389cf8575446a4d64f1c9cfecf544144265165629f653f0cc08dcaf91c9ae3d104701ce2b0c1538ee54e7b2ee6567bc1d89d84e8998421b695b05b08a48540891552896ed16d73b225333a01c1dc17a82f72f1686fc2188881147a3f9bdfcfa3cfc797aa80a6892d14230a466ce447f2e63135734f86061e4647b024788c35cc4b640b878441fc5f6ff9bfc353783fa3fce88d3e3f3db0c9e4e4ffcbe29d29d431fb7cfee2337da3dd0e9d2248cf87b58bbe4737d98f71b2da408e0d1b8cc64ed14106464f8d46623113ce5379f412004690918f78711144639492fd1f9bdf99f2fcba10401b9d10844a389fe5460c2225591f09e10265f3e08782fd1b37d7df2d7978a22f4d1f4264d05347aa14d4e0407f2f41961d4750d341464a6c4202e2a1235) (bKL 0x13a7f430e57016ddefdbf2c44d939b4105cc54818420554e9e0242dfc21a10bcb3b77bf6fcb11364e6d04173152061881153a78090b7f09f085e57c2c6b7bf1edf9621c03273031082e62a40c2102a9ed7a0245bf843421a9571adefc7b7e588700c9cc0c420b98a9030c408a7b5e80916fe13e10d4a7a223530117dfc6deffcec71b2d89896bf2b2a0604f02a153aa033a34acfe477e00313c0a71c9e102753a789851e64b64e63f65fabf99e04e44e3046e14e482a4663445e05e54847c4459c4d10540a71d2f071a29a1280bec3d3d7bcdfbd9d39b5b260a230e23287d550b9308f3117438a6e465439af919938319f2a78944fd436008933b0c300c13089b61c410c4922054d2158260c8222187248901c0888008921c4626e286adb6dd43e00d7c1bca1aa19282303c6a13e46d8a0548087f0f49a853d0c9a851dcd0cbc640a4dd0cf8d81408003c8179e32bbd433743374323a12f78089f6f5f6dbfcb70478a3c2460173db8a40a6e45b03f8b2c0965a328d0cb488e2907efa08c12e15b038a30c09012d296a429008746602f325b05befb3ef675c72e241123e47652a554878742c4991d8f568c991c87141c8fc0ab26dc41466a844b02eae7ecfe79f6fe5c4852a6be334e883046a8af0a57563c29546a8511f97c82b248ec6ad27a112093bf67f3cfb7f2e2429535f19a75418235457852bab1e14aa354288fcbe4159247635693d089049c2ca7667df4dbe6fdfb96e26856531b68b99428d12151a26f031e9069012fc0c4322ea6a8c99918f1cd02fccc1d9fa02328c4331a23391f1bf352f5f099be93dbe2e51712283f49f06a745f9e4885234c24f92bb047fb8325f8aab81490a517e87a595ec8e450f38a9028a3f5f88a54525f1d08b958c97d0d7ed7ecb94738561ac4284bf412f7ac2d07820d79f92f225ecb99f0b5f7e05c0086ca7f97851914c0b005c956c36e9ba2fcb81625862b79222506647806b7a1e2784e13acff8100e113e46f879c2125453024817880caf46f84d9314dab238460c84e00dab42c4b3fd1e001202c0da2697839514a87e05d0fa7d68afe37c3716e18d6d92314c48c318132c601c63a5b1367fbe860138ab6fc20c8a584902e122b)) JCZ)) (bKL 0x9a28fe844ea541c5c69d55f87c270d0e9e472230c849d89d0cb220099c9a50283d0a1d088a5c09219608209db8f086218bdbbf3d9de0e8e4868bdb4c80d4f15b3cfe53bbe1e00e0333bddc353fe3ce6d7043e7fe031184080c108d8800212b01b2dcea3221d0006010d0be5e104452e220171b1facef9fbed354f1b2d898d806639a0e30a0a3acd19d3ce47698fd5db3d300cbedf114fb92c310d9888a01048d20c0d8223614008a4683908b020411321c169ef166960e9ac707aae2e16665e40c15a002b1717d02e21faea0c1199c18f8ba170f6b3f6ff261413c719595bcb160f3a8ae02c31f957f76fa757a8027db90128549b2a51a116aeed4244dfc916621b1df1ce17afc3f78f944ee4427613a7241e08fce10aa06150ebc8c4177c78b081a2971040be9d55f87c270d1e964523314809e09c8cb220099c9a50285435d2088a5c09209688209e6528570596fdfdc37effbf4b5fcff3e37e7bf1c1952d1ce683727e31bf2a5934cc8cab5ce3287356252de3398294ede3f746f86fcfd4fffc64a32cc4a4713ae860e241ff3623fa6a7cdfe3c7bcbd1d1c817cf29c9b0fee517c41a700d523b25f604e47d8ad24fe1efe44cbf4178ae73d23bcfef497d9c47073388c82023a11e0d025f079045217490e446229911cc9069747e1c0e3f30fc6823a917c5838e7f8023f43fc7f0d1e85c46882188dc0fc8c24607684380d848c48905f090ff834f6783927c20e4043c290171f1fd5f7fcb99625a1ff1ac52414377302c114251bc3f5154547d81072a2940f80bc3060cc8fcc39c073f1c0447d3cd19a1c55217120e79667e419b6414812c342047c439c839c4d7c0d2760e4372020e1e5842cc8a746702eb80b26a4cf3f383cdfbf3ff0b9dd163fb9bd9e2b3527ee51190c88a255391c1fcdc8621247cf9088c6ff37e6bf45bdfd3e27d4ac4771665c4d942537b1ca38a215d4be0b91717b1ae1e8841c08a604902e122b3a8e1ecc96c88623802c7df67deceb8e1d21256c89128a0b0e88091d11d0d548c991c87141c8ed9126a20a3353e2381727f3980eff8e0b058d4048d0c9e022220e8208602419645230593c1008c65246c6b072021c1280b889b86fe79bfeefaba7fb9bf8dfadc5f54c99170d998adb8f30e1bf4d1037eba95f319bf5bd2f2edc27f69837f1d3130a27e2f9b786421bcf6e18e9c5be5fb16c4a518a646c1b2eca65998b327a181f16d2647c1ca8a544002e2a8a16802bb33f1cf17b7e1a400c474e32c45117227c89825d9323d3cb30168fb4531643c2aff7d8ef8bdbf87440452b645c150890b0e8c9ec8ec7ab464c9ec941c8fd9936e20a3353e23817116e20c80bf69e8f5e8ed5e5e4bdb260568ac97ae5f62be1c60bbe2762911ce24f08ad7c9abf1aa469f844c35ffd99ffb1f87e698b95bc7f89b2660ddca1b098bf0cf249231f1e3e7d8377938b805d9392241a75732fd0dd8fd58d6010222897e278e82006a2887e02bc3c2743caf0bd17131d164278e50f47de1138cfd732fd0dd8fd58562102228a1e3a0801a8a21f80af0f09c1f3bcaf0bd047263c93c7287a3ef089865d10c490089e7a1787df8b861dc3b065ca2c3fd79c5a447c2531e165d1d3c3ef672e18b3244d9316752972eb490f00411a9503f6e9ec4871fa10a0831110cc38ccc9e15e04f5f85e161b188847610118ec962d0e009d6c461f0108886715abc93951cc24525839010f8a605d6cdfee1f24179099494c110ec86673f13981192c282fe2b997e86ec7eac6b00811144bf13c74050200d4510fc0578784e8795e17a2e263a2c84f1ca1e8fbc22897715ccbf43763f5635804088a2878e80a0401a8a21f80af0f09c1f3bcaf0bd17131d164278e50f47de1144bb98cdf5b76ff0ce0b0ac5417d05f7984c1a04e22ba9da5f22febc2df7a0a802281d0cf97841514c89c05c250bf0841c704f6106206180162de025f)) (d 19 JA9 (d 91 (d 128 JCU (d 142 (d 112 (d 157 JB3 (d 131 (bKL 0x1b88878480450c8d310defe6a417e7fb85e57b423f8d8fd1c81b045e3bd959929d4241455a3ca5c3c54fbf37f99fcbafa96d6ff7bc63f6bc66b89dddf1fb6a6b78a2f497db4b93c4f3cbed696dabf9f9bf09d832989f07c5f261041442330177ff9b889bb4ef26c82ff1578a7706c23006e98c63c6f4086058257e05ed4d5aee82e6478f5b50d505ee04144f9c4e0dd1f1894fc3f6f1fd0f2bc75fe04bc10f23c419bb4065e9018fc1890f0cd000634060948f4cbd347321e7e8fe8f0ce20c3193d30803f8c6a5d5d268d3f8619fff69331abfb2b9619c095c895c528459e2946af3f68928378025f2b3271babc55e6573a57c1f01c424c13bf8174bc6151e3333ea333c57666cc252a48e3306a138ee51b8f519f92103518f961b2870b0bdbcf83e507c8847cf3aeaf26d729f8201e50781d710ea0845bc19cef489e6887c3d913ca46f9c110f86098f0136359de4469cfc7416ede83cd2d89e500ea9e15c0f02be310fe0f8dbe38872cd1293a05e50c4b0bd1ed709fca7f25bdafc6dc0d2f35582d622d02d8405188bf237dcbbe94a926206ebc0a2554909997042bed0e8e3822e48babbe4efa1d6b34fcd052168ae8baa2e5f2193fd919e37193ade1d5c6ba3863ac0388d9eadc9e21e87284e1bc522ebf27393ade5baa954cc71f5fa85186b54841894e8bc05d60f8e01e2afe55fc8f4e807afbe5d96e2aff35a79f16b4c8e9709efe168e233a8074fba5ed2ad25e2d745ad06906aefab403953255f8a2618154afd6a272d25ed29c1a4312488c8e02efe93c44852849a10183104630593b8d278bcbf56775f66a72295e22cf209219b709c87cc0680577480c3f24ee4e377593459358a959b378a28fdfc161f385fe10bea30a347103a103aa705b3f030435230215714b83a24056129c1814ca3a3340fcf171171814f4000544024068110c41a1e1b00bcf3c7fe7ed7c2fa38bdd0bdd740907e2402ff7205f62a648b13caf2d74f08899037cd7bf3dd8bb5fbc0392f2f8b29bc2c6f9cfd36fe35f9bdcb0e4c99056bc7ba312c27bc1af3465dd5972e65d3eafdf13a804eba317865cd19b7210424462e01719f343eeddc2fccd39353393ff1f72671f009395f0b2e72e7472f7576e43d3def843080c021854e1bc3973af0a2921f17c0bb333dfa7b9ee370f2c36410d8fc6273aecd690e0680139c066f1a8ca0501bdcb7ddf61368db4340841894e0ac05c95fdb3f37dbcb08e220c4ab8680b2205a392b14520414cf4fc108567a21b267a19dd2cdd5e244f6f330572db32f2f9f89cbd148d2d4bc83c00c5e5e2e0f239fa9f9f9f7e8c4016e452f23e462a7cb0d492991940bad218881109ebc03f3ef8e3cc95f2aa61a2970962a23b2c614e42811a476c24786e97c2cbd7a0fe7c78c73187b5078324791e721e12fa4aa58aa97cbc030c523970aa4b220c235402401719ddf63f83e7ce131995008df3ba0c04330150e0be0b53a9c8eb72ba7cdf840b80820c4f1bc1d4e5f1452bbbb859f5f25e456cb61b621002ca9659e14810417029603abf6896296122122b5e3f64740760c801c9c6879108b293d0c1c276f7e7f831e44e84b34a88b04a93096e883011278e4c530be05122980e40bceddf9fc33d132da8584cb5896155312cfd218109e79d328ce5bb86a91ccf6dff3d0de09e13cf8c7f6263131a19d85158c95cfed4cf0f11c9c93c9bd1fcbac548c559f844d47e868d3c211243527b1d9eb1862da91141448911e4b91263e3e0312852f0b91bb5643e347df0c591784b861614079168b912bfa0069c69785e8dc549438fe3b79e5ce4fb3fb027e49fb4e70dad8fd38690c0d965056bcd0ab9fa3fb64d9920a4543ec9fd7215c08893167fa7717117aba108bf72c334627e9c27e658e4f53cb8030fb8534f437ac122996f0d4bcd36ecfcd535fa13c64d0978651e31fd0b8662e227157758d9e6fdb18e800350ac3c58380342f196cd67b15bebe7c3e9b1f06990618a1d1080bbf891e7c38e5fc8609e09e8462a235645a45a25a1920365664a61a275623062412419e347e4281b802863328b85743eae86117edb299a27ed8cfdcf0e78b10506bb1ea93b072c0839608623e9a5d535d9f545aafa33c498212260a380a38c776e859c50e8ca05d56b9eb0c9004e006989004820b0048acc32423cc83415207991bc6f80c452422c0598e4822478326ac00d013eb3385b42f0886199dee3f87d15f1eb15aacd25f88bee58548dd0e0117a46c71fc5629ec3c99403030c3442463be589e83f7b6fd9e68784f272e0f9726098825ccccf9f2f134fa7e4a37a3e5c783d02347a19f44440e2a53) (bKL 0x1fcb84fe7bcf7ece8f05f25f6b2587d9e7f6f8ac5e0a2b93d3de41124924a68b55fecbfaa4afcf24913167bc2050c5a469855ccffd583fd3b1668ae4d23225c2ad3b9226cfe6f0070e25be182c75d5975bdfeb2f071f233b1f47102b274b130a0a1359f1e422279f410cd5f93f9e78bfceff36a8f178de659563f3cdf23d627814579c9e791e320c84d8fdfeef6549279f2089aadc9739def2ba6838c3f6624e0300c3e997e5f0f8f137c959b49f11e018dc3371e879fab7a71e465486463bf2c5555e11))) (bKL 0x431691a13d003f3f2e38f5433f60d46c93c405e88643bb26613e8089133472b970e987ce910224bbffa902fd39792f725731a9248d5543831bcb847b23164a750630a224753188f1098385a3eee4c04ff4b7d3fb1f64382331338e3f902106c10b38beaf54210458e421a7eabe2f9dfc3c02fe04b4040aa471070115f0b907cdf446c5fe3f67793809dae9e7e0333b4c5a64dd01f349cdfab1e14a892460e54f046a9a549244957e93f53e9ff83408d85d40924f227824a924be362f7ca7f8b2b5076771ac3e13e314a1e5d41783d62a203ab8a81e21e36a7fb7340e0760f2a2972f0a3a2971480b84bf8e62d18904c9d0e4718027ededb0380c6891029e088010a179ca25181fe974204804622f894bc415df7e119a30068fd4f847d2604d89b99076e58c18992973f764eec78af53e69c000ab19719e5e0e045342881711db58fa7e3ce8b1fc063f1782631111142609bd933393e3784580882747c970fd73fc3299c5d8ef9738e3e1fb776e5dbaba409d1026476f47c1113e0496129e87689ca5053cdedeab7a5e38c9332f15c7917f262d0b6a04da424a4671be5872c94e90005cde26e30c0bdea5c05d845c0d84d8a98030649d481497612803285488a1183948948c31c59d5fa030de01e4fd4bc5b5bf3a5c05b5bbfa7c730b1fa7043fc8417315206108149e9e8090b7f08684335aed6efe9f1cc2c7e9c10ff2105cc54818620427a7a0242dfc27c2199670b1addfd3e39858fd388f9082e62a40c210293d3d01216fe10d086459c6b77f4f8e6163f4e23e420b98a9030c4084f4f40485bf84f84322be1221)) (jU 6365847 0x5f6471b31e52eeace10f2223032593c2ac52c2b7470fc31cc0bb7573f))) (bKL 0x11a9d2d218c2cecffcfd270d876525c3e6681a7a105b020c84b4688215a5a9785e94dd0a030ca370a7e1254530270177f19dbdff6749c6c76a4b9fab41abf1a17c5a041a12e34822b27b49ef17a9fef6850319467e14f898dddb833fe6fccdf8d321174644e0678991d52113b28af901004d191961a36f8447a1088f0041108c4088401027208081188270842b88011a9089068d9c54255d1c699d3f97016ddefd9c78cf5d93d11d0417315206108154fdc7e2dfc21a10c0b3b77bf671e33d764f4474105cc54818620453f71f8b7f09f086057e18cffd583fcf9f862cd15c9a41744b855a77244d9fcde01e25be192c70b35bbf9f1e31cc2c7e9c89e420b98a9030840a4f4f4316fe10d0866b5cd6efe7c78c730b1fa72279082e62a40c310213d3d0c5bf84f84332ce881160feecf08bb7ddff3cabc4ece7609b0229f85cafc88f32838618b448b8e282b11539181520a57e7f5dfc9db6ad3c9ae0f0205502a78d4d7db8c40b38a0b6ca02d2e1bdb4f3513f8befb1b3361bbb41fac0201fc138f5f6265b2129b563f3fc72041f0747278656266b10821a2015c0bfbf48761dadcd4f18783789bcc984106f18fecc8d944c08ef813d282022379155cfe8257fd97d723f119c10c4817a1b24601f47f41095b2e45720b9238f2d5e10c4656507baa693dd3f70959987311c0ac4294c32647d0f602ee5584c303f619532528252e77324860095129e1901a87941179978a8a3d1df8bc19df97b333f17cafa624761e0227ae26ac9d92381744e5f53f5d6b9fb6babe2fc4c5c0b9171f60dc8cede58c0d3dc13fd980b6dafc30e118231cc02d5592612a09c19937026bad158ab0b616d6a3e0810cf921f0f6c214645342a8178017e6666e0efc3706063410964153170174e02be8626121ab6fb1f92f8790838d14c88605c4426751c697f2e0f7d9cf7118c6640bc3e8806d8287ea6c3e89003896a411827da7a84f846157bdc6a4191a7e627c4e68f0c5d3db7f3e6f06266822037c20265184b63b3a023a25628f4f127e8e93dcf40bf69f1059fa20444fea6e7dffd4f0a78d8cfbe18d049223c5b622fb0bf2e794c866e4271490cdd6dfe49e513077877d3b606a09b94dd21680438328178042250169f8da3cf975655b4a84b4708b5aa884c3ea125f8b30ae108f422c617b4f1fa740e8a0f0890851c78114f23d9e90701aa21840bb11b8dff9ff03ffa6f91be3b40ee09988defb16c6b58186943185b28de05788de2d0b4ef65c0e38fd257818bb4b422c33765ad087abe0ad087a6ffbf87f12e0f04814e724c740a901120b892014fc14784d49949f127ee4730c8780f512861347c9f118597947d1efeb07379dc3cbecf9b05f8afc98ac034d7a2b490848f017913c5f69fd796bcbe3b369b95f85fd05e02011787dc0de473b7cb8d4c9c5445f42e1526011b40502840810498f8abbb11777e3e972bee299a6b402857bc4fea984506286b8365fbc8f7ade5b93e5ef1f4717281b80408a4997132df867c8c20bef5547effc1e1f95c762c836989e694642b42ea3a9a7f156be7fd3ed08fedf909387fc44662e1255))))) JBV)) (d 126 JBK (d 157 JB3 (d 19 JA9 (d 91 (bKL 0x2e1e0fe3bbdfe6bc39f028d99d06ac590569c9ec98a144c7e7df520489e7a10ddcbc3239374fbcfba3d9c09e69eb33cc4c6102be8c01308c5ea730cc2e3136bd8c52038241b779a7e0e5453428017620bdb7cf7871e704e761e05422728a77563038323258545fed756747da4f654a581b1b609d2886338410c888092a2e8c51995424e7590602604417a7d4bc4b71eaa4afe8613dbd7e4f0e5f2f04ec9c222349a1c920a10ac9de4a4ee4f0be20186099ef87ac1c20167d791adefc7b39e33c038064e60637e4f481c5207f9bf432e5c01710cd23c32382fdcf7bf5f02e6ba9311c1b140c1112a449124456f414060818f7e0a345301e817880b5318fd3ecfe0e6e1046479303512200321493bc949fd3d9bc0180e092397cb880e1c43e9d67bf3dbe6e1fb88c4d51b6c4c5532748a6309a1d4607376d369ff89b0270e9adbc476feaa1b) (d 127 (d 87 (bKL 0x21a40dc0e3105fddf66f87c7a91a0d738be90f44d2b1b47f5b1a0f5191a1f94cc357de59fbd3e6e5e4785bc5bab13da6d34a206b4d226579199d23f6ab4fc9746b023c345208347687d276283df0b0417b39f0efb3ce0f47947eebd214697484f8d11fbe55c012ceaae4f0103c0391d16fa496c41446a884f02f7b33e1bece70f8f51f547e26cd15513e6260fbe82f825ce5f93810781c8c91efc206f20a22542268173fce879fc2e1c5c24e94d914920a51025e1884ebc4958205840425a40080d80541af22901061a2a01400b87210c466222804122cc2412289940452311c845810208984e0adf3d9f1ade4e9f37332de2dd7da6d34aa53604148995e466748fdaad3f53d1ac0850d14820d1da1f49d8a0f7c561016085f1df1f86593ded47a85f1e1407ef22a50aa21c0c923e6f410c88208d4d87605efc77e3cf07a3d3d77a2e915e3e3407ef9170c71d6e81eb23e6fa086c4397affe39f971e87a7a77a2748a78bc0d88fd79570c710453a06d7f35e927821d15f15358b433b1307cd77e1cca61d3042f389102289d4c762670b3338f9c2ce7cef8e79c910b010eec8c893f9428c2a645502ee05edbe6df66f878793523f89ab2a4e033c7f593535d9e5d094268f43350e5e7c39bd96bf8decd89bd0dd6e3d930fe91887b15a595c15a7f569f43de5d82b91e7f21f3c7844d9b865afe3fbcbb137a1bcdd62fd2312c1eb4b5a4eb4fead3eb6c15ac11a3443f21f3c7900eb8b6a6d76fa53b6e05b92df5f424573862c57bbe27c34adeb01b259a0343f70841914a89005f33dfa36aba5ad2d6cf06c7ca3e53301fb074126f1e7372a29695b7d7891bca91cd0da44677e67cfd9f793d4ff72bc2306652d60bf4285283a0141304782361dee5f917e39a23224ee608c01401d07a5e2abb715801eafc99c13fd30194122413948100274b0132ce2210806969798089e47f0f0087eebc45c176372ede272406c58dc6e4b1591e4670ec0e870ac4e87c85962c0d060ad114a0e4153023017860bb1f7237b93a01a2c0dccdc1972723070b0e80e264d1e452c7b06c257029787ce9d28fd4df67d6530a0ade1ad2263f36023989199635414651fb7c79a3d043a73e33) (bKL 0x10e8621838c45f6efcfbe0f67849e69c55c93446496c8ff2d8e81e11c8e9a770ce17bfd7e015ee5f69e0ae6ae149c0958b170543270a15258e5645630b7d00ac08455e146cc8089309dbd7f81fbb5af03e67c1af881d8cb83134977e0323c3d6f60e0813f0066402f844083f5ae0ecf92bcb0f1e7897e3f243e0a49e1fd6447349a304a7a390c21b417083ab8067af83f9b7f667e1f87e4fae809929f627c9382374725895e41d9f97e08de1251b43e44681eb88042910225d7c07ec7f0b84138779238240e05901424483c8fc404403fc1060a29a0e80b85af7efcbde0f07afe79e8ae011e8e10b9626998f5fd304d1cf028431a4387ae3f7f3f2f7e1c1d7c6d140c9c085d0444ac4c3030dd6c8c1d1c04a53020c345342001717bf7e5ef1c39fd9b42ac01323b23b26387372fb4609a3f43e10ce03b57b479e5c2e67982c167c111658a80398ec8e411099cd0d3ca4516b5eacf6887effc460421086e471a5881671c775f44763f9cc063c8c78b130012411cc72064c469a40b89630be4be2e61661a253d881718b1496767cb155fbb6c71a58888112fc6fc7e3ae5f4c1f23698c5d8b8236a3191d3236023828c94986605cc4b5bbb09d385e4e2f6762d59e27f3e27c9c84e4fc1a9faf2e5cbd174641c89e9c6f86e42484a644b02e2a1a2f)) (bKL 0x4327edfbf9de0b2ffe1d9f60721c202403f608e34c0b550ef014077ed3b438170805228e4a5c4987eb8850b041f7adefe3ecfc39f02740b33ac469040bcc2b223851112bcdfd2048bbf820d843d86ef209))))))) h (by decide+kernel)
private def bKM:=XO d (fun i=>[JB3,JBK,JCi,JBA,JBF,JB6,JBO,JCj,JBj,JCk,JCl,JCT,JBk,JCm,JA9,JCD,JCn].getD i JB3) (fun i=>[(uQa),((fun t=>jU (t%268435456) (t>>>28))),(uBs),(uQp),(uCO),(uCl),(uMV),(uG3),(uFd),(uYi),(ual),(uF9),(uYu),(uAs),(uQe),(uRV),(uN7),(uXc),(uB3),(uBY),(uJ1),(uSo),(uG6),(uao),(uIx),(uRe),(uEZ),(uAp),(uOZ),(uGF),(uFQ),(uHb),(uMp),(uIl),(uEd),(uDZ),(uAK),(uBf),(s 4 10 24),(uOm),(uA8),(uLb),(uC3),(uQL),(uFq),(uWs),(uVD),(uP2),(uE6),(uIb),(uVX),(uZG),(uV1),(uIj),(uNy),(uKx),(uTA),(uZi),(uCK),(uJP),(uD4),(uBn),(uHo),(uA0),(uLi),(uQb),(uF0)].getD i (uQa)) (uQa) 8 5 7
private theorem Q8 {c:Context} (h:known c (follow (follow (follow (follow K6.get 114 true) 121 true) 88 true) 18 true)):False:=
 Gap74.udp (d 157 JB3 (d 109 (d 126 JBK (d 19 (d 141 (d 115 (bKM 0x1702e853fb77dfde01e18f2e6479b72a498448293eb9c592048a1e2441848a583603dbd0ccf3fcbcd2ae06e651667873c67ea671cd9a3421e12f0228a6c4ce34c533a468234a30b20d099822c15200d07b21312f17c8f620400c276cf8fe5a739e1e51170593f44b2b656c3d0e1f92273e3f92b82a8d93a2960c722110eff6e7f2ec380f91f6c9a979e6762760753f95f9d002409bcfeb03ba40a73bd1222087e3bdbbf9760fc1f27db26aacf32f8b962ac1545f42bf4844517dfd60ad12205213d025a22385e99f6ebf857e5a0f15faafc7d755d0759c98f4ead57283cf04e4cd598f27b8ee4b4ad27afe3d59ae0f1aac307464ce1ee2308fe9c5b38240c410ecf3e1c7b3b711c474702045340f30d980d642ca43d01f42ba21b3a71840b861494744b1247770fb3cdfc38278ad97c8fc41388274719105528664b0f0486c1204b2bec2da61f1f92cae4b4366fa72582082db0f91f6c8e4b4b0c5129a1b80f5717bfe64663c47898cfd17b82f78043d6c2687a18990bd43233f0cca6a33bc46769a6144c20089d33a61ebdf63c9c8d17bc11dc220455c2086209500ec079667a9e858fcf7d8e5f4628c11a6018a1518581133030a5920a6a12f25cf1e4463a080223646c9aa74f7a2208f087644408abc408d037a1838d7f7cbde18768043855034581122ce9ffa52205c23dc160cedc784800df55ee0173b0f2f251714e0c2545173d11cb3c0fc02801b147d5882c60a2143e1f81e16080cd9dfbfaae0f279f8ea363c6e3665382e10951928ee1421e2b88c8e4b8d089188284d50090079bd9dff7bf07c9f3fe53df47f1f9655c1781394f2179b06af62bc31647e73d0208c5888a2fa557018bfd6cfceb373a9d2e570b9b88269cf4b81116791e2a4d467d3118fcc7b22b2ebf673e792524ce51a63e356c8646645d15ffdff98809387839800205cf88887d8280c178c84ff87e4380c1c68a583903c47d72fbd89e3164c84488811c2e0a39088422783227c489df9027a00893d479f0411892240a1327ce041c6688c5a03e4031f7f1575588084116882453c8471c0f09eae0b041ffdd9b1e3c3b30247177c890f903f621483044520d33f3f6c3e399d9020c443e11d7feec1a0b91702f981238fb17448bd3d8fc83084530d162beee5e399da800a44400fc7ffbe58801f21f01fd82818bd87d643f20ff1150c01a7e1121167f393c21f807b3e417c2046a744e03c47d65ebbaf3268d418106ec0a321114170689e7277c4138e4c0099323d1e74208c474205193e6041c848885603c0c2f2f7c30e5cf814c64a08112e80932ce00107a62403e019350201620a245361f01f08574802c101dd9dff7af07c9f3fedd27c9e596306cdf4108aae42f0aea81507f62dc3124722eba041289112c37deceffbdf83e4f9ff6e8fe3f2cab82e67a09ca790bc27a60d5ec57862c8fce7a04118b111c2fef6ceeffbd6383be4ef9ff71009e924bc92e5d96090704d8746d3d157326d7d05734d96eec5c187657f475cd1b1fb6317c274274cc80aab963ffde6330f8781e61008c482d110f88c4439138858f01819fdccc3f066fc3d07cdfabb3e7d66b1d8ec36c80299ce19cfc760215938d3ca3f28dc7fd1e9b7cfd6394518bb7c4905c96ff19dfd9ebf812c52cc0a90d2c10d162f04603086290e4a91fe972f1340303c0bb124bc1ca8a685003c8bfd9949c4c660f27984ee2f11a0c42a121860127f99d45209198050f80874038d124b) (bKM 0x5c2716cfe62dc8501b3ebbfefcc43cfd7e4e13ef87d3c63c74817cdaeadf1eb8509fd81c8ede327a438ff594c8f5ddc20908745441dbcae8667fb7bbf187f1e94e33fc2ef95df6bb501a60d04e74d0d792ec6aa0a61139ddcf0657c19c1412872943e1c5762bb0c3843b99494a4f06778298e47fd1fdbaefc6fd1e230a3f82ef92efb5d92ec8369cb48b9942c61c976257b14218b8ff9657e59a3401061133aefd9bc57646f03339089044f96774698ec7bacfe63fbf8f270de2c6ccc508ea6686a09e138a23652ba9f821c99eccbc91178f1929353bf989677aba4016080b33bfd5fd1ee0af16363f1be53b670f513a44a44554b3314533a398797888c9919d321234889673df675fab9fe3fe11f05f25f3f3b5ccbfbe0b6b89922865ba17dbc0a7f782c9628f2f279c58c4c02a93c8a66f96cbf5be3edc1c161b728eca2151a1248a492a9187a7b468143205008118e8b46a695831114e8980795fabfa87ebf63e5e42b915c0af9c1d3cc8b1e42b950c227e3dc6c7408d4027213b57d7cc8bf01f95254be98490d500bc078efd3fdf3b8878f97d086fde0f4743833ce8409ecb577996c38fa0311b799c9c90e0fe7a5d35bb96d8a26ba98542110063d7f3e3fe1e619e7ebf13847d70f93e636811be56f87ae1423fb43cc9eb30ef594c87be77082421d083129b15c0f1117c7ec7c47f874fe51fa47e85c7fb63f61f84f6314723b2db21805aef784d4c7523d04ce7c074fec628e4c6107ccf94f9ef03609b20e90eb1d80e667ab82c10860b6d781381fc389c09c7979113dc1ced2458208c10ac846dcaee88726f6ba41311a840199929374b8a063cb1bd3f87cfc7bdc27c27ca7dbe709d11ed907bc640c147a453944567341842bf4512ba7d27c662996613f3e97a7cb2248a20cc623217f207eae7e3f81f1468fdaa044f62d791488551a0a6c4a934760c98972c99c624510b11083747ab9b8f43f8b93940d043181a11b25062a05c0c9e65733b03376474f6112311e2e4e6677b312cb75a2fbf3e1fc39727d1f4fe7d39902f0d884fe248af3a055d43b161c582734a9f02a48a51e22415e5fefe3e27f0eb729f49f4f6fb9d1bee5093c8d8e09f38b64dace6e82c76a1e314c12e630fc6d2b4e706d5b1fba62d94e9f1e87b08f0e4e84e7e6067e8760d1410bd1e672046a06266f272244e3c54952f262193e257fde3e877f030793ccf603a6d1ce40b63f20a7a39d1e7f01088dfd11974343f2f9912e2412e654917f5e7bcc5c4895d0d2328e5ea056105ee0d0ae88367778c8aa13a3ad844b8280d4d88a07911235)) (bKM 0x622e1b90c7f0adefdafe60c7945b2316c2c93e044294810abd0f865c235c5809786ccbb7abb6fcf5c3d3c7a466b87e1eaca4d35ac3e2bc9c21fa0f124a392c3563e402f1f2f9fbc219e48439a00a01432887ca7306084825e08145301981eae13e9e3f4ec9880132263b1026906cb113044917a27722c7f469a7969d01138edf105878f4f1fdcdec988011222331026cc5c0c9822208922f44ee458fe8d347dd01128edf10c47f9f9f5c4e658b003fa0a0942c1dc4f089e79910bdf0a97f840187d8f6f8fe386c5b23cc30b4f841ca31354d2239c52f30d3dc606ba208811c41ca8a584503dbcef1e7cbcf1c18842a3b00b606a83d58e47f2a06c846e86172eeae8c2b77fc603ceefc7fb703bc8ef504a698f683cce809ea1e1561e4aec7a14809031d4501d198f193b418a2b7cb131e2d7bc238e80e684088188e2413843efc1028a502a03ccfd92f93cecfcbcdf11c06792884fc771c6440318440ac2058946258772b71a0520242c973640a0802ab9c80c5959c7f1e7cbf16b2c54053c34aa46afe00db5c8c1448a402b03ccb7a187edf7bb5be0b8ae6904346874942404b47555bf4060616e2a5e0a3452c1d01e73fd9afcfcb851d1905280a1d411042044e4941495e344084dfa7e1b2bf148547d65ff04ed3b31fc849a56030494490a49c95e57e9cc19040434794b872aba716ca4c2974e987cfc51262c4308043c286c512612c28f8830e137c06c9115d12bc98b146a5687ff41125c5053c8a9cbf5fef06d9b573670fcdcc26c65c78af8fed981b4069623e4b86aa3c79dc9c5b42a417f90f92674cc9917332e178ef2fc4bc2ba440a426c03848775d4ba1e87b5e1101304f04c18d0ba5e2827ed54842111cc3c4c10c4531d630c88224430112d313162351232704190c1179d3a244960f1370b411094108fcff0e3e1d5e4fac87390e0635d1e10c9402418a8bc50aa890f9613a942a890e43c0296fc90e45efe49f52a2f2bc295367868f0c2439fc8b472f7fa4f957911b29e2c439668889303e20dc13f085d643bdc4ff5c4f59dbe989f83b3eae63f841e54c3c4c3e894e97e2e930f8ccc71323f1ea45bb4f4f04f5530f3cef57627e189f93b3e4a63a189e123b8c5ae3533c74f4f84f213d89f10e51a2327c0f38eefbad6707e907d5aa0f483ca64fcc49fc46e89c94fe91b91c17154ed3332f2b527f057dad0fb05e31827f4732fab2ad85791992f1bf6f9ed07e1c9a93f64fc20f638107d73e27a16556caa09654dc4b2bce0fc89a1359e4f766f27ec838de467cfde2826c4c89b2711a5274f3bb3f6ead6b9d704dda01fa4f1d157c6394e880e24c77170c03924f15aa4f7f5d138b303e3f40093e565f15d1f32fe62dc15f6e59fc7e19ebdf08fc8fb1939062008f264dd49a5136e027228ff05647a7391e304f8c88c24e8f82708042e2917117852e1abfaf8cbf1c2b6ad891e8dd857089587201724a1ca8af4bf5668c02822a3d25c4043e3eb2ff827461e663f90934b6092892149392bca7ccfc6040482021a3ca5c3c43c6bfefcbcbc2c561372309bb29c848dc9c42576a8405a464d9c8656e8f4c062e841c88a644803c8be5f7e87c31eac2bb36306e46229022f2af1d0224830918a06007c2939207e05c5e8411f2c4001e74f05453e9c2ca52061028f0a80f6b25f91e852c6003ce9e0a9d8992a40a2051a1181e5fb9cbf2fbc1f37c19193879f898f8126ab919421dedf4a29e2a5e0a3452e1e81e51)) JA9)) (bKM 0x7e2e04ce56c866e4b8389c75797dcdc048c419c64869460e4049ca5dd1f3913b720739e04023170e00f2206c6a7d27a3c633c60609f88323e7050a13f2063baf23e1fc1441dc1022245479c35306958fd382f33e2bc108208390939b1e18c0f4e44214ae860ceddf9fc0f67847f1bd1f8dc9c16b24e28cff35410fe82e1188f1c6ae98770bc81bcfdb9f4e391d886bba3319416c0e43f92e7f3a3cfa03d5c135d5e60a135321e01e16082f677ff7afc58d8fc7eacd4bfe560222744945624aa92a8a674ff130f1b23d1d920882348892f38bc7fbf3861cf891a34c8112a449d26bd28909308d101001b0828914d07207a5827f97df818cc65ef2011f10fd5c062f4f9c41e050895c2e931f0405e0767a8461fc1e8143422c11010830221b1a41c0cc0e2368442c1504495712d260abfe44ff4df279f817a179519fcd489f89e47e4fafc67f2f21cc8df540be583c3f827c2086c584703d390885071ebebcbe5dcbdc2f97b3c16559f51341bf06ad2b3f6cea5488511cf98b0f56ec3f6bc0d9dfaf0fe3e38f2f37b98a9a498b2148fdc24fcdc0848dea264a0951d0e4aee0e1e221beeae6f778e3e3f781e70c82be8ad9b0ad02c40d2ad8792b3fc15a91faa611f356af187cf7c802c105eceffef6f8b1b1f8ff291ccbcac0447e8928ac49542ce5514ce9fe5e3647a3b241104691125e7bc7fbf3861cf991a64089127449d023d7a51212611a20200361051229b0e80f3bdb38effbe1ae03be43be7fdc4027a424bb1c1824b976460901c1258746d3d115cc9b5f405734d96eec9d95fd195cd1b1fb63199df8275499229c9a04215201e4e4fbfef6f06660085f85211c6cac084fcfd8ac7e2803468aaf8cac00142caec4f414401128b75723fef9e0008c88c08f40988332888c03912d3d1fa20f3f09909b47dd4223807ef8408d4d090079bf5767cfacd63b1d86d9005336c339f8ec042b271a7947e51b8ffa3d36fd59d8444a3176f894eba9854313dbefbf5af04e69c22c999d64e8449da289a1348c648060e167113010a4c43d73e58de23af9fcfff4fcf8f8fcc6431fbce6d31188c00536490c7ef4f0c88aaf5fa9c024b68e927940abe113dc79015199dffb8f63c218a18ff3278b9c32053bcdfa11216a7e8fa90f06e5f0d4890f5bf1b3efef83e7f3c5247e9cc8abb057531482fae4f20848168e13c01710e1b752f48a71fcc5b93f79e397af13c9d42f90f41ea4aaf42403e43e4ae5bd018108199f012961db5f0626ce9e3e7c197c79fe838e11cd278832518a09343260f776735377873ec4f0f5a7845b19e31265cc4e2a76ec3d9e14c1985f0c3907f0f656d2991706600bcf62d2831054c88a07992226730c1addf3ef171eb89323a1ea8fa9154e8949b3aa575bd146b3f054b0d59f15bdf3f381cce018f1a581484811c222a90497a86d74812f040a2980dc0f0a5f))) h (by decide+kernel)
theorem SZS {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd Xk pQ sN sO x46 x47 yM:ℤ}
 (r0:AC6 PK KW)
 (r1:sX PK KW)
 (r2:0<=TU)
 (r3:Af3 TU PK sO)
 (r4:bZx TG sO KW x8)
 (r5:AC6 TG NJ)
 (r6:BT8 VE PK)
 (r7:A9P VE PK x8 Nb)
 (r8:BMc VE PK x8 Nb)
 (r9:iX VX x8)
 (NG:iX VX VE)
 (NZ:Azl VX x8 VE)
 (OI:0<=Xa+yM+x2)
 (OZ:0<=Xa+NP+x3)
 (Pc:Aul Xa yM x2 NP x3)
 (Nu:Bsb Xd pQ yM)
 (Qg:0<=Xd+x0+4*x3)
 (OP:BMd Xd pQ yM x0 x3)
 (LQ:AxD Lr O9)
 (Oc:AyO Lr O9)
 (Ot:AxD NP RG)
 (O6:0<=Ri)
 (PM:CNw Ri sO KW x8)
 (Oo:Bvm Ri sO KW x8)
 (Pr:AC6 Ri LH)
 (PN:sX Ri LH)
 (VR:AGY x8 LS)
 (UW:ABR x8 LS)
 (Qo:BC2 Lr x47 LU)
 (PT:BC2 x2 x3 Kp)
 (My:Aa5 x5 KN)
 (TS:Aa5 x6 La)
 (NA:Aa5 x4 Ku)
 (Vo:Aa5 x7 KV)
 (Vg:0<=KN+Ku+(-2)*KL)
 (WK:BB8 KN Ku KL)
 (yk:AGY Kp MI)
 (VH:ABR Kp MI)
 (Sj:AGY KN MU)
 (XZ:ABR KN MU)
 (Tw:AGY LU MJ)
 (Rk:ABR LU MJ)
 (RC:0<=KN+Ku+Kp+(-2)*MD)
 (Sl:Ecy KN Ku Kp MD)
 (PZ:0<=KN+La+LU+(-2)*Mq)
 (Oe:Ecy KN La LU Mq)
 (Rb:0<=x8)
 (TM:0<=Nb)
 (St:Ar3 x8 Nb Xk x46)
 (Sx:AUk x8 Nb Xk x46)
 (r50:AFD sO Xk Lr)
 (r51:ABe sO Xk Lr)
 (ZM:0<=PK)
 (r53:sX PK sO)
 (Yh:AN7 KW Nk)
 (Vh:WB OV TU)
 (Ux:0<=x46)
 (r57:APf x46)
 (Zy:0<=yM)
 (ZF:ARH Xk x9 x0)
 (Wi:AXK Xk x9 x0)
 (r61:ABe x1 x9 NP)
 (lS:BD7 sO PK KW x8 x2)
 (r63:ASh Xk Lr x8 x2 NJ x1)
 (r64:iX pQ VX)
 (r65:WB pQ VX)
 (r66:AV8 pQ x3)
 (yU:AeC sN Xa)
 (iW:BT6 sN Xd)
 (kQ:0<=Lr)
 (oL:iX x46 O9)
 (r71:WB x46 O9)
 (r72:iX x0 RG)
 (r73:0<=sN)
 (qJ:0<=x3+Nk)
 (Zt:0<=pQ+4*x2)
 (lG:ASh Xk Lr x8 x2 LH x1)
 (r77:0<=x47)
 (wB:ATp Lr x47)
 (r79:Ckd x5 Nk x8 x2)
 (lF:DHS x5 Nk x8 x2)
 (r81:Ahc x6 Xk Lr OV x8 x2)
 (zO:AmT x6 Xk Lr OV x8 x2)
 (r83:Acp x4 Xk Lr x3 x8 x2)
 (r84:Af4 x4 Xk Lr x3 x8 x2)
 (r85:Abo x7 Xk Lr x47 x8 x2)
 (r86:BLT x7 Xk Lr x47 x8 x2)
 (r87:Aa4 x5 x6)
 (r88:Aa4 x6 x5)
 (r89:ATp x5 x6)
 (r90:ALU x4 x7 x6)
 (r91:ALU x7 x4 x6)
 (r92:ALU x6 x4 x7)
 (r93:iX Lr NP)
 (r94:WB Lr NP)
 (r95:iX x46 x0)
 (r96:WB x46 x0)
 (r97:Bbf OV sN Xk)
 (r98:CYJ sN OV Xk)
 (r99:iX x47 yM)
 (AEd:WB x47 yM)
 (AUs:CYM Nk sN x8 x9 Xk LS)
 (Adu:0<=2*Nk+(-2)*sN+x9+4*LS+2*x2)
 (AeV:BT9 Lr x47 LU)
 (AZq:BT9 x2 x3 Kp)
 (Af7:AuK x5 KN)
 (Ajv:AuK x6 La)
 (AcF:AuK x4 Ku)
 (AmX:AuK x7 KV)
 (Ak5:ELo KN Ku KL Ms KV La Kp MI)
 (AcP:Czw KN MU La Ms KV LU MJ)
 (Am3:Fyo KN Ku Kp MD Ms La MI)
 (AeJ:(0<=KN+La+LU+(-2)*Mq+Ms\/0<=(-1)*Ku+La+LU+(-2)*MJ+Ms))
 (AlZ:0<=(-1)*Nk+OV+(-1)*sN+x9+2*x8+(-4)*LS+(-1)*Ms)
 (Ar8:AmS KN)
 (Ar9:AmS LH)
 (Agm:GkN KN Xk x9 NP)
 (AuN:AmS NJ)
 (Atd:(0<=-1+KW+2*KN+(-1)*Nk\/0<=(-1)*KW+(-2)*KN+Nk))
 (AuO:(0<=-1+(-1)*x2+(-3)*x3+3*Kp+(-1)*pQ\/0<=x2+3*x3+(-3)*Kp+pQ))
 (ArY:GkU LS Nb Xk x46)
 (A4U:oW LS)
 (A7h:(0<=-1+(-1)*PK+(-1)*KW+(-1)*Ri+(-1)*Xk+Lr+(-1)*x3+Kp\/0<=PK+KW+Ri+Xk+(-1)*Lr+x3+(-1)*Kp))
 (BDD:(0<=(-2)*LS+(-1)*Nk+(-2)*NP+(-1)*x2+(-1)*x3+Kp\/0<=-1+2*LS+Nk+2*NP+x2+x3+(-1)*Kp))
 (BDE:(0<=(-1)*Xd+(-4)*yM+(-1)*x0+(-4)*x3+(-1)*Lr+x47+3*LU+MJ+x46+(-1)*Kp\/0<=-1+Xd+4*yM+x0+4*x3+Lr+(-1)*x47+(-3)*LU+(-1)*MJ+(-1)*x46+Kp))
 (BDF:(0<=(-2)*KW+(-1)*Ri+(-1)*x8+(-1)*MI+Xk+Lr+(-1)*x6+(-2)*x2+(-1)*sN+x47+(-1)*x3+(-1)*LS\/0<=-1+2*KW+Ri+x8+MI+(-1)*Xk+(-1)*Lr+x6+2*x2+sN+(-1)*x47+x3+LS))
 (BFQ:I6R LS Nk x3 Kp)
 (BFR:BSc MJ)
 (BFS:(0<=-1+(-1)*x6+La+MJ+(-1)*Mq+x5\/0<=x6+(-1)*La+(-1)*MJ+Mq+(-1)*x5))
 (BHe:Gkv LU Kp)
 (BKV:(0<=-1+LS+(-1)*Lr+2*LU+2*Kp+(-1)*MI+MJ+MU\/0<=(-1)*LS+Lr+(-2)*LU+(-2)*Kp+MI+(-1)*MJ+(-1)*MU))
 (BKW:(0<=(-1)*x2+3*Kp+(-1)*x6+3*La+2*MJ+(-1)*Xk+x9+(-2)*x8+(-1)*OV+2*sN+4*LS\/0<=-1+x2+(-3)*Kp+x6+(-3)*La+(-2)*MJ+Xk+(-1)*x9+2*x8+OV+(-2)*sN+(-4)*LS))
 (BKX:BVU KN MU)
 (BHf:Crm LU KV)
 (BHg:oW MI)
 (BKY:Gkt PK x8 Xk)
 (BMv:(0<=La+(-2)*sN+Xk+OV+(-2)*LU+(-2)*KV\/0<=-1+(-1)*La+2*sN+(-1)*Xk+(-1)*OV+2*LU+2*KV))
 (BMw:(0<=3+(-1)*x8+(-2)*LS+(-2)*x5+MU+Nk+(-3)*x2+Xk+OV+(-1)*x3+(-1)*sN+(-4)*Kp\/0<=-4+x8+2*LS+2*x5+(-1)*MU+(-1)*Nk+3*x2+(-1)*Xk+(-1)*OV+x3+sN+4*Kp))
 (BMx:(0<=-1+(-1)*x4+Ku+MI+(-1)*MD+x5\/0<=x4+(-1)*Ku+(-1)*MI+MD+(-1)*x5))
 (BPq:(0<=1+(-3)*KN+Xk+(-1)*x9+x5+2*x2+x6+(-2)*Lr+OV+(-1)*x3+(-1)*sN\/0<=-2+3*KN+(-1)*Xk+x9+(-1)*x5+(-2)*x2+(-1)*x6+2*Lr+(-1)*OV+x3+sN))
 (BPr:(0<=1+x2+(-1)*x3+(-1)*KN+(-1)*Xk+sN+(-1)*x8+(-1)*Lr+(-1)*OV+x4+(-1)*Ku+2*LS+MD\/0<=-2+(-1)*x2+x3+KN+Xk+(-1)*sN+x8+Lr+OV+(-1)*x4+Ku+(-2)*LS+(-1)*MD))
 (BSw:(0<=-3+3*KN+(-2)*x6+(-1)*Nk+Xk+Lr+(-1)*x8+(-1)*x2+(-1)*OV+x4+(-1)*Ku+LS\/0<=2+(-3)*KN+2*x6+Nk+(-1)*Xk+(-1)*Lr+x8+x2+OV+(-1)*x4+Ku+(-1)*LS))
 (BV4:(0<=x47+LU+(-1)*Xk+x9+x7+(-3)*KV+LS\/0<=-1+(-1)*x47+(-1)*LU+Xk+(-1)*x9+(-1)*x7+3*KV+(-1)*LS))
 (BZs:BVU KW Nb)
 (BeH:BVU LU MD)
 (Biu:(0<=-2+(-1)*Lr+LU+KN+Ku+(-1)*KL+Kp+(-1)*MI+(-1)*MD\/0<=1+Lr+(-1)*LU+(-1)*KN+(-1)*Ku+KL+(-1)*Kp+MI+MD))
 (Bnq:(0<=x47+(-4)*KN+MU+Xk+(-1)*x8+(-1)*x2\/0<=-1+(-1)*x47+4*KN+(-1)*MU+(-1)*Xk+x8+x2))
 (Bnr:(0<=-1+(-1)*MI+(-1)*x47+(-1)*LU+(-1)*KN+(-1)*Ku+KL+(-1)*Ms+MD\/0<=MI+x47+LU+KN+Ku+(-1)*KL+Ms+(-1)*MD))
 (Bns:(0<=3+(-1)*x8+(-1)*LS+x47+(-2)*x2+Kp+Ku+(-1)*MI+(-3)*KN+MU+x9+(-1)*x5+Nk+x6+OV+(-1)*x7+(-1)*sN+(-1)*MJ\/0<=-4+x8+LS+(-1)*x47+2*x2+(-1)*Kp+(-1)*Ku+MI+3*KN+(-1)*MU+(-1)*x9+x5+(-1)*Nk+(-1)*x6+(-1)*OV+x7+sN+MJ))
 (BtI:I6M LU Xk x9 x5 x6)
 (BtJ:vL KL)
 (BtK:(0<=2+(-2)*x8+(-4)*x2+Kp+(-2)*x5+4*KN+(-2)*MI+MJ+Xk+(-1)*x9+(-1)*x47+Nk+(-1)*x6+(-1)*sN\/0<=-3+2*x8+4*x2+(-1)*Kp+2*x5+(-4)*KN+2*MI+(-1)*MJ+(-1)*Xk+x9+x47+(-1)*Nk+x6+sN))
 (B7C:(0<=-3+(-1)*PK+VX+VE+(-1)*Xd+(-4)*yM+4*x2+Xk+x46+(-1)*Nk+x47+2*x5+(-1)*KN+sN+LU\/0<=2+PK+(-1)*VX+(-1)*VE+Xd+4*yM+(-4)*x2+(-1)*Xk+(-1)*x46+Nk+(-1)*x47+(-2)*x5+KN+(-1)*sN+(-1)*LU))
 (B7D:(0<=3+(-1)*x8+(-2)*x2+Kp+Ku+(-2)*KN+MD+(-1)*Xk+x9+(-1)*x5+Nk\/0<=-4+x8+2*x2+(-1)*Kp+(-1)*Ku+2*KN+(-1)*MD+Xk+(-1)*x9+x5+(-1)*Nk))
 (CE9:(0<=-1+(-1)*KN+(-1)*Ku+KL+(-1)*MI+MD\/0<=KN+Ku+(-1)*KL+MI+(-1)*MD))
 (CFA:(0<=(-2)*PK+x8+2*LS+(-4)*KN+MD+(-3)*Xk+KW+x9+x5+x2+(-1)*OV+(-1)*LU+2*sN\/0<=-1+2*PK+(-1)*x8+(-2)*LS+4*KN+(-1)*MD+3*Xk+(-1)*KW+(-1)*x9+(-1)*x5+(-1)*x2+OV+LU+(-2)*sN))
 (CFB:(0<=-2+LU+KN+Ku+(-1)*KL+Kp+(-1)*MI+(-1)*MD\/0<=1+(-1)*LU+(-1)*KN+(-1)*Ku+KL+(-1)*Kp+MI+MD))
 (CFD:(0<=x8+(-1)*LS+x2+x6+(-1)*Lr+OV+(-1)*sN+(-2)*KN\/0<=-1+(-1)*x8+LS+(-1)*x2+(-1)*x6+Lr+(-1)*OV+sN+2*KN))
 :False:=by
 have r:present (jYP x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd Xk pQ sN sO x46 x47 yM) K6:=⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,NG⟩,⟨NZ,⟨OI,OZ⟩⟩⟩,⟨⟨Pc,Nu⟩,⟨Qg,⟨OP,LQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Oc,Ot⟩,⟨O6,⟨PM,Oo⟩⟩⟩,⟨⟨Pr,PN⟩,⟨VR,⟨UW,Qo⟩⟩⟩⟩,⟨⟨⟨PT,My⟩,⟨TS,⟨NA,Vo⟩⟩⟩,⟨⟨Vg,WK⟩,⟨yk,⟨VH,Sj⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨XZ,Tw⟩,⟨Rk,⟨RC,Sl⟩⟩⟩,⟨⟨PZ,Oe⟩,⟨Rb,⟨TM,St⟩⟩⟩⟩,⟨⟨⟨Sx,r50⟩,⟨r51,⟨ZM,r53⟩⟩⟩,⟨⟨Yh,Vh⟩,⟨Ux,⟨r57,Zy⟩⟩⟩⟩⟩,⟨⟨⟨⟨ZF,Wi⟩,⟨r61,⟨lS,r63⟩⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨yU,iW⟩⟩⟩⟩,⟨⟨⟨kQ,oL⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨qJ,Zt⟩,⟨lG,⟨r77,wB⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r79,lF⟩,⟨r81,zO⟩⟩,⟨⟨r83,r84⟩,⟨r85,⟨r86,r87⟩⟩⟩⟩,⟨⟨⟨r88,r89⟩,⟨r90,⟨r91,r92⟩⟩⟩,⟨⟨r93,r94⟩,⟨r95,⟨r96,r97⟩⟩⟩⟩⟩,⟨⟨⟨⟨r98,r99⟩,⟨AEd,⟨AUs,Adu⟩⟩⟩,⟨⟨AeV,AZq⟩,⟨Af7,⟨Ajv,AcF⟩⟩⟩⟩,⟨⟨⟨AmX,Ak5⟩,⟨AcP,⟨Am3,AeJ⟩⟩⟩,⟨⟨AlZ,Ar8⟩,⟨Ar9,⟨Agm,AuN⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Atd,AuO⟩,⟨ArY,⟨A4U,A7h⟩⟩⟩,⟨⟨BDD,BDE⟩,⟨BDF,⟨BFQ,BFR⟩⟩⟩⟩,⟨⟨⟨BFS,BHe⟩,⟨BKV,⟨BKW,BKX⟩⟩⟩,⟨⟨BHf,BHg⟩,⟨BKY,⟨BMv,BMw⟩⟩⟩⟩⟩,⟨⟨⟨⟨BMx,BPq⟩,⟨BPr,⟨BSw,BV4⟩⟩⟩,⟨⟨BZs,BeH⟩,⟨Biu,⟨Bnq,Bnr⟩⟩⟩⟩,⟨⟨⟨Bns,BtI⟩,⟨BtJ,⟨BtK,B7C⟩⟩⟩,⟨⟨B7D,CE9⟩,⟨CFA,⟨CFB,CFD⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 114 Pq (bk 121 Py (bk 88 (bk 125 Q0 (bk 109 (bk 126 Q1 (bk 111 Q3 Q4)) Q6)) (bk 18 Q7 Q8)))) (load r)
theorem SZT {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri:ℤ}
 (r0:sX Mq x7)
 (r1:0<=Ms)
 (r2:Avo Ms Mq PK)
 (r3:Af3 Ms Mq PK)
 (r4:BI3 Lr Mq)
 (r5:BRA Lr Mq x5 MU)
 (r6:BGO Lr Mq x5 MU)
 (r7:Bdk NP x5)
 (r8:iX NP Lr)
 (r9:BGR NP x5 Lr)
 (NG:AxD MI NJ)
 (NZ:ABR x5 x8)
 (OI:BC2 MI RG x9)
 (OZ:Aa5 x2 LH)
 (Pc:Aa5 x3 LS)
 (Nu:BnL x4 Kp)
 (Qg:BB8 LH LU KN)
 (OP:ABR KW La)
 (LQ:AGY LH Ku)
 (Oc:ABR LH Ku)
 (Ot:ABR x9 KV)
 (O6:0<=x5)
 (PM:0<=1+MU)
 (Oo:Ar3 x5 MU Nb O9)
 (Pr:AUk x5 MU Nb O9)
 (PN:AFD PK Nb MI)
 (VR:ABe PK Nb MI)
 (UW:0<=Mq)
 (Qo:sX Mq PK)
 (PT:BC4 x7 MJ)
 (My:BHT MD Ms)
 (TS:0<=O9)
 (NA:0<=Ri)
 (Vo:ARH Nb x6 x0)
 (Vg:AXK Nb x6 x0)
 (WK:WB Nk NP)
 (yk:0<=MI)
 (VH:iX O9 NJ)
 (Sj:WB O9 NJ)
 (XZ:0<=Nk+4*x1)
 (Tw:Ap2 x2 MJ x5 x1)
 (Rk:AyP x2 MJ x5 x1)
 (RC:AmT x3 Nb MI MD x5 x1)
 (Sl:Abo x4 Nb MI RG x5 x1)
 (PZ:iX O9 x0)
 (Oe:WB O9 x0)
 (Rb:Bbf MD OV Nb)
 (TM:iX RG Ri)
 (St:FPS MJ OV x5 x6 Nb x8)
 (Sx:0<=8+2*MJ+(-2)*OV+x6+4*x8+2*x1)
 (r50:0<=5+MJ+(-1)*OV+(-1)*x5+4*x8+x1)
 (r51:BT9 MI RG x9)
 (ZM:AuK x2 LH)
 (r53:AuK x4 Kp)
 (Yh:ELo LH LU KN KL Kp LS KW La)
 (Vh:Czw LH Ku LS KL Kp x9 KV)
 (Ux:0<=-6+(-1)*MJ+MD+(-1)*OV+x6+2*x5+(-4)*x8+(-1)*KL)
 (r57:oW KN)
 (Zy:oW Ku)
 (ZF:oW KV)
 :False:=by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri)
  (ef8 (l (q (a jVp AYL))) BSo (l (q (a (a jVV Aun) jV3))) (l (o BgS (q (a (a jVs Avu) jV5)))) (l (q (a Ee7 Ctb))) (l (q (a (a (a FUL Aun) Zx) jVW))) (l (o (q (a E0L Cfb)) (q (a (a (a Gug Avu) (v 5)) jVx)))) (l (q (a FUM Zx))) Guh (l (o (q (a F5j (v 5))) Gui)) (l (o Bs5 DTr)) (l (q (a DAA AMU))) (l (q (a (a jVS ARI) BI9))) (l (q (a (v 2) BzZ))) (l (q (a (v 3) CT3))) (l (q (a E0b CAy))) (l (q (a (a DTn jVk) ASu))) H1A (l (q (a rI AY7))) (l (q (a DTn AeG))) (l (q (a COy Ae8))) Ee8 H1B (l (q (a (a (a (v 5) jVW) BN6) jV4))) (l (q (a (a (a Zx jVx) A9U) jV0))) (l (q (a FUN Aid))) (l (q (a FUO AvN))) BGX (l (q (a jVp BwG))) (l (q (a (a (k 2) AV9) jVO))) (l (q (a Dfx jVV))) BVt B65 (l (q (a (a jVd Adr) jVj))) (l (q (a (a jVw Adp) (v 0)))) (l (q (a jVy jVu))) BEE (l (q (a jV0 jV9))) (l (q (a jV4 jVv))) (l (q (a jVa A1D))) (l (q (a (a (a jV7 jVb) Aie) A1D))) (l (q (a (a (a jV8 jVO) AdO) BRK))) (l (q (a (a (a (a (a ASE jVd) AvN) jVR) AdO) BRK))) (l (q (a (a (a (a H1C jVl) ARI) (v 5)) (v 1)))) H1D Guj (l (q (a (a jVR BPl) jVw))) Guk (l (q (a (a (a (a (a (a (k 50) (m 15 jVO)) (m (-20) jVt)) Aie) (m 6 (v 6))) A9U) AMU))) (l (q (a (a (a (a (a (k 8) Asx) BXu) (v 6)) FUP) Avt))) (l (q (a (a (a (a (a (k 5) jVO) jV1) Zx) FUP) (v 1)))) (l (q (a (a jVl AL2) BDA))) (l (q (a sC Bsy))) (l (q (a jVY CAy))) (l (o (q (a (a (a rI jVL) AVF) jVh)) (q (a (a (a F5k YL) AYs) jVh)))) (l (o (q (a (a (a rI AY7) tG) jVh)) (q (a (a (a F5k (v 9)) Aah) jVh)))) (l (q (a (a (a (a (a (a (a A6s jVb) jVU) jV1) (v 6)) Aie) Dfy) jVi))) CJV DTu DTk)
  (d 54 (d 55 (d 57 (d 10 (d 3 (d 58 JCo JCp) (d 58 JCq JCr)) (d 3 JCs (jU 4262415 0x30f3d13d1d153005725e4d45c))) (d 58 (d 3 (d 10 JCo JCs) JCq) (d 3 (d 10 JCp JCs) JCr))) (d 3 (d 59 JCt (d 9 (d 10 JCu JCs) (d 10 JCv JCs))) (d 59 JCw JCx))) (d 55 (d 58 (d 3 (d 10 JCo (d 9 JCy (d 6 (jU 7475614 0x3c9fa7e3814dc78f2e0c8003a40f873610539848a727f3a7f3402056904) JCz))) (uWH 0x15f55e2be15bc49fc31d468f34634ae6044a557029555f98aeadff1224)) (d 3 (d 10 JCp (d 9 JCy (d 6 (jU 8589723 rZ) JCz))) (jU 8554908 0xf8d9e78af54a4b5a88d19cea300a4eea6754a930feff3a3ea55eb906383ffc6b0fe))) (d 59 (d 3 JCt JCw) (d 3 (d 10 (d 9 JCu JCv) (d 9 (jU 6394265 (MH iZ 162 0x201 45 0x3589)) (d 6 (jU 8589723 (MH rZ 241 0x801 67 0xc089)) (uKy 0x1f0fad7638e58281c41e19a0fa6e0493f769f98041547c)))) JCx))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,NG⟩⟩,⟨⟨NZ,OI⟩,⟨OZ,Pc⟩⟩⟩⟩,⟨⟨⟨Nu,⟨Qg,OP⟩⟩,⟨⟨LQ,Oc⟩,⟨Ot,O6⟩⟩⟩,⟨⟨⟨PM,Oo⟩,⟨Pr,PN⟩⟩,⟨⟨VR,UW⟩,⟨Qo,PT⟩⟩⟩⟩⟩,⟨⟨⟨⟨My,⟨TS,NA⟩⟩,⟨⟨Vo,Vg⟩,⟨WK,yk⟩⟩⟩,⟨⟨⟨VH,Sj⟩,⟨XZ,Tw⟩⟩,⟨⟨Rk,RC⟩,⟨Sl,PZ⟩⟩⟩⟩,⟨⟨⟨Oe,⟨Rb,TM⟩⟩,⟨⟨St,Sx⟩,⟨r50,r51⟩⟩⟩,⟨⟨⟨ZM,r53⟩,⟨Yh,Vh⟩⟩,⟨⟨Ux,r57⟩,⟨Zy,ZF⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SZU {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri:ℤ}
 (r0:AFD x7 NJ x9)
 (r1:ARU x7 NJ x9)
 (r2:sX NJ KW)
 (r3:0<=Ms)
 (r4:Avo Ms NJ PK)
 (r5:Af3 Ms NJ PK)
 (r6:BI3 Lr NJ)
 (r7:BRA Lr NJ x7 MJ)
 (r8:BGO Lr NJ x7 MJ)
 (r9:Bdk NP x7)
 (NG:BGR NP x7 Lr)
 (NZ:ABR x7 LH)
 (OI:BC2 MU RG LS)
 (OZ:Aa5 x5 Kp)
 (Pc:ABR LU Ku)
 (Nu:ABR LS KV)
 (Qg:0<=LU+Kp+LS+(-2)*KL)
 (OP:Ecy LU Kp LS KL)
 (LQ:0<=1+MJ)
 (Oc:AUk x7 MJ Nb O9)
 (Ot:AFD PK Nb MU)
 (O6:ABe PK Nb MU)
 (PM:0<=NJ)
 (Oo:sX NJ PK)
 (Pr:BC4 KW MD)
 (PN:BHT Mq Ms)
 (VR:0<=O9)
 (UW:0<=Ri)
 (Qo:ARH Nb x8 x0)
 (PT:WB Nk NP)
 (My:0<=MU)
 (TS:0<=3+x2+MD)
 (NA:0<=Nk+4*x1)
 (Vo:0<=RG)
 (Vg:Ap2 x4 MD x7 x1)
 (WK:AyP x4 MD x7 x1)
 (yk:Ahc x5 Nb MU Mq x7 x1)
 (VH:AmT x5 Nb MU Mq x7 x1)
 (Sj:Acp x3 Nb MU x2 x7 x1)
 (XZ:Abo x6 Nb MU RG x7 x1)
 (Tw:Aa4 x4 x5)
 (Rk:WB O9 x0)
 (RC:Bbf Mq OV Nb)
 (Sl:iX RG Ri)
 (PZ:FPT MD OV x7 x8 Nb LH)
 (Oe:0<=2*MD+(-2)*OV+x8+4*LH+2*x1)
 (Rb:0<=1+MD+(-1)*OV+(-1)*x7+4*LH+x1)
 (TM:BT9 MU RG LS)
 (St:AuK x3 KN)
 (Sx:AuK x6 La)
 (r50:Czw LU Ku Kp MI La LS KV)
 (r51:(0<=LU+Kp+LS+(-2)*KL+MI\/0<=(-1)*KN+Kp+LS+(-2)*KV+MI))
 (ZM:0<=-5+(-1)*MD+Mq+(-1)*OV+x8+2*x7+(-4)*LH+(-1)*MI)
 (r53:oW KV)
 :False:=by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri)
  (ef2 (l (q (a (a (v 7) jV9) AM2))) (l (q (a (a B63 jVv) jV6))) (l (q (a jV9 ANQ))) BSo (l (q (a (a jVV BI8) jV3))) (l (o BgS (q (a (a jVs BMm) jV5)))) (l (q (a Ee7 DTY))) (l (q (a (a (a FUL BI8) kH) jVO))) (l (o (q (a E0L Dfz)) (q (a (a (a Gug BMm) (v 7)) jVb)))) (l (q (a FUM kH))) (l (o (q (a F5j (v 7))) Gui)) (l (q (a B63 ANR))) (l (q (a (a jVW ARI) CT3))) GuX (l (q (a BzX AeG))) (l (q (a DAG Ae8))) (l (q MfD)) (l (q (a (a (a BzX jVq) jVN) Ab8))) (l (q CZk)) (l (q (a (a (a kH jVb) A9U) jV0))) (l (q (a FUN Ahn))) (l (q (a FUO A0Z))) BAS (l (q (a jV9 BwG))) (l (q (a Df0 jVU))) (l (q (a H1E jVV))) BVt B65 (l MfE) (l (q (a jVy jVu))) BSp (l (q (a H1F jVU))) (l (q (a jVa A1D))) CUA (l (q (a (a (a Acu jVR) AYL) A1D))) (l (q (a (a (a AYM jVU) AV9) BRK))) (l (q (a (a (a (a (a Aie jVw) Ahn) jVf) AYL) A1D))) (l (q (a (a (a (a (a AdO jVd) A0Z) jVp) AV9) BRK))) (l (q (a (a (a (a (a (v 3) jVw) Ahn) sC) (v 7)) Avt))) (l (q (a (a (a (a (a (v 6) jVw) jVx) ARI) (v 7)) (v 1)))) Ds4 Guj (l (q (a (a jVp BPl) jVw))) Guk (l (q (a (a (a (a (a (a (k 48) (m 15 jVU)) (m (-20) jVt)) AYL) (m 6 (v 8))) A9U) ANR))) (l (q (a (a (a (a Am0 BXu) (v 8)) Bsy) Avt))) (l (q (a (a (a (a CUB jV1) kH) Bsy) (v 1)))) (l (q (a (a jVx AL2) B26))) (l (q (a jVP BwF))) Eew (l (o (q (a (a (a jVL AY7) vW) jVS)) (q (a (a (a F5b tG) Aah) jVS)))) (l (o (q (a MfD jVS)) (q (a (a (a H0K tG) Aah) jVS)))) (l (q (a (a (a (a (a (a (a AwY jVR) jVf) jV1) (v 8)) AYL) BzZ) jVl))) DTk)
  (d 50 (d 40 (d 5 (s 3 11 19 0x100601a01012d410c31321063108a192006f48c11b800405fe9bd) (d 10 (s 3 10 24 0x9064340da04806206432024e0021212a08844c881e07b90091a000c22912) (d 8 (s 2 9 25 0x101819cd70801104424052801102501c20c703019c008320028187482) (s 2 9 25 0xe17198d407011034240528010e2441a1cc682c19b807300028186c72)))) (d 51 (d 10 (jU 8557073 0x1ce39d323a32e711613d39a525045a656e4241cebcdc52b) (d 5 (d 8 (uOq 0xf0f483b87864321210795838442020f5e011123a42) (jU 4229525 0xf3e4eeb1c799450732a5223ede0c5965)) (uZb 0x1b89ce7977a70d8d02532e9b78c0dbf0a284f704bfbe46e))) (d 10 (jU 8393240 0xe71cc7347171409ca1f0574701c4ae1d0711d1f1586c8c239cc730e5e8076b) (d 8 (uQr 0x12f12e25d9135a23091521cc8488cf9254a7f7a9d01525c4b84b70338393ea) (jU 10686875 0xbbc2ee1776e232d20a910d69f9b85c5f4e8b8ba0d6a535ed3bc09b8bb85dc176c351d2eafda))))) (d 40 (d 5 (d 53 (uK5 0x1fc3f4fce78e413b094233a804666692bc65c54159fde576f97) (uS4 0xfe1fa7e3a7204ec2508c74820fa924ab865e8526e1c2edd97)) (d 53 (jU 9638298 0x2df16f56f2d368b4865350cf2b16900aa9a4699eda1b1b9ed8e472adf6d30fddb5ba) (jU 9638298 0x5be2deade5aad2194d433cac5a402a92ded499eda1b1b9ed8e4729da2d10fddb5ba))) (d 5 (d 10 (uGV 0x607006281d018100308c502602d16182680a960b58130c00b815) (d 8 (uaD 0x3bdef3a9cdf623b88e74b8c4f429283ba963c2bcea2abbde9f714549e95e) (uaD 0x7f5fc7ad9eb67c6c3c9cb4bc29287cd02455350aa7f5e63c51524aaa))) (jU 7508377 0x11ec791593d8447062250426295d475a1a15df5151551ec4dbdea4e15e))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩,⟨⟨⟨⟨UW,⟨Qo,PT⟩⟩,⟨My,⟨TS,NA⟩⟩⟩,⟨⟨Vo,⟨Vg,WK⟩⟩,⟨⟨yk,VH⟩,⟨Sj,XZ⟩⟩⟩⟩,⟨⟨⟨Tw,⟨Rk,RC⟩⟩,⟨⟨Sl,PZ⟩,⟨Oe,Rb⟩⟩⟩,⟨⟨TM,⟨St,Sx⟩⟩,⟨⟨r50,r51⟩,⟨ZM,r53⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem CdR {a0 a1:ℤ}:ABR (((a0-a1)/4)) ((((((a0-a1)/4)))/2)):=by omega
private theorem DFy {a0 a1:ℤ}:AGY (((a0-a1)/4)) ((((((a0-a1)/4)))/2)):=by omega
private theorem Dot {a0 a1:ℤ}:oW ((((((a0-a1)/4)))/2)):=by omega
private theorem EJZ {a0 a1:ℤ}:BB8 (((a0)/4)) (((a1)/4)) ((((((a0)/4))+(((a1)/4)))/2)):=by omega
private theorem EJa {a0 a1 a2 a3 a4 a5:ℤ} (h:((((-((a0/4)%2))-(a1/4))<=a2)\/((((a3/4)-(a1/4))-(((a4-a5)/4)%2))<=a2))):Czw (((a0)/4)) ((((((a0)/4)))/2)) (((a1)/4)) a2 (((a3)/4)) (((a4-a5)/4)) ((((((a4-a5)/4)))/2)):=by omega
private theorem D3R {a0 a1:ℤ}:AOl (((a0-a1)/4)):=by omega
private theorem EaT {a0 a1 a2 a3 a4 a5 a6:ℤ} (h:(((-(((a0/4)+(a1/4))%2))<=a2)\/((((a3/4)-(a4/4))-(((a5-a6)/4)%2))<=a2))):ELo (((a0)/4)) (((a1)/4)) ((((((a0)/4))+(((a1)/4)))/2)) a2 (((a3)/4)) (((a4)/4)) (((a5-a6)/4)) ((((((a5-a6)/4)))/2)):=by omega
private theorem Kj {a0 a1 a2 a3:ℤ}:0<=(((a0)/4))+(((a1)/4))+(((a2-a3)/4))+(-2)*((((((a0)/4))+(((a1)/4))+(((a2-a3)/4)))/2)):=by omega
private theorem L5 {a0 a1 a2 a3:ℤ}:Ecy (((a0)/4)) (((a1)/4)) (((a2-a3)/4)) ((((((a0)/4))+(((a1)/4))+(((a2-a3)/4)))/2)):=by omega
private theorem FLY {a0 a1:ℤ}:vL ((((((a0-a1)/4)))/2)):=by omega
private theorem FtR {a0 a1:ℤ}:0<=(((a0)/4))+(((a1)/4))+(-2)*((((((a0)/4))+(((a1)/4)))/2)):=by omega
private theorem GeK {a0 a1:ℤ}:oW ((((((a0)/4))+(((a1)/4)))/2)):=by omega
private theorem GeL {a0 a1:ℤ}:BA7 (((a0-a1)/4)):=by omega
private theorem MM {a0 a1 a2 a3 a4 a5:ℤ} (h:(((-((((a0/4)+(a1/4))+((a2-a3)/4))%2))<=a4)\/((((a1/4)-(a5/4))-(((a2-a3)/4)%2))<=a4))):Fyo (((a0)/4)) (((a1)/4)) (((a2-a3)/4)) ((((((a0)/4))+(((a1)/4))+(((a2-a3)/4)))/2)) a4 (((a5)/4)) ((((((a2-a3)/4)))/2)):=by omega
private theorem MN {a0 a1 a2 a3 a4 a5:ℤ} (h:(((-((((a0/4)+(a1/4))+((a2-a3)/4))%2))<=a4)\/((((a5/4)-(a1/4))-(((a2-a3)/4)%2))<=a4))):(0<=(((a0)/4))+(((a1)/4))+(((a2-a3)/4))+(-2)*((((((a0)/4))+(((a1)/4))+(((a2-a3)/4)))/2))+a4\/0<=(-1)*(((a5)/4))+(((a1)/4))+(((a2-a3)/4))+(-2)*((((((a2-a3)/4)))/2))+a4):=by omega
private theorem MP {a0 a1 a2 a3:ℤ}:Hoy (((a0)/4)) (((a1)/4)) (((a2-a3)/4)) ((((((a0)/4))+(((a1)/4))+(((a2-a3)/4)))/2)):=by omega
private theorem HgJ {a0 a1:ℤ}:Ar2 (((a0-a1)/4)) ((((((a0-a1)/4)))/2)):=by omega
private theorem HgK {a0:ℤ}:CAH (((a0)/4)):=by omega
private theorem HgL {a0:ℤ}:BVU (((a0)/4)) ((((((a0)/4)))/2)):=by omega
theorem Rny {zF zH zQ zR zT zU zX zY NN za zb zd ze YM zg Ki zh zi zk zl zm zo NQ zs NC zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (OZ:(zy>=0))
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oc:AaU zQ zd Ki)
 (Ot:(((NC-zm)<((zm+1)/2))->((((NC-zm)-zi)-za)=(2*zR))))
 (O6:Bbc zm NC zi za zR)
 (PM:BIz zo zg za zR NC zm zQ)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (PN:((zs>0)->((zs<=(max ((-LO)-zR) ((-Ki)-zT)))/\((4*zs)<=(max (NQ-(4*LO)) ((-zF)-(4*zT)))))))
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (NA:(zs>=0))
 (VH:BiE zT zk zi)
 (Sj:B2R NQ ze zR)
 (Tw:BgD zo zg za zR NC zm ze zi zQ)
 (RC:(KQ>=0))
 (Sl:AYp zg KQ)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Yh:AYp Ki LO)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r66:(((((((((2*zk)-(2*zs))+(2*za))+(1*zd))-(2*(za%2)))+(8*zi))-(8*zb))+(2*zR))>=0))
 (iW:(((((((((1*zk)-(1*zs))+(1*za))-(2*(za%2)))+(5*zi))-(4*zb))+(1*zR))+(1*zH))>=0))
 (r73:(((zg-KQ)%4)=0))
 (qJ:(((zR-zT)%4)=0))
 (Zt:((zX%4)=0))
 (lG:((zY%4)=0))
 (r77:((zU%4)=0))
 (wB:((NN%4)=0))
 (lF:(((-(((zX/4)+(zU/4))%2))<=YM)\/((((NN/4)-(zY/4))-(((zR-zT)/4)%2))<=YM)))
 (r81:((((-((zX/4)%2))-(zY/4))<=YM)\/((((NN/4)-(zY/4))-(((zg-KQ)/4)%2))<=YM)))
 (r83:(((-((((zX/4)+(zU/4))+((zR-zT)/4))%2))<=YM)\/((((zU/4)-(zY/4))-(((zR-zT)/4)%2))<=YM)))
 (r84:(((-((((zX/4)+(zY/4))+((zg-KQ)/4))%2))<=YM)\/((((zU/4)-(zY/4))-(((zg-KQ)/4)%2))<=YM)))
 :0<=(((((((((0+(1*zk))+((-1)*zl))+(1*zs))+((-1)*zd))+((-2)*(za%2)))+(5*zi))+((-1)*zb))+((-1)*zH))+(1*YM)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let XQ:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let ALA:ℤ:=(max (-LO-zR) (-Ki-zT))
  let Acz:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact SZQ (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AL0) (LS:=AK3) (LU:=AJZ) (Kp:=AIu) (KN:=ASM) (La:=ANv) (Ku:=AJD) (KV:=ANw) (KL:=AKZ) (MI:=AaS) (MU:=AeQ) (MJ:=Acg) (MD:=ASf) (Mq:=YM) (NJ:=zg) (Ms:=Ki) (Lr:=zh) (NP:=zk) (Nb:=zl) (Nk:=zm) (OV:=XL) (PK:=sZ) (O9:=oE) (RG:=XQ) (Ri:=tF) (TU:=ALA) (TG:=Acz) (VE:=zo) (VX:=NQ) (Xa:=zs) (Xd:=NC) (Xk:=zy) (pQ:=KQ) (sN:=LO)
   Ar6
   om5
   AyY
   A0a
   Agk
   BBK
   A8l
   A1H
   As2
   Aqk
   Aak
   CHQ
   CjS
   CHR
   Dbx
   CqZ
   CHS
   Bmk
   BMp
   AvQ
   Bu6
   Bu7
   BOE
   om2
   om0
   BKT
   BKT
   AsX
   AsX
   AsX
   AsX
   FtR
   EJZ
   DFy
   CdR
   DQb
   CHT
   DFy
   CdR
   Kj
   L5
   Kj
   L5
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BeB O6)
   (Dby Oo)
   (CHU Oo)
   (AY8 Pr)
   (AvR PN)
   (BV1 PN)
   Qo
   NA
   (BHb VH)
   (Doi Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BAW St)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (Cqa Sx)
   (ArX Sx)
   (AxK Yh)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (OB iW)
   (BV2 r73)
   (BV2 qJ)
   (Avw Zt)
   (Avw lG)
   (Avw r77)
   (Avw wB)
   (EaT lF)
   (EJa r81)
   (MM r83)
   (MN r84)
   (OB no)
   MP
   om6
   GeK
   CR1
   AbB
   Dbz
   BMr
   Dot
   EI9
   Bu8
   EuA
   CXN
   FLY
   Dot
   (OA)
   D3R
   Bml
   FLY
   (OA)
   (OA)
   (OA)
   HgJ
   (OA)
   (OA)
   (OA)
   EJA
   (OA)
   (OA)
   (OA)
   (OA)
   MP
   om8
   HgK
   GeL
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   AbB
   (OA)
   (OA)
   BOF
   (OA)
   AbB
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   HgK
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   B5T
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AV3:ℤ:=(if 0<Ki then 1 else 0)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  exact SZR (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=oR) (KW:=AL0) (LH:=AK3) (LS:=AJZ) (LU:=AIu) (Kp:=ASM) (KN:=ANv) (La:=AJD) (Ku:=ANw) (KV:=AKZ) (KL:=AaS) (MI:=AeQ) (MU:=Acg) (MJ:=YM) (MD:=zg) (Mq:=Ki) (NJ:=zh) (Ms:=zk) (Lr:=zl) (NP:=zm) (Nb:=AbR) (Nk:=AV3) (OV:=XL) (PK:=XQ) (O9:=tF) (RG:=zo) (Ri:=NQ) (TU:=zs) (TG:=NC) (VE:=zy) (VX:=KQ) (Xa:=LO)
   Ar6
   om5
   AyY
   A0a
   Agk
   BV3
   Bbv
   BOG
   Bj2
   Bhl
   BOH
   Azp
   A16
   om0
   BKT
   C7Y
   AsX
   BpE
   AsX
   BpE
   AsX
   BpE
   AsX
   BpE
   FtR
   EJZ
   DFy
   CdR
   DQb
   CHT
   DFy
   CdR
   Kj
   L5
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (BFN Ot)
   (BPo Oo)
   (AY8 Pr)
   Qo
   (Bu9 My)
   (Bj3 My)
   (BOI My)
   NA
   (BHb VH)
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BAW St)
   (Cqa Sx)
   (ArX Sx)
   (AxK Yh)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (OB r66)
   (OB iW)
   (BV2 qJ)
   (Avw Zt)
   (Avw lG)
   (Avw r77)
   (Avw wB)
   (EJa r81)
   (MM r83)
   (OB no)
   Bu8
   om6
   Dbz
   B5T
   BMr
   Bml
   D3B
   Dot
   EI9
   EuA
   Bml
   (OA)
   MP
   CXN
   (OA)
   Db0
   (OA)
   Dbz
   Dot
   BOF
   om8
   (OA)
   AbB
   Bml
   FLY
   (OA)
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let XQ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let ALA:ℤ:=(max (-LO-zR) (-Ki-zT))
  let Acz:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AV3:ℤ:=(if 0<Ki then 1 else 0)
  let Aue:ℤ:=(max (0) (NC-oR-za-1+0))
  let AGE:ℤ:=((1+Aue)/2)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact SZS (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGE) (LS:=AL0) (LU:=AK3) (Kp:=AJZ) (KN:=AIu) (La:=ASM) (Ku:=ANv) (KV:=AJD) (KL:=ANw) (MI:=AKZ) (MU:=AaS) (MJ:=AeQ) (MD:=Acg) (Mq:=ASf) (NJ:=AQL) (Ms:=YM) (Lr:=zg) (NP:=Ki) (Nb:=zh) (Nk:=zk) (OV:=zl) (PK:=zm) (O9:=AbR) (RG:=AV3) (Ri:=Aue) (TU:=XL) (TG:=oE) (VE:=XQ) (VX:=tF) (Xa:=ALA) (Xd:=Acz) (Xk:=zo) (pQ:=NQ) (sN:=zs) (sO:=NC) (x46:=zy) (x47:=KQ) (yM:=LO)
   Ar6
   om5
   AyY
   Agk
   Aak
   Aal
   BV3
   Bbv
   BOG
   Bj2
   Bhl
   BOH
   Bmk
   BMp
   AvQ
   Bu6
   Bu7
   BOE
   A16
   Azp
   A16
   Cqb
   Db1
   CjT
   CjU
   FKw
   om2
   om0
   BKT
   BKT
   AsX
   AsX
   AsX
   AsX
   FtR
   EJZ
   DFy
   CdR
   DQb
   CHT
   DFy
   CdR
   Kj
   L5
   Kj
   L5
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om1 Oc)
   (BFN Ot)
   (Aam PM)
   (D3C Oo)
   (BPo Oo)
   (AY8 Pr)
   (AvR PN)
   (BV1 PN)
   Qo
   (Bu9 My)
   (Bj3 My)
   (BOI My)
   NA
   (BHb VH)
   (BJF Sj)
   (CjV Tw)
   RC
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BAW St)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (Cqa Sx)
   (ArX Sx)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (OB r66)
   (BV2 r73)
   (BV2 qJ)
   (Avw Zt)
   (Avw lG)
   (Avw r77)
   (Avw wB)
   (EaT lF)
   (EJa r81)
   (MM r83)
   (MN r84)
   (OB no)
   (OA)
   EJB
   (OA)
   BeD
   (OA)
   (OA)
   (OA)
   om6
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   HgL
   (OA)
   Dot
   IvZ
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  exact SZT (x0:=zF) (x1:=zR) (x2:=zX) (x3:=zY) (x4:=NN) (x5:=za) (x6:=zd) (x7:=oR) (x8:=AL0) (x9:=AK3) (KW:=AJZ) (LH:=AIu) (LS:=ASM) (LU:=ANv) (Kp:=AJD) (KN:=ANw) (La:=AKZ) (Ku:=AaS) (KV:=AeQ) (KL:=YM) (MI:=zg) (MU:=zh) (MJ:=zk) (MD:=zl) (Mq:=zm) (NJ:=AbR) (Ms:=XL) (Lr:=XQ) (NP:=tF) (Nb:=zo) (Nk:=NQ) (OV:=zs) (PK:=NC) (O9:=zy) (RG:=KQ) (Ri:=LO)
   om5
   AyY
   A0a
   Agk
   BMs
   BSs
   BHc
   BgW
   Bbw
   BHd
   A16
   om0
   BKT
   AsX
   AsX
   BpE
   EJZ
   CdR
   DQb
   CHT
   CdR
   r5
   (A5x r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (BFO NZ)
   (Bbx OI)
   OZ
   OP
   (om9 LQ)
   (AdS LQ)
   (BJG Oo)
   Qo
   (Bu9 My)
   (Bj3 My)
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Am2 Oe)
   (AcD TM)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (FsH r61)
   (OB r66)
   (OB iW)
   (BV2 r73)
   (Avw Zt)
   (Avw wB)
   (EaT lF)
   (EJa r81)
   (OB no)
   GeK
   EI9
   Dot
 .let WQ:ℤ:=((za+1-1-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact SZU (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=WQ) (KW:=oR) (LH:=AL0) (LS:=AK3) (LU:=AIu) (Kp:=ASM) (KN:=ANv) (La:=AJD) (Ku:=AaS) (KV:=AeQ) (KL:=ASf) (MI:=YM) (MU:=zg) (MJ:=zh) (MD:=zk) (Mq:=zl) (NJ:=zm) (Ms:=XL) (Lr:=XQ) (NP:=tF) (Nb:=zo) (Nk:=NQ) (OV:=zs) (PK:=NC) (O9:=zy) (RG:=KQ) (Ri:=LO)
   EJC
   EZ1
   om5
   AyY
   A0a
   Agk
   BMs
   BSs
   BHc
   BgW
   BHd
   om0
   BKT
   AsX
   CHT
   CdR
   Kj
   L5
   (A5x r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (BFO NZ)
   (Bbx OI)
   OZ
   OP
   (om9 LQ)
   (BJG Oo)
   Qo
   (BpF VH)
   (BJF Sj)
   RC
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (AcD TM)
   (BAW St)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (FsI r61)
   (OB r66)
   (OB iW)
   (BV2 r73)
   (Avw r77)
   (Avw wB)
   (EJa r81)
   (MN r84)
   (OB no)
   Dot
private abbrev Lw:=(s 6 12 14 0x3bc8265c260105028f1c01c43883442c52812a72c4)
private abbrev O2:=(d 214 (s 7 12 15 0x403f05c5d7840a0780784f0210010578399b60710b984) (s 7 12 13 0xb0915d502601195b03104b00602083a0951ff18))
private abbrev N0:=(s 6 13 15 0x2af1f563caa822a00710a872a70e0c90a3811c00248626484)
private abbrev Lx:=(s 6 13 14 0x1578fab1e554115003902a70e0c90a3811c00248626484)
private abbrev K4:=(s 7 10 3 0xe482ce1)
private abbrev On:=(d 152 (s 6 12 18 0x5373822a7e0314a7043853083001811c43020c00c551c3822c70d0) (s 6 12 17 0x1373820a7e030552082001011c11c220208024511c382147250))
private abbrev K8:=(s 7 9 5 0x10c6e212d281)
private abbrev N1:=(s 6 12 18 0xe00f00282284172c2e1611c27017893c33c43d33807019133c2781)
private abbrev K9:=(s 7 9 5 0x10b51a46fe98)
private abbrev L9:=(s 7 9 5 0x10b5a49ddc81)
private abbrev LC:=(s 7 10 4 0x3920b244cf)
private abbrev N2:=(s 6 12 19 0x2822841607ba4012016011610421017893c33c07833d3080101c133c4)
private abbrev N4:=(s 6 10 15 0x106696be4048f2248511a0960d40a0d56e4d44)
private abbrev M5:=(s 7 11 15 0x819aff0440243c8490510d02581a80a06aa941501)
private abbrev N5:=(s 7 14 24 0x3814800440045ec401003780430e1c120050c1418904001024009103460230326504090408108460a301)
private abbrev P9:=(d 109 (d 210 LC K4) (s 7 13 21 0x12dfe01400cc15604580821ce0a3811023026406980901a60412240d0408219305201))
private abbrev P5:=(d 212 (d 112 P9 (s 7 11 14 0x20020210a5508209712a8348210010229c81201)) (s 7 12 16 0x8032e6110095809303400703400081313c0a281286402301))
private abbrev P6:=(s 6 14 25 0x30518010800c91aad40413010e38184601418308040c1042cc02420cec06a0c8c7202420108002019a4cec4)
private abbrev P7:=(s 7 14 23 0x4004c002595814805144d0051414286380808002088024c0d1808c0cd9408071070208088460a301)
private abbrev K5:=(s 6 8 3 0xb7544d)
private abbrev N6:=(s 6 12 14 0x8043805e460104e34b1c01c73833442c528129e2c4)
private abbrev P8:=(d 133 (d 127 (s 6 12 18 jY) N6) (s 6 10 17 0x20020e8628047210407208340147a11c2701dd821c4))
private abbrev K2:=(s 7 8 2 0x80fe)
private abbrev LI:=(s 6 11 14 0x2423a728fc11c018d3986084018520245484184)
private abbrev N7:=(s 5 12 17 oK)
private abbrev N8:=(s 5 11 19 0x141ca1281390a20c420558821e622603125083014c3046644194e)
private abbrev N9:=(d 130 (d 90 K5 (s 5 11 18 0x10324109a4648086610c4a920122042711221222401f604064)) (s 7 10 3 0x9e94092))
private abbrev MT:=(s 6 12 15 0xb02123ec268118d48ab00602081b04a04482446041063)
private abbrev MZ:=(s 5 14 18 0x2828a080848c61900054105140870f20a02140804124243c20c980a102d090e)
private abbrev K7:=(s 6 9 8 0x20110885d8c900e24e)
private abbrev LP:=(s 5 9 13 0x4221128843a88120842424888ba4e)
private abbrev NL:=(d 128 (s 5 9 16 0x81d1546bd420889eaa51189c944512ec424e) (s 5 10 18 0x40d4528cbca0084088462a0aa2886239144288bb0844e))
private abbrev Nn:=(d 129 (s 5 10 18 0x81ac29098a5f4251008672a40788e1710c4189ce43d8d) (s 5 11 19 0x819612423145970b825380218e52403c4384e20c40c47388798d))
private abbrev Nr:=(d 128 (s 5 12 17 0x5032c0c445426005c763c30102e5c85425a03a70c407e14128e) (s 5 13 19 0x140c580c442a11800b8e633c040c040486092e41508b403a706201f828228e))
private abbrev L6:=(s 6 8 14 0x818a744740434344408244515c5b)
private abbrev Mc:=(s 6 13 21 tY)
private abbrev Lq:=(s 6 12 20 0x43c2b08d30060118330210330348028404f18030118008011761a081101)
private abbrev Nt:=(d 161 Mc (d 161 Lq (s 6 11 22 0x40043c561348030118640c41103480510278c0202400200850a2c6820881)))
private abbrev Md:=(s 6 13 21 (KB tY 164 0x1))
private abbrev Mo:=(s 6 9 18 0x203068010968874021901058120ca4c1429513281)
private abbrev L7:=(s 6 11 15 yG)
private abbrev L8:=(s 6 11 17 (KB yG 99 0x707805430c2bc5490a09c9))
private abbrev LR:=(s 6 11 17 0x403703804819ed08c61d0110730ab00e518919823d0111b)
private abbrev Ls:=(s 6 11 13 0xaf402a3c238428083182108450909c4091b)
private abbrev Lg:=(s 6 11 14 0x28118285641c272852044148098018a4a88029e)
private abbrev Ln:=(s 6 11 16 0x1048ad838d050760842d80604112c2509504a6041f9b)
private abbrev Mp:=(s 6 12 20 0x5020843a14091481051c13c28008c40438c03411053ce3c23d81401c295b)
private abbrev Lo:=(s 6 11 17 yH)
private abbrev Mr:=(s 6 11 16 (KB yG 78 0x1c2a8618578a92149498c1c43))
private abbrev Nz:=(d 161 (s 6 12 23 0x43b2b08d3005811833021000823033c020404f180301180040183053582097041181) (s 6 12 24 0x100083b2b08d2005811832031822033c020408f180201200040183041091582097041181))
private abbrev Mx:=(s 6 12 22 qY)
private abbrev O0:=(d 164 (s 6 10 17 0x100419ab138c130dc2315c011dc4624c23604030a5b) (d 123 Ls (s 6 12 18 0x5004416a67091481c73c2e008c43838c05011d43c23c904e14381b)))
private abbrev M8:=(s 6 11 15 0x100dc19033da1390110730ab00e518919823d0111b)
private abbrev M9:=(s 6 11 17 (KB yH 165 0x2807))
private def K3 (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem OpW {OR zF zH zQ zR zT zU zX zY NN za zb zd ze YM zg Ki zh zi zk zl zm zo NQ zs NC zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (BC6:zl%2=zF)
 (dji:0<=zd+zi)
 (C6k:0<zm->za+ze-zi<zm->(za+ze-zi-zm)%2=0)
 (Bir:0<=zF)
 (ABU:zo+zg-za-zR-(max 0 (NC-(zm+1)/2-za)+1)/2<=zQ)
 (AKp:K3 zX zY 0)
 (Aqj:zk%2=0)
 (Bu5:0<=KQ)
 (eqQ:zQ=zd+2*Ki)
 (Ajo:NQ=max (za+3*zi) (max (4*zm+4*zi-ze) (2*zm+za+2*zi-zh)))
 (AIn:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<Ki then 1 else 0))
 (ATh:K3 zU NN zY)
 (ABf:0<=zT+zk+3*zi)
 (u75:zU=zo+2*zg+zT-za-2*zR)
 (Jfg:0<=za)
 (eqA:za+zh=2*zo+zy)
 (mX:-(NQ+1)<=4*zT)
 (BXE:zb=1->za=0\/0<zm->zm+1<=zk+2*zi)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (OZ:(zy>=0))
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oc:AaU zQ zd Ki)
 (Ot:(((NC-zm)<((zm+1)/2))->((((NC-zm)-zi)-za)=(2*zR))))
 (O6:Bbc zm NC zi za zR)
 (PM:BIz zo zg za zR NC zm zQ)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (PN:((zs>0)->((zs<=(max ((-LO)-zR) ((-Ki)-zT)))/\((4*zs)<=(max (NQ-(4*LO)) ((-zF)-(4*zT)))))))
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (NA:(zs>=0))
 (VH:BiE zT zk zi)
 (Sj:B2R NQ ze zR)
 (Tw:BgD zo zg za zR NC zm ze zi zQ)
 (RC:(KQ>=0))
 (Sl:AYp zg KQ)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Yh:AYp Ki LO)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r66:(((((((((2*zk)-(2*zs))+(2*za))+(1*zd))-(2*(za%2)))+(8*zi))-(8*zb))+(2*zR))>=0))
 (iW:(((((((((1*zk)-(1*zs))+(1*za))-(2*(za%2)))+(5*zi))-(4*zb))+(1*zR))+(1*zH))>=0))
 (r73:(((zg-KQ)%4)=0))
 (qJ:(((zR-zT)%4)=0))
 (Zt:((zX%4)=0))
 (lG:((zY%4)=0))
 (r77:((zU%4)=0))
 (wB:((NN%4)=0))
 (lF:(((-(((zX/4)+(zU/4))%2))<=YM)\/((((NN/4)-(zY/4))-(((zR-zT)/4)%2))<=YM)))
 (r81:((((-((zX/4)%2))-(zY/4))<=YM)\/((((NN/4)-(zY/4))-(((zg-KQ)/4)%2))<=YM)))
 (r83:(((-((((zX/4)+(zU/4))+((zR-zT)/4))%2))<=YM)\/((((zU/4)-(zY/4))-(((zR-zT)/4)%2))<=YM)))
 (r84:(((-((((zX/4)+(zY/4))+((zg-KQ)/4))%2))<=YM)\/((((zU/4)-(zY/4))-(((zg-KQ)/4)%2))<=YM)))
 :0<=(((((((0+(7*zk))+((-4)*zl))+(2*za))+((-6)*zd))+((-12)*(za%2)))+(33*zi))+((-1)*zb)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let XQ:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let ALA:ℤ:=(max (-LO-zR) (-Ki-zT))
  let Acz:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact Gap74.uci (b 25 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l oR) (l AL0))))) (b 18 (b 15 (b 13 (l AK3) (b 14 (l AJZ) (l AIu))) (b 16 (l ASM) (b 17 (l ANv) (l AJD)))) (b 21 (b 19 (l ANw) (b 20 (l AKZ) (l AaS))) (b 23 (b 22 (l AeQ) (l Acg)) (b 24 (l ASf) (l YM)))))) (b 37 (b 31 (b 28 (b 26 (l zg) (b 27 (l Ki) (l zh))) (b 29 (l zk) (b 30 (l zl) (l zm)))) (b 34 (b 32 (l XL) (b 33 (l sZ) (l oE))) (b 35 (l XQ) (b 36 (l tF) (l ALA))))) (b 43 (b 40 (b 38 (l Acz) (b 39 (l zo) (l NQ))) (b 41 (l zs) (b 42 (l NC) (l zy)))) (b 46 (b 44 (l KQ) (b 45 (l LO) (l OR))) (b 48 (b 47 (l ((zk)/2)) (l (zl/2))) (b 49 (l ((za+(0:ℤ)-(0:ℤ)-zm)/2)) (l ((zm+1)/2)))))))) (b 109 (b 54 (b 27 (b 13 (b 6 (b 3 (b 1 (l (q (a KKd KAE))) (b 2 (l (q (a KAi KAG))) KHb)) (b 4 (l (q (a (a KCe KIR) KAy))) (b 5 (l (o KJC (q (a (a KC7 KI2) KA5)))) (l (q (a KCg KAD)))))) (b 9 (b 7 (l (q (a (a KCg KAy) KAi))) (b 8 (l (o (q (a KCf KAS)) (q (a (a KCf KA5) KAf)))) KCc)) (b 11 (b 10 (l (q (a (a (a KAB KA5) KAD) lX))) (l (o KFf (q (a (a (a KAF KAy) KAS) KAY))))) (b 12 (l (q (a KAI KrX))) (l (q (a (a (a KAI KIR) KAY) KDs))))))) (b 20 (b 16 (b 14 (l (o (q (a KAM KIU)) (q (a (a (a KAM KI2) lX) KEO)))) (b 15 (l (q (a KA9 KAY))) Kes)) (b 18 (b 17 (l (o (q (a KBA lX)) (q (a KBA KAI)))) (l (q (a (a KAQ KCx) KAq)))) (b 19 (l (q (a (a KAQ KAb) KAw))) (l (o (q (a (a KAR KCy) KAt)) (q (a (a KAR KEb) KAx))))))) (b 23 (b 21 (l (q (a (a KAT KAm) Ks7))) (b 22 (l (q (a (a KAT KA2) KA3))) (l (o (q (a (a KAW KAj) KC1)) (q (a (a KAW KA6) KA7)))))) (b 25 (b 24 KG0 KLc) (b 26 (l (q (a (a KCK KA0) Kgm))) (l (q (a KBM KG4)))))))) (b 40 (b 33 (b 30 (b 28 KG5 (b 29 KG6 (l (q (a KDG KBb))))) (b 31 KBg (b 32 (l (q Kwo)) (l (q (a (a KCH KCN) KMx)))))) (b 36 (b 34 Kwp (b 35 Kwq Kwr)) (b 38 (b 37 Kws (l (q (a KBI KIJ)))) (b 39 (l (q (a KF4 KHO))) (l (q Kwt)))))) (b 47 (b 43 (b 41 (l (q (a (a (a KCH KCN) KEi) KB5))) (b 42 (l (q Kwu)) (l (q (a (a (a KCH KBm) KFG) KCB))))) (b 45 (b 44 KCR KJh) (b 46 (l (q (a (a (a lX KDs) KWc) KCY))) (l (q (a (a (a KAY KEO) KR7) KCT)))))) (b 50 (b 48 (l (q (a (a KAy KAg) KCL))) (b 49 (l (q (a (a KA5 KAd) KCP))) KCS)) (b 52 (b 51 (l (q (a KAi KH5))) (l (q (a KAE KBQ)))) (b 53 (l (q (a KAv KCe))) KJe)))))) (b 81 (b 67 (b 60 (b 57 (b 55 (l (q KGN)) (b 56 KC4 (l (q (a (a KAd KCk) KA6))))) (b 58 (l (q (a (a KAg KFl) KA2))) (b 59 (l (q (a KFn KAc))) KdU))) (b 63 (b 61 (l (q (a (a KCg lX) KCs))) (b 62 (l (q (a KAj KBA))) (l (q (a KAm KA9))))) (b 65 (b 64 Ksm (l (o KKO (q (a KAr KAQ))))) (b 66 (l (o KKO (q (a Ksk KAT)))) KSa)))) (b 74 (b 70 (b 68 KJd (b 69 KdV (l (q (a Ksj KC5))))) (b 72 (b 71 (l (q (a (a (a KC6 KBk) KC8) KC5))) (l (q (a (a (a KDA KBQ) KDB) KDC)))) (b 73 (l (q (a (a (a (a (a KDE KAg) KCL) KAu) KC8) KC5))) (l (q (a (a (a (a (a KDF KAd) KCP) KAv) KDB) KDC)))))) (b 77 (b 75 (l (q (a (a (a (a (a KDG KAg) KCL) KAx) lX) KCs))) (b 76 (l (q (a (a (a (a (a KDH KAd) KCP) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KAg) KEN) KA0) lX) KAq))))) (b 79 (b 78 (l (q (a (a (a (a (a KDI KAd) KCK) KAz) KAY) KAt))) KDM) (b 80 KDQ KDS))))) (b 95 (b 88 (b 84 (b 82 KDT (b 83 KDU KDW)) (b 86 (b 85 (l (o KE7 KCz)) KdW) (b 87 KdX (l (q (a KCT KA6)))))) (b 91 (b 89 (l (q (a KCY KA2))) (b 90 (l (q (a (a KAv KLg) KAg))) (l (o KKO (q (a (a KAu KLf) KAd)))))) (b 93 (b 92 (l (q (a KAz KCy))) (l (q (a KA0 KCx)))) (b 94 (l (q (a (a (a (a (a (m 15 KBQ) (m (-20) KAo)) KC8) KDd) KR7) KBG))) (l (q (a (a (a (a KBQ KAr) KAY) Kgb) KAq))))))) (b 102 (b 98 (b 96 (l (q (a (a KEN KAz) Kgn))) (b 97 (l (q (a KDf KIE))) KIF)) (b 100 (b 99 KIG (l (q (a KDH KDl)))) (b 101 KDo (l (o (q (a Kwo KCD)) (q (a (a (a (a KDt KBW) KBN) KHE) KCD))))))) (b 105 (b 103 (l (o (q (a (a (a KBT KDq) KBW) KCD)) (q (a (a (a (a KDt KBW) KBI) KIJ) KCD)))) (b 104 (l (o (q (a Kwt KCD)) (q (a (a KIL KHE) KCD)))) (l (o (q (a Kwu KCD)) (q (a (a (a KII KBI) KIJ) KCD)))))) (b 107 (b 106 (l (q (a (a (a (a (a KEC (m (-7) KBQ)) KIQ) Koo) KDd) (m (-24) KBD)))) (l (o (q (a (a (a KCG KBm) KFG) KCB)) (q (a (a (a KEy KBW) KBI) KB8))))) (b 108 KeX KJ7))))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 KNd (b 111 KEe KEk)) (b 113 KJH (b 114 KIW Kc6))) (b 118 (b 116 KK3 (b 117 (l (o (q (a KCG KBr)) (q (a KEy KDq)))) Kek)) (b 120 (b 119 KPr Kwv) (b 121 KSB KF6)))) (b 129 (b 125 (b 123 KGJ (b 124 KKD KJL)) (b 127 (b 126 (l (o (q KUF) (q KT9))) KE2) (b 128 (l (o (q (a KFG KHO)) (q (a KFH KIJ)))) Kww))) (b 132 (b 130 (l (o (q KUJ) (q KdG))) (b 131 Kwx (l (o (q (a KEM KAv)) (q KLe))))) (b 134 (b 133 KK7 (l (o (q (a KFE KES)) (q (a KFF KB0))))) (b 135 Kwy (l (o (q (a KP2 KES)) (q (a KP3 KB0))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (a (a KCG KCN) KEi) KB5)) (q (a (a (a KEy KBa) KBN) KB1)))) (b 138 KKz Kwz)) (b 141 (b 140 (l (o (q KgW) (q KgX))) Kw0) (b 142 (l (o (q (a KBw KB3)) (q (a KFQ KBt)))) Kw1))) (b 146 (b 144 (l (o (q (a KBj KES)) (q (a KSM KB0)))) (b 145 (l (o (q (a KFB KBm)) (q (a KFC KBW)))) Kw2)) (b 148 (b 147 Kw3 (l (o (q (a (a (a (a (a (a (a (a KGD KAY) KBG) KJ9) KBW) KES) KEO) KAd) KCT)) (q (a (a (a (a (a (a (a (a KAt lX) KBE) KJ8) KBm) KB0) KDs) KAg) KCY))))) (b 149 (l (o (q (a (k 80) KCn)) (q (a (k (-81)) KCm)))) KFx)))) (b 157 (b 153 (b 151 KLA (b 152 (l (o (q (a KLt KDt)) (q (a KaB KBe)))) KJB)) (b 155 (b 154 (l (o (q (a KsG KCN)) (q (a Kap KBa)))) KT8) (b 156 Kw4 KwE))) (b 160 (b 158 (l (o (q (a KLt KES)) (q (a KaB KB0)))) (b 159 Kw5 Kw6)) (b 162 (b 161 (l (o (q (a Kee KBm)) (q (a KJ3 KBW)))) Kw7) (b 163 Kdt Kw8)))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a Ke9 KDt)) (q (a KvV KBe)))) (b 166 (l (o (q (a KLG KES)) (q (a KLH KB0)))) (l (o (q (a Ke9 KES)) (q (a KvV KB0)))))) (b 168 Kw9 (b 169 (l (o (q (a KLs KER)) (q (a KY9 KB7)))) (l (o (q (a KVp KBm)) (q (a KVq KBW))))))) (b 173 (b 171 (l (o (q (a Kcn KAG)) (q (a KAf KAE)))) (b 172 (l (o (q (a KVp KEH)) (q (a KVq KBh)))) Kvr)) (b 175 (b 174 (l (o (q (a KFB KB3)) (q (a KFC KBt)))) Kvk) (b 176 Kvv (l (o (q (a KoU KER)) (q (a KXJ KB7)))))))) (b 184 (b 180 (b 178 (l (o (q (a KuI KES)) (q (a Kvd KB0)))) (b 179 (l (o (q (a (a (a (a (a KEq KCG) KCN) KBh) KBo) KB0)) (q (a (a (a (a (a KEr KBT) KBa) KEH) KBp) KES)))) KxA)) (b 182 (b 181 KxB (l (o (q (a KZD KDt)) (q (a KZE KBe))))) (b 183 (l (o (q (a KuZ KES)) (q (a KwI KB0)))) KxC))) (b 187 (b 185 KxD (b 186 (l (o (q (a KsG KES)) (q (a Kap KB0)))) (l (o (q (a KVe KBm)) (q (a Kvn KBW)))))) (b 189 (b 188 (l (o (q (a KKs KEH)) (q (a KT6 KBh)))) KxE) (b 190 KxF (l (o (q (a KKs KES)) (q (a KT6 KB0))))))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a Kpk KBm)) (q (a KiE KBW)))) (b 193 (l (o (q (a Kpk KES)) (q (a KiE KB0)))) KxG)) (b 196 (b 195 (l (o (q (a KuJ KES)) (q (a Kvw KB0)))) (l (o (q (a KfB KDt)) (q (a Kvl KBe))))) (b 197 (l (o (q (a KfB KES)) (q (a Kvl KB0)))) (l (o (q (a KwD KFG)) (q (a KwC KBI))))))) (b 201 (b 199 (l (o (q (a KvT KEH)) (q (a KvU KBh)))) (b 200 (l (o (q (a KUu KBm)) (q (a Kwg KBW)))) KfH)) (b 203 (b 202 (l (o (q (a (a (a (a KxH KBW) KES) KCK) KAd)) (q (a (a (a (a KxI KBm) KB0) KEN) KAg)))) (l (q (a (a KAu KA6) KOx)))) (b 204 (l (q (a (a KAv KA2) KKe))) KFe)))) (b 212 (b 208 (b 206 (l (o KQt (o (q KFp) (q (a KdO KD5))))) (b 207 (l (o KQt (o (q KFp) (q (a KFp KO2))))) (l (q (a KRw KAi))))) (b 210 (b 209 KFk (l (o (q (a (a (a KxJ KC8) KCs) KAA)) (q (a (a (a (a (a KxJ lX) KCs) KAA) KAy) KAs))))) (b 211 KDM KZc))) (b 215 (b 213 KLF (b 214 (l (o (q (a KCG KIh)) (q (a KEy KIg)))) (l (o (q (a KAx KBk)) (q (a KF7 KBQ)))))) (b 217 (b 216 (l (o (q (a (a (a (a KAt lX) Kgc) KBk) KAo)) (q (a (a (a (a KGD KAY) Kgb) KBQ) KAr)))) (l (o (q (a KAG KBk)) (q (a KF8 KBQ))))) (b 218 (l (o (q (a (a KAA KBS) KAS)) (q (a (a KEM KBR) KAD)))) (l (o (q (a KBS KAS)) (q (a KZK KAD)))))))))))) (d 107 (s 6 8 3 0xbf5258) (d 4 (d 211 (d 83 (d 13 (d 16 (d 149 (d 210 (d 110 Lw (d 79 O2 N0)) Lx) (d 210 (s 6 11 16 zI) (d 109 K4 On))) (d 210 (d 115 (d 149 (d 110 Lw (s 7 14 18 0x3815e58b011204045560858004011c1240216005854830212301c582162d601)) (s 6 13 18 0xe0293a790d81c4020955842c004023849010b0058a91f2838b08596b01)) (d 206 (s 7 9 3 0x36ae480) (d 213 (s 7 11 16 0x804404ee70910e4010620840021984983300e6b09984) (d 205 (s 7 9 3 0x366e480) (d 206 (s 7 11 20 0x804c04c0a5a612280c02046042004298370065c80201c0e20844384) (d 112 (s 7 13 16 _hc) (d 218 (d 205 (d 170 (s 7 12 21 0x804302422640115608600301104602280285303100617200401c07282288104) (d 212 (s 7 14 21 0x3800900c302418c11518206000c04704180888022143030460e007004c0722088880409201) (s 7 13 18 0x800c033c11888c802957843c00f02082880bc24f062980800807c26284))) K8) (s 7 13 21 0x10048013c04f028641501e01308f021000814f07180403843c800801f038808411184)))))))) (d 149 Lx (d 109 K4 (d 115 (s 6 12 21 0x33a1a1605a030ca4042052082001011410422020800c531c2821070c20cb301) (d 206 (s 7 9 3 0x36ae480) (d 213 (s 7 11 17 0x4043b982443900418c218018210240584983100c6b09884) (d 205 (s 7 9 3 0x366e480) (d 112 (s 7 13 16 _hc) (d 111 (d 80 (s 7 12 17 0x1dc60380508820c30210530018208110130918308031a613084) (s 7 12 15 0x1dc70380508820c20210520008630918318039a613184)) (d 122 (s 7 15 22 0x26ac40a400350047008186223222005420902040008142418e83082854004008b07040408209400403) (d 206 (s 7 15 21 yF) (d 205 (s 7 15 21 (KB yF 285 0x18001)) (d 218 K8 (d 152 (s 6 12 20 0xa0930153581d41010a204105508500306402140145304516103c0714214d) (d 80 (s 6 12 16 0x3f759d50a2051558c21058c05020819417893db141081c58) (s 6 9 3 0x4a4e65c))))))))))))))))) (d 210 (d 16 (d 149 (d 110 Lw (d 79 O2 N0)) (s 6 11 16 zI)) (d 149 (d 152 (d 79 (d 115 (d 110 Lw (s 6 13 20 0x382e8cd248b048a20244586b0858008047092021600b15d142d45438b08596581)) (s 6 13 20 0x33b84926121910e19c0ca087003010a0c4041c00e29211a0a1d49438708396381)) N0) (s 6 12 14 0xab968212b0d01cf540544a891c38451c11d35d3844)) (s 6 11 21 0x3815f4eac28843210404a01c480410022a834861082a30708412140043))) (d 149 Lx (d 109 K4 (d 16 On (d 122 (s 6 12 23 0x3812fa39ae1004638a0431081011401c4402040045283243042054307042048280043) (s 7 14 22 0x804dd5c038b010c444833020c0030041011c1430028149045014480163cc037a1ca02282d401))))))) (d 210 (d 109 (s 7 14 19 0x22052d7b403061cd056808a046819a031000a848824a006808a052804a13484ca04) (d 149 (s 6 14 15 0xfa7a80c3ca5410a800e4054e0e0c4850e04380023ca820c4c484) (d 80 (s 6 11 15 _he) (s 6 11 15 (KB _he 150 0xf))))) (d 149 Lx (d 109 K4 (d 152 (s 6 10 16 0x4dd0229e0312982204c5218821044e4009b20898) (d 16 (s 6 12 17 0x1373820a7e0304d2072062021011c124624510021b382147250) (d 7 (d 115 (d 13 (s 6 11 20 0x502ce8d0e0919500900a0540c8088094118c3158021e20e30865b01) (s 6 12 22 0x3816ba7a180904d1032031061020811c1206205480102086214307202208082401)) (d 13 (s 7 14 22 0xd70c05e00c10d181c60618083011c0408602050030c006020460e02301c08202150020408201) (s 7 14 24 0xf70d05e00c10d100c0831018402080470102180813c0c30010082060244e02301c0820214f020808101))) (s 6 12 20 0x2ba3a7e0304d1071061020811c4405403280102084213382310402280203)))))))) (s 8 10 5 0x202415954bd04)) (d 115 (d 112 (s 7 12 15 0x2dc202c061100958093034007034000810802a6402801) (d 149 (d 110 (s 6 9 8 0x9210584922f228826c) (d 210 (s 7 13 15 0x1c15eb16044820280700384904a40cb08583089184cb04b01) (s 6 11 18 0x1de1a1c08810a5704700440e2309606610c010122644cc1301))) (d 210 (s 6 12 15 0x3814ba7a1b090601c01c49094832c42c30923132c2581) (d 122 (s 6 12 17 0x3814ba79ae06b071010463991c01c49094832c42d62932c2581) (s 7 11 18 0x80b5580c4248540441e204422096066014199220704cc1301))))) (d 206 (s 7 9 3 0x36ae480) (d 205 (s 7 9 3 0x366e480) (d 90 (s 7 12 12 0x2dce0910e80040009f304704081080292c18) (d 211 (d 13 (d 83 (d 213 (s 7 11 20 0x802408820d7c1221c8020c4108008108361260c4040312d84c41101) (d 79 (d 16 (s 7 13 16 0x32e782442ae0310238010041036010e0070a604783824b00e390) (d 112 (s 7 12 15 _hf) (d 206 (d 212 (d 152 (d 205 (s 6 13 20 _hg) (d 170 (s 6 13 21 _hh) (s 7 9 5 0xa348c92b498))) N1) (s 7 11 14 _hi)) (d 217 (d 152 (d 205 (s 6 13 20 _hg) (d 218 K8 (d 170 (d 212 (s 6 13 21 _hh) (s 6 10 14 0x20082210606f9011998930cc070cd6a4cc4)) K9))) (d 205 (d 212 N1 (s 7 11 14 (KB _hi 110 0x1803))) L9)) (s 7 13 19 _hj))))) (d 111 (d 7 (s 7 12 20 0x1021040d760380508820c208200106305103183080383096610102082101) (s 7 12 20 0x402104257a03c05108301104085308300186505103304603116a10105101)) (d 152 (d 206 (d 170 (d 215 (d 109 (d 205 (s 7 11 11 _hk) (d 210 LC K4)) N2) N4) (s 7 9 5 0xa348c92b498)) (d 215 (d 205 (s 7 11 11 _hk) (d 112 (d 110 (d 109 (d 210 LC K4) (d 170 N2 (d 218 (d 7 (s 7 12 16 0x3021091d9085801410092104105287084093213282082281) (s 7 12 19 0x5035072db800280401710292082201505288283293100201690285281)) K9))) (s 7 13 16 0x103856b0024841080255c12603380380ce000810401298e04e01)) (d 218 K8 (d 170 (d 109 (d 210 LC K4) N2) K9)))) (d 112 M5 (d 109 (d 170 N4 (d 218 (d 205 (d 210 LC K4) K8) K9)) (s 7 11 17 0x2032044106ec0311e444421093062008189320484c41101))))) (d 212 N1 (d 205 (s 7 11 14 (KB _hi 110 0x1803)) (d 206 (s 7 11 14 _hi) (d 217 (d 209 (s 6 14 21 0x1d0708006823ad2028201418a04100832014385071020810086830f007830f502150f09601) (d 112 (d 215 (d 16 (d 109 (d 210 LC K4) (s 6 13 19 0x5dcf55c0304801108104001008e0470440208012143120410281c0848e490)) N5) M5) L9)) (s 7 13 19 _hj))))))))) (d 80 (s 7 11 20 0x2044106be0911a81d01103404408419093008084040312d84c41101) (s 7 11 14 0x1839d7e1223503a022068084310930080dcd618))) (s 7 11 16 0x604210ebf0912225084983100e0c40894c1420443084)) (d 79 (d 117 (d 206 (s 7 10 14 0x8090120d544950520891200832589320881) (d 205 (s 7 10 14 0x80902209544950520891200832589320881) (d 112 (s 7 12 15 _hf) (d 218 K8 (d 152 (s 6 11 17 0x4061044050187165c164428420866246190040645a49904) (d 217 L9 (s 7 12 17 0x8051022014030d460b099105082083309183200403216913204))))))) (s 7 11 16 0x2048146a20b1324144108361260d0040342d44d01401)) (d 83 (d 16 (s 7 10 13 0x2022157121208801068088023c8126c90) (d 111 (d 215 (d 80 (s 7 12 20 0xb027055da80508820c202700604200402383309183380703396613382701) (d 117 (s 7 16 18 0x16080b540e059c0501082701070403800e042702100527000b86370903090e010e130518) (s 7 13 21 0x461402e0142106051008c10c04505300021ac123032c02c0cb00301189c04cb04b01))) (s 7 12 20 0x70320270515a405208106385103304100206509603380703396a13382701)) (d 206 (d 13 (s 7 13 21 _hl) (d 117 (s 7 10 14 _hm) P5)) (d 13 (d 205 (s 7 13 21 (KB _hl 234 0x6001)) (d 152 (d 215 (d 209 (d 112 (s 7 14 21 _hn) (d 218 K8 (d 170 (s 6 13 23 0x800d4a9ba40286282080834028e143920800411008d063c04c18f0c32020180382081103c4) K9))) (d 112 N5 (d 218 K8 (d 170 (d 124 (s 6 13 25 0xc0228418d4c3700c605880440c28a10208002041032810300192180301861901a1016838308190184) P6) K9)))) (d 112 M5 (d 170 N4 (d 218 K8 K9)))) (d 215 (d 124 (s 6 13 24 0x29f186e018c0b1008818514204100040820650206003243006030c320342027070610320304601) (d 209 (d 112 (s 7 14 21 _hn) (d 217 L9 (d 117 (s 7 14 24 0x981c400340535880150050c28204040d0051c1438904001022008d031e013031e50401c01c1020420784) (d 120 (s 7 13 21 0x55e80118148162011030a28408200081040460250d0c00c0c31c8050809c4c304301) (s 7 14 25 _ho))))) (d 112 N5 (d 117 (d 170 P6 (d 217 L9 (s 7 9 5 0x10a51ad2b898))) P7)))) (d 112 M5 (d 217 L9 (d 117 (s 7 12 16 0xa0120630155880b10f109105086409303280503296c13284) (d 209 (d 124 (s 7 14 22 0x3d4e006581580514144011044904100048208046017824f033e01f033e1900d08071133e09f01) (s 7 14 24 (MH _ho 266 0x18009529820b569c6150b 87 0x4001))) P7))))))) (d 117 (s 7 10 14 _hm) P5))))) (d 215 (d 117 (d 149 (s 6 10 17 0x302215b487e0b22b82e05c061386e09d020388605ac) (s 6 11 15 0xc0a829b483f42c45382702715c33823a0e01cf198)) (d 110 (d 80 (s 7 10 13 0x261805184250920e0d4028345b1340a01) (s 7 10 19 0x16141892400812110240d0982902201032008124d9320901)) (s 5 9 15 0x219884a421248a2684b0d41435b74d4541))) (s 7 12 20 0x70320270516020d101385103302102206409600102380703396a13382701))))))))))) ⟨⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR1 r5,OR1 r6⟩,⟨OR1 r7,OR1 r7⟩⟩⟩,⟨⟨OR1 r8,⟨OR1 r8,OR1 r9⟩⟩,⟨⟨OR1 NG,OR1 NZ⟩,⟨OR1 OI,OR1 OZ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Pc,⟨OR1 OP,OR1 LQ⟩⟩,⟨OR1 LQ,⟨OR1 Oc,OR1 Oc⟩⟩⟩,⟨⟨OR1 O6,⟨OR1 Oo,OR1 Oo⟩⟩,⟨⟨OR1 Pr,OR1 PN⟩,⟨OR1 PN,OR1 Qo⟩⟩⟩⟩,⟨⟨⟨OR1 NA,⟨OR1 VH,OR1 Sj⟩⟩,⟨⟨OR1 PZ,OR1 PZ⟩,⟨OR1 Oe,OR1 Oe⟩⟩⟩,⟨⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩,⟨⟨OR1 TM,OR1 St⟩,⟨OR1 St,OR1 St⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Sx,⟨OR1 Sx,OR1 Sx⟩⟩,⟨⟨OR1 Yh,OR1 Vh⟩,⟨OR1 Vh,OR1 Ux⟩⟩⟩,⟨⟨OR1 Ux,⟨OR1 r57,OR1 ZF⟩⟩,⟨⟨OR1 Wi,OR1 Wi⟩,⟨OR1 r61,OR1 iW⟩⟩⟩⟩,⟨⟨⟨OR1 r73,⟨OR1 qJ,OR1 Zt⟩⟩,⟨⟨OR1 lG,OR1 r77⟩,⟨OR1 wB,OR1 lF⟩⟩⟩,⟨⟨OR1 r81,⟨OR1 r83,OR1 r84⟩⟩,⟨⟨OR1 no,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR1 BC6⟩,⟨OR1 BC6,OR1 dji⟩⟩⟩⟩,⟨⟨⟨OR1 C6k,⟨OR1 C6k,OR0⟩⟩,⟨⟨OR1 Bir,OR1 ABU⟩,⟨(by unfold K3 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AV3:ℤ:=(if 0<Ki then 1 else 0)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  exact Gap74.uci (b 23 (b 11 (b 5 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (b 4 (l zU) (l zX)))) (b 8 (b 6 (l zY) (b 7 (l NN) (l za))) (b 9 (l zd) (b 10 (l oR) (l AL0))))) (b 17 (b 14 (b 12 (l AK3) (b 13 (l AJZ) (l AIu))) (b 15 (l ASM) (b 16 (l ANv) (l AJD)))) (b 20 (b 18 (l ANw) (b 19 (l AKZ) (l AaS))) (b 21 (l AeQ) (b 22 (l Acg) (l YM)))))) (b 35 (b 29 (b 26 (b 24 (l zg) (b 25 (l Ki) (l zh))) (b 27 (l zk) (b 28 (l zl) (l zm)))) (b 32 (b 30 (l AbR) (b 31 (l AV3) (l XL))) (b 33 (l XQ) (b 34 (l tF) (l zo))))) (b 41 (b 38 (b 36 (l NQ) (b 37 (l zs) (l NC))) (b 39 (l zy) (b 40 (l KQ) (l LO)))) (b 44 (b 42 (l OR) (b 43 (l ((zk)/2)) (l (zl/2)))) (b 45 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 46 (l ((zm+1)/2)) (l zQ))))))) (b 74 (b 37 (b 18 (b 9 (b 4 (b 2 (b 1 (l (q (a KM0 KCk))) (l (q (a KBk KFl)))) (b 3 KHb (l (q (a (a KCe KCZ) KAT))))) (b 6 (b 5 (l (o KJC (q (a (a KC7 KCb) KAW)))) Kci) (b 7 (l (q (a (a (a KCf KCZ) KDI) KCK))) (b 8 (l (o (q (a Kcj KFs)) (q (a (a (a KCg KCb) KBd) KEN)))) (l (q (a KAB KDI))))))) (b 13 (b 11 (b 10 KbN (l (o (q (a KAF KBd)) KbO))) (b 12 (l (o Kjz KDX)) (l (o KEt (q KiI))))) (b 15 (b 14 KxK (l (q (a Kd0 Kgm)))) (b 16 (l (q (a (a (a KBw KCn) KAq) Kgn))) (b 17 (l (q (a KDG KG4))) (l (q (a KHB KIE)))))))) (b 27 (b 22 (b 20 (b 19 KG5 (l (q (a (a KBw KDN) KDi)))) (b 21 (l (q (a KAw KBX))) (l (q (a (a KBw KAx) KDj))))) (b 24 (b 23 KBc (l (q (a (a KBw KDJ) KDl)))) (b 25 (l (q (a (a KBN KBW) KIc))) (b 26 (l (q (a KxL KIe))) (l (q (a KBI KOF))))))) (b 32 (b 29 (b 28 KxM Kwp) (b 30 Kwq (b 31 (l (q (a KBD KDq))) (l (q (a Kei KBr)))))) (b 34 (b 33 (l (q (a KxN KIJ))) (l (q (a (a KxL KFG) KHO)))) (b 35 Kd2 (b 36 KSa (l (q (a (a (a KBd KCK) KOg) KAg))))))))) (b 55 (b 46 (b 41 (b 39 (b 38 (l (q (a (a (a KDI KEN) KOl) KAd))) (l (q (a (a KAT KAM) KB8)))) (b 40 (l (q (a Kcx KCB))) KC3)) (b 43 (b 42 (l (q (a KBk KJx))) (l (q (a KCk KAb)))) (b 44 Kcu (b 45 KKR (l (q (a KAA KAg))))))) (b 50 (b 48 (b 47 KJd (l (q (a (a KAI KDB) KA6)))) (b 49 (l (q (a (a KAM KC8) KA2))) (l (o (q (a (a KAT KBk) KEL)) (q (a (a (a KAT KBk) KDI) Kd4)))))) (b 52 (b 51 (l (q (a KBA KAB))) (l (q (a KBC KC5)))) (b 53 Kbw (b 54 (l (q (a KAd KAv))) Ktx))))) (b 64 (b 59 (b 57 (b 56 (l (q (a KA2 KAi))) KOD) (b 58 (l (q (a KAq KAb))) (l (q (a KA9 Kd8))))) (b 61 (b 60 (l (q (a (a (a KeA KEb) KeB) Kd8))) (l (q (a (a (a KeC KAb) KeD) KeE)))) (b 62 (l (q (a (a (a (a (a KC6 KAM) KB8) KDs) KeB) Kd8))) (b 63 (l (q (a (a (a (a (a KDA KAI) KCB) KEO) KeD) KeE))) (l (q (a (a (a (a (a KAw KAM) KB8) KAt) KBd) KIv))))))) (b 69 (b 66 (b 65 (l (q (a (a (a (a (a KAx KAI) KCB) KAq) KDI) Kd4))) (l (q (a (a (a (a (a KBZ KAM) KER) KAm) KBd) KCm)))) (b 67 (l (q (a (a (a (a (a KDJ KAI) KB7) KAj) KDI) KCn))) (b 68 KeG KxO))) (b 71 (b 70 (l (o (q (a KBV KAx)) KDK)) (l (o KEt KKO))) (b 72 KcB (b 73 KcC (l (q KWF))))))))) (b 111 (b 92 (b 83 (b 78 (b 76 (b 75 (l (q KWG)) (l (q (a (a KEO KJZ) KAM)))) (b 77 KeI KeJ)) (b 80 (b 79 (l (q (a (a (a (a (a KcF Kdb) KeB) KeK) KOl) KAG))) (l (q (a (a (a (a KHZ KKL) lX) KgP) KIv)))) (b 81 (l (q (a (a (a (a KAb KAR) KDI) KgP) KCm))) (b 82 (l (q (a KeL Kgn))) (l (q (a KDH KIE))))))) (b 87 (b 85 (b 84 KIF KxP) (b 86 KDm (l (o (q (a (a (a KBN KHE) KBT) KB0)) (q (a (a KxQ KDq) KB0)))))) (b 89 (b 88 (l (o (q (a (a KxN KIJ) KB0)) (q (a (a KxR KOF) KB0)))) (l (q (a (a (a (a (a KEC Kol) KD6) KpX) KeK) (m (-24) KAD))))) (b 90 KFx (b 91 Kcc KFI))))) (b 101 (b 96 (b 94 (b 93 (l (o (q (a KRE KFl)) (q (a KBQ KCk)))) (l (o (q (a KDI KAG)) (q (a KZ8 KAE))))) (b 95 KGJ KRS)) (b 98 (b 97 KJ7 KIW) (b 99 KxS (b 100 KE6 Kwv)))) (b 106 (b 103 (b 102 (l (o (q (a (a (a KEi KBm) KFG) KHO)) (q (a (a (a KEj KBW) KBI) KIJ)))) KLF) (b 104 KKD (b 105 KVs (l (o (q (a (a (a KFB KER) KAj) Kgb)) (q (a (a (a KFC KB7) KAm) Kgc))))))) (b 108 (b 107 KJB Kc6) (b 109 KK3 (b 110 KNe Kwx)))))) (b 130 (b 120 (b 115 (b 113 (b 112 KfD KEk) (b 114 KSB Kc7)) (b 117 (b 116 Kw0 (l (q (a KAb KCU)))) (b 118 (l (q (a KEb KCX))) (b 119 (l (q (a KpG KTl))) (l (q (a KpH KLh))))))) (b 125 (b 122 (b 121 KCR Kd9) (b 123 (l (q (a KCd KBk))) (b 124 (l (q (a (a KGw lX) KCI))) (l (o (q (a (a (a KxT KeB) KIv) KAA)) (q (a (a (a (a (a KxT KBd) KIv) KAA) KAT) KAP))))))) (b 127 (b 126 (l (o (q Kb7) (o (q (a KxU KBA)) (q (a (a Km3 KCb) KBA))))) (l (o Kcm (q (a KAd KEC))))) (b 128 (l (o KdK KKS)) (b 129 KeG KxV))))) (b 139 (b 134 (b 132 (b 131 Kph (l (o (q (a KAw KDJ)) (q (a KAw KDN))))) (b 133 Ken KPo)) (b 136 (b 135 KP9 KSN) (b 137 (l (o (q (a KFJ KA0)) (q (a KFK KAz)))) (b 138 (l (o (q (a KEb KAt)) (q (a KE8 KAq)))) (l (o (q (a KIj lX)) (q (a KIi KAY)))))))) (b 144 (b 141 (b 140 KGP (l (o (q (a KQE KFG)) (q (a KQF KBI))))) (b 142 (l (o (q (a (a KFE KEi) KBJ)) (q (a (a KFF KBN) KDe)))) (b 143 (l (o (q (a KBp KFG)) (q (a KPq KBI)))) (l (o (q (a KEi KBJ)) (q (a KEj KDe))))))) (b 146 (b 145 (l (o (q (a KFE KA0)) (q (a KFF KAz)))) (l (o (q (a KiO KFG)) (q (a KiP KBI))))) (b 147 (l (o (q (a (a KFJ KIh) KCn)) (q (a (a KFK KIg) KCm)))) (b 148 (l (o (q (a (a KFE KBp) KFG)) (q (a (a KFF KBo) KBI)))) (l (o (q (a (a KAA Kcr) KCn)) (q (a (a KEM KTf) KCm)))))))))))) (d 4 (d 128 (d 131 (d 132 (d 90 K5 (d 133 (d 127 (s 6 12 19 (KB jY 192 0x200480001)) N6) (s 6 10 18 0x8008020a8628047210407208340147a11c2701dd821c4))) (d 90 K5 P8)) (d 132 (d 126 (d 108 (d 143 (d 90 K5 (d 133 (d 127 K2 N6) (s 5 12 16 0xb099405834935130252c058650a5800810e7a0450251e40d))) (d 90 K5 (s 6 12 17 0x80b4028a57010cd24940264054748424224095a201400588944))) (s 5 9 14 0x3a713169b1c0e7e21884165209561164)) (d 127 (s 6 10 14 0xe03801944d331c0730c3b148120114c22c4) K2)) (d 90 K5 P8))) (d 125 (d 99 (d 131 (d 132 (d 133 LI (s 5 12 18 (KB oK 180 0x1c0140001))) (d 133 LI N7)) (d 132 (d 90 K5 (d 143 (d 133 LI (s 5 12 19 (KB oK 67 0x21238028653f3981634140c851c0040040000001))) (s 5 13 19 _hp))) (d 133 LI N7))) (d 108 (d 132 (d 139 (d 90 K5 (d 93 (s 6 9 15 _hq) (d 126 (d 131 (s 5 11 21 _hr) N8) (s 5 10 19 _hs)))) N9) (d 126 (s 5 12 17 0x14328118414c48860a1879444a048814216114c4824991841cd) (s 5 9 16 0x41a05488c6991f08c064208824c648846a6d))) (d 132 (s 5 10 15 0x1c60c1484284d329c040c2071184308d91126d) (s 5 10 16 0x60f8288d8cf4c4d32182305c18a8c23005d4a044)))) (d 99 (d 143 (d 132 (d 133 LI (s 5 12 19 (KB oK 67 0x21238028653f3981634140c851c0040040000001))) (d 133 LI N7)) (d 131 (s 5 11 22 0x1c59c21cc757850243901a0e01c21c03b0310202ca104200911c2700c4164) (d 90 K5 (s 5 13 19 _hp)))) (d 132 (d 139 (d 108 (d 126 (d 93 (s 6 10 15 0x1604160411c84100ca500c451104308c913c52) (d 131 (s 5 11 21 _hr) N8)) (s 5 10 19 _hs)) (d 143 (s 5 10 19 0x8aa0cbcc28c508040b116092a8068442911c490a593138d) (d 130 (s 5 11 18 0x4546116ab21450ad3d518141041948f10f11f91420842062d) (s 7 10 3 0x9e94092)))) N9) (d 125 (d 126 (s 5 11 20 0xa06404c0123a2b828c3d84581222813411024aa4148192e61385c81) (s 6 10 19 0x1034058010d2021e0440188408812044a60c804720820901)) (d 126 (s 5 12 21 0x43081300123055c0a0c72c41602480421a104112a24236124513130438b241) (s 6 13 17 0xd016e0099080f1044403034d0224a6019e0090a1c004ab820f04481))))))) (d 90 K5 (d 127 (d 129 (d 126 K2 (s 5 10 16 0x106805145d6046d52c220ad43582c35e3c858ac1)) (d 126 K2 (s 6 10 16 0x2060068d0121d042018b13983502835638850a81))) (d 91 (d 128 (d 129 (d 130 (d 134 (s 5 12 18 _ht) (d 135 (d 132 (s 6 10 16 _hu) (s 6 10 14 _hv)) (d 132 (s 5 10 21 _hw) (s 5 10 20 (KB _hw 87 0x58521982e51fb402b65580401000001))))) (d 134 (s 5 12 18 _ht) (d 132 (d 135 (s 6 11 14 0xc0381202228611d88041188890009261070b0d) (s 5 10 21 (KB _hw 176 0x1))) (d 135 (s 6 10 13 (KB _hv 91 0xc04034030007)) (s 5 10 20 (KB _hw 87 0x58521982e517b402b65580401000001)))))) (d 132 (d 135 (d 93 (s 6 12 15 _hx) (d 134 (s 6 9 14 _hy) (s 6 10 16 _hu))) (d 112 (s 5 11 22 0x1610823145978a20204a700431ca100408730c40c4700701c31f0620711c1) (d 130 (s 7 10 3 0x9197c90) (s 5 13 22 _hz)))) (d 135 (d 130 (d 134 (s 5 11 19 _hA) (s 6 10 14 _hv)) (d 134 (s 5 11 19 _hA) (s 6 10 13 (KB _hv 91 0xc04034030007)))) (d 112 (s 5 10 22 _hB) (d 130 (s 7 10 3 0x9197c90) (s 5 12 21 0x68154220568881704d0c86820a11076040c30600c30602c12d22023080620c1)))))) (d 135 (d 132 (d 99 (d 134 (s 6 12 17 _hC) (s 6 11 15 0x601c090c18474103c020882048890009261070b0d)) (s 5 10 22 _hD)) (d 99 (d 134 (s 6 12 17 _hC) (s 6 10 14 (KB _hv 50 0xb60044346c867cc7))) (s 5 10 21 (KB _hD 96 0x10cdfe0557f30870000000802000001)))) (d 99 (d 132 (d 112 (s 5 11 23 0x708c68e5629808128c030c528c00c20ccb10310c014050c5008112a62051141) (s 5 13 23 (KB _hz 208 0x1a1091ed4eb84c85b48c507))) (d 112 (s 5 10 22 _hB) (s 5 13 22 (KB _hz 137 0x53a39218030f080010f3800400200000015)))) (d 132 (s 5 10 22 _hD) (s 5 10 21 (KB _hD 96 0x10cdfe0557f30870000000802000001)))))) (d 99 (d 112 (d 144 (d 131 (d 126 (s 6 9 7 0x110885d8c900e24e) K2) (d 145 (d 138 (d 135 (d 128 (d 93 (d 132 (d 129 MT (s 6 12 15 _hx)) MZ) (d 132 (d 143 (d 134 (s 6 9 14 _hy) (s 6 10 15 0x2076038140c88309db1148044500125843870d)) (s 5 12 17 0x4079432024403874bc38106e3882023202a724413e1012002cd)) (d 126 K7 K2))) (s 6 14 18 0x4a0c4022a00707254e207400070103108891c2040219005471210260100058d)) (d 93 (d 129 (d 132 MT LP) (d 132 (s 6 12 17 0xb02110412ec268118510748ab00602081b04a04482446041063) LP)) (d 108 (d 98 (d 132 (d 140 (d 129 (s 5 9 16 0x8250944aa549251e20232a940a2309b17c2d) (s 5 10 17 0x104508a22a8a5a0c4923cc0118aa280a21846c2f82d)) (d 128 (s 6 10 16 0x8068550d621088f52942309c4a114253d0b1048e) (s 5 10 18 0x4054528cbca1422118a82a8a2188e4510a22bc8b0844e))) LP) (d 132 (d 129 (d 142 (s 5 9 16 0x8350944aa549644046552814461362b91e2d) NL) (d 142 (s 5 10 17 _hE) NL)) LP)) (d 132 (d 128 (d 142 Nn (s 5 9 16 0x81d1546b3270c954a23139288a257a2c424e)) (d 142 Nn (s 5 10 18 0x40d4528cb3122850a4a82a8a2188e4510a22bc8b0844e))) LP)))) (d 108 (d 126 (d 137 (d 136 (d 141 (d 129 (s 6 10 15 0x102a01c550541502912644021d48510ca5884d) (s 6 11 16 0x204a00e294128250146d0313260043948288328b104d)) Nr) (d 132 (d 129 (s 5 9 16 0x8450d44aa549644046552814461362b91e2d) (s 5 10 17 (KB _hE 150 0x3801))) K7)) (d 129 (d 132 (s 6 10 14 _hF) K7) (d 132 (s 5 9 16 _hG) K7))) K2) (d 136 (d 132 (d 137 (d 141 (d 126 (d 129 (s 6 11 16 0x405601029016028021284510041d041012047291130d) (s 6 12 17 0x20258020510130120040dc170453801072081011021ca22230d)) K2) Nr) (d 129 (s 6 10 14 _hF) (s 5 9 16 _hG))) (d 126 K7 K2)) (d 129 (d 132 (s 5 9 15 _hH) (d 126 K7 K2)) (d 132 (s 5 9 17 (KB _hH 82 0x10e040993d2574b635)) (d 126 K7 K2)))))) (d 93 (d 129 (d 132 MT MZ) (d 132 (s 5 11 18 0x86462160a4b112c114a21cf5460504106523c43c47bc4684e) MZ)) (d 126 (d 132 (d 146 (d 129 (s 6 11 17 0x2c0618e085408520e629c02021831118218231e6346060d) (s 5 10 18 0x5818c7085045c4531cca7010218624610c233ccd1830d)) (d 129 (d 108 (d 147 (d 98 (s 5 11 17 0x38095a3881f1c4145104130e60d4380408e71881883d9f0) (d 148 (s 6 10 9 0x142491192584116e0e1008d) (s 5 11 17 0x4a071c3881f784145104130e60d4380408e71881883d9f0))) (d 128 (s 5 12 18 0x80294c2024403874bc38106e3882023202a724413240b1012002cd) (s 5 13 20 0x40125304044401c392ce21038103211247102021900a9c48813220584044002cd))) (s 5 11 17 0x10c8c42d1698ad3d518141041948f10f11ef1160842062d)) (d 137 (d 108 (d 147 (d 98 (s 6 9 9 0x100a4199088284150d690) (d 148 (s 6 10 9 0x142491192584116e0e1008d) (s 6 10 9 0x1404246681082420541ac90))) (d 128 (s 5 9 16 0x81518caa25029d7222282a144a03fa2c424e) (s 5 10 18 0x40946194a2280a72ce85088462a4a8288a01fc8b0844e))) (s 5 11 18 0x86462160a0d698a510e7aa30282083291e21e23de2342062d)) (s 5 11 18 0x83ca48c42c14aac114a21cf5460504119e21e23de2342062d)))) K7) K2)))) (d 129 (d 132 (s 5 9 15 (KB _hH 91 0x4000001209)) (d 126 (s 5 11 18 0x259020841108103a80020416888204288109090c42748014d) K2)) (d 132 (s 5 9 17 (KB _hH 82 0x12e040993d7d50b635)) (d 126 (s 5 10 17 0xa2088242f68010427110201a0a2190a91887d280ed) K2)))) (d 132 (d 124 (d 129 (d 126 (s 5 12 19 0x1421c23411602ca81450206d28258714018102228928229b20114048d) K2) (d 126 (s 5 11 19 0x508e13412c0b288a5020daa0ac394030208944a82536104a048d) K2)) (d 129 (d 126 (s 5 15 22 _hI) K2) (d 126 (s 5 15 22 (MH _hI 248 0x5 51 0x5)) K2))) (s 5 13 22 (KB _hz 137 0x53a39218030f080010f3800400200000015)))) (d 126 (d 135 (d 108 (d 139 (d 128 (d 132 (s 5 13 19 0x1c182063810240e2021130a0a39f107c03ca08004843842c91e10f649861ce) (s 5 13 20 0x383040cb022440818e20a11f0a123bb10ec06c808106845841c93611b64f861ce)) (d 131 (s 6 9 7 0x110885d8c900e24e) (d 93 (d 132 (s 6 9 15 _hq) K7) N8))) (d 130 (d 132 (s 5 11 18 0x1018c248212831119202198430ca480488109c44884886f40d) (s 5 10 18 0x60c423044830422362820b44830862084491885d1018d)) (s 7 10 3 0x9e94092))) (d 130 (d 132 (s 5 11 17 0x46112ab214390215a7aa30282083291e21e23f228c2062d) (s 5 13 18 0x8c208305211b059028794102b43d046214101049521e20fc828c94062d)) (s 7 10 3 0x9e94092))) (d 130 (d 132 (s 5 9 17 0x428092c6508408b515005108608c431264894d) (s 5 10 21 0x821284214b0a21dc4381c81088941182700e070cf331288389c1)) (s 7 10 3 0x9e94092))) K2)))))) ⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR1 r5,⟨OR1 r6,OR1 r7⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,OR1 r9⟩⟩,⟨⟨OR1 NG,OR1 NZ⟩,⟨OR1 OI,⟨OR1 OZ,OR1 Pc⟩⟩⟩⟩,⟨⟨⟨OR1 OP,OR1 LQ⟩,⟨OR1 LQ,OR1 Ot⟩⟩,⟨⟨OR1 Oo,OR1 Pr⟩,⟨OR1 Qo,⟨OR1 My,OR1 My⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 My,OR1 NA⟩,⟨OR1 VH,OR1 Sj⟩⟩,⟨⟨OR1 PZ,OR1 PZ⟩,⟨OR1 Oe,⟨OR1 Oe,OR1 Rb⟩⟩⟩⟩,⟨⟨⟨OR1 Rb,OR1 TM⟩,⟨OR1 TM,⟨OR1 St,OR1 Sx⟩⟩⟩,⟨⟨OR1 Sx,OR1 Yh⟩,⟨OR1 Vh,⟨OR1 Vh,OR1 Ux⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR1 Ux,OR1 r57⟩,⟨OR1 Wi,OR1 Wi⟩⟩,⟨⟨OR1 r61,OR1 r66⟩,⟨OR1 iW,⟨OR1 qJ,OR1 Zt⟩⟩⟩⟩,⟨⟨⟨OR1 lG,OR1 r77⟩,⟨OR1 wB,OR1 r81⟩⟩,⟨⟨OR1 r83,OR1 no⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR1 Aqj⟩,⟨OR1 Aqj,⟨OR1 BC6,OR1 BC6⟩⟩⟩⟩,⟨⟨⟨OR1 dji,OR1 Bu5⟩,⟨OR0,⟨OR1 eqQ,OR1 ABU⟩⟩⟩,⟨⟨OR1 Ajo,OR1 AIn⟩,⟨OR1 AIn,⟨(by unfold K3 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K3 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by unfold K3 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K3 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩,⟨(by unfold K3 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let XQ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let tF:ℤ:=(max (za+3*0) (XQ))
  let ALA:ℤ:=(max (-LO-zR) (-Ki-zT))
  let Acz:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AV3:ℤ:=(if 0<Ki then 1 else 0)
  let Aue:ℤ:=(max (0) (NC-oR-za-1+0))
  let AGE:ℤ:=((1+Aue)/2)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let Acg:ℤ:=((AIu+ANv+AJZ)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact Gap74.uci (b 27 (b 13 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 11 (b 10 (l zd) (l oR)) (b 12 (l AGE) (l AL0))))) (b 20 (b 16 (b 14 (l AK3) (b 15 (l AJZ) (l AIu))) (b 18 (b 17 (l ASM) (l ANv)) (b 19 (l AJD) (l ANw)))) (b 23 (b 21 (l AKZ) (b 22 (l AaS) (l AeQ))) (b 25 (b 24 (l Acg) (l ASf)) (b 26 (l AQL) (l YM)))))) (b 40 (b 33 (b 30 (b 28 (l zg) (b 29 (l Ki) (l zh))) (b 31 (l zk) (b 32 (l zl) (l zm)))) (b 36 (b 34 (l AbR) (b 35 (l AV3) (l Aue))) (b 38 (b 37 (l XL) (l oE)) (b 39 (l XQ) (l tF))))) (b 47 (b 43 (b 41 (l ALA) (b 42 (l Acz) (l zo))) (b 45 (b 44 (l NQ) (l zs)) (b 46 (l NC) (l zy)))) (b 50 (b 48 (l KQ) (b 49 (l LO) (l OR))) (b 52 (b 51 (l ((zk)/2)) (l (zl/2))) (b 53 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (l ((zm+1)/2)))))))) (b 89 (b 44 (b 22 (b 11 (b 5 (b 2 (b 1 (l (q (a Kch KAE))) KJR) (b 3 KOD (b 4 (l (o KKY (q (a (a KAR KGC) KAP)))) KAZ))) (b 8 (b 6 (l (q (a KAa KCL))) (b 7 (l (q (a KKT KLU))) (l (q (a (a (a KAd KD8) KAY) KAu))))) (b 9 (l (o (q (a KKx KED)) (q (a (a (a KAg KGC) lX) KAv)))) (b 10 KAk KAl)))) (b 16 (b 13 (b 12 KAn (l (q (a (a KAo KBR) KAq)))) (b 14 (l (q (a (a KAo KBQ) KAw))) (b 15 (l (o (q (a (a KAr KBS) KAt)) (q (a (a KAr KBk) KAx)))) (l (q (a KA1 KFq)))))) (b 19 (b 17 KA4 (b 18 (l (o (q (a (a KA5 KAz) KFt)) KA8)) KGz)) (b 20 (l (o KLY KFf)) (b 21 KLb KLS))))) (b 33 (b 27 (b 24 (b 23 (l (q (a (a (a KBC KAP) KAD) lX))) (l (o KBB (q (a (a (a Kc9 KAL) KAS) KAY))))) KBL) (b 30 (b 28 KKa (b 29 (l (q (a (a KDs KCW) KG4))) (l (q (a KBM KBU))))) (b 31 KBY (b 32 KBc (l (q (a KDG KBf))))))) (b 38 (b 35 (b 34 KbX (l (q (a KxW KHE)))) (b 36 (l (q (a (a KBn KDt) KHG))) (b 37 Kwr Kws))) (b 41 (b 39 (l (q (a KBW KIJ))) (b 40 (l (q (a KBn KHO))) KHQ)) (b 42 KHR (b 43 (l (q KxX)) (l (q (a (a (a KBn KDt) KCG) KCB))))))))) (b 66 (b 55 (b 49 (b 46 (b 45 (l (q KxY)) (l (q (a (a (a KBn KCN) KEi) KCI)))) (b 47 KCR (b 48 KJX (l (q (a (a KKK KCU) KGw)))))) (b 52 (b 50 (l (q (a (a KJY KCX) KDp))) (b 51 (l (q (a (a KAL KCY) KJa))) (l (q (a KCa KHh))))) (b 53 KJb (b 54 (l (q (a KCg KCd))) KJc)))) (b 60 (b 57 (b 56 (l (q (a KC7 KAQ))) KHf) (b 58 KxZ (b 59 KuE KCl))) (b 63 (b 61 KFm (b 62 KJg (l (o (q (a (a KAL KCg) KAS)) (q (a (a (a KAL KCg) KAY) KCr)))))) (b 64 (l (q (a (a Kxa KCK) KCm))) (b 65 KCt KCu))))) (b 77 (b 71 (b 68 (b 67 KCw KC0) (b 69 KC2 (b 70 KJh (l (q (a KDp KAF)))))) (b 74 (b 72 (l (q (a KGw KAB))) (b 73 KLn KC4)) (b 75 KJi (b 76 (l (q (a KAz KC5))) (l (q (a (a Kxa KBD) KCm))))))) (b 83 (b 80 (b 78 KCh (b 79 (l (o KGy KLo)) KJk)) (b 81 KJm (b 82 (l (q (a (a (a (a (a KDE KCY) KJa) KCe) KC8) KC5))) (l (q (a (a (a (a (a KDF KCT) KHh) KC7) KDB) KDC)))))) (b 86 (b 84 (l (q (a (a (a (a (a KDG KCY) KJa) KAx) lX) KCs))) (b 85 (l (q (a (a (a (a (a KDH KCT) KHh) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KCY) KEO) KCW) lX) KAq))))) (b 87 (l (q (a (a (a (a (a KDI KCT) KDs) KCV) KAY) KAt))) (b 88 KDM KDQ))))))) (b 133 (b 111 (b 100 (b 94 (b 91 (b 90 KDS KDT) (b 92 KDU (b 93 KDW KJu))) (b 97 (b 95 KJv (b 96 (l (q (a KDp KA6))) (l (q (a KGw KA2))))) (b 98 (l (q (a (a KC7 KDa) KCY))) (b 99 (l (o KCz (q (a (a KCe KDb) KCT)))) (l (q (a KCV KBS))))))) (b 105 (b 102 (b 101 (l (q (a KCW KBR))) (l (q (a (a (a (a (a (m 15 KAf) KDc) KC8) KDd) KCX) KDe)))) (b 103 (l (q (a (a (a (a KI2 KDb) yO) Kgn) KCs))) (b 104 (l (q (a (a KEO KCV) KIE))) (l (q (a KDf KDi)))))) (b 108 (b 106 KDk (b 107 KDm (l (q (a KDH KDn))))) (b 109 KcJ (b 110 (l (o (q (a (a KxW KHE) KAb)) (q (a (a (a (a KEH KBa) KBT) KDq) KAb)))) (l (o (q (a (a (a KBW KIJ) KBa) KAb)) (q (a (a Kxb KB1) KAb))))))))) (b 122 (b 116 (b 113 (b 112 (l (o (q (a KxX KAb)) (q (a (a (a KDu KBT) KDq) KAb)))) (l (o (q (a KxY KAb)) (q (a (a (a KDu KBN) KB1) KAb))))) (b 114 (l (q (a (a (a (a (a KEC (m (-7) KAf)) KD7) Koo) KDd) (m (-24) KBI)))) (b 115 KN3 KKv))) (b 119 (b 117 (l (o (q (a (a (a KGH KCY) yO) KBk)) (q (a (a (a KBm KCT) KEL) KBQ)))) (b 118 Kxc (l (o (q (a (a KEI KEY) KAi)) (q (a (a KAS KEZ) KAf)))))) (b 120 (l (o (q (a (a (a KFM KLP) KK1) KA0)) (q (a (a (a KAq KLR) KK0) KAz)))) (b 121 (l (o (q (a (a (a KFy KAv) KCT) KDp)) (q (a (a (a KBI KAu) KCY) KGw)))) KRS)))) (b 127 (b 124 (b 123 (l (o (q (a (a (a (a (a (a Kcj KAS) KBA) KCY) KDs) KAx) KBT)) (q (a (a (a (a (a (a KCf KAD) KA9) KCT) KEO) KAw) KCG)))) (l (o (q (a (a (a (a (a KBJ KAi) KCZ) KAt) KAx) KBT)) (q (a (a (a (a (a (a KEC KDe) KAf) KCb) KAq) KAw) KCG))))) (b 125 (l (o (q (a (a (a (a (a (a (a (a (a KA5 KFt) KA6) KA7) KEO) KCV) KIb) KB0) KDp) KCG)) (q (a (a (a (a (a (a (a (a (a KJE KFq) KA2) KA3) KDs) KCW) KId) KES) KGw) KBT)))) (b 126 (l (o (q (a (a (a (a (a (a (a (a (a (a (a KAE KBA) KAY) KHM) KCT) KDs) KDJ) KCr) KCy) KCV) KAx) KFG)) (q (a (a (a (a (a (a (a (a (a (a (a (a KEC KAG) KA9) lX) KBq) KCY) KEO) KBZ) KCs) KCx) KCW) KAw) KBI)))) (l (o (q (a (a (a KFG KAi) KAx) KCG)) (q (a (a (a KFH KAf) KAw) KBT))))))) (b 130 (b 128 Kdj (b 129 (l (o (q (a (a (a (a KPl KBa) KB0) KEf) KBV)) (q (a (a (a (a KBZ KCN) KES) KCD) KDN)))) (l (o (q (a KBN KCG)) (q (a KIf KBT)))))) (b 131 (l (o (q (a (a (a (a (a (a KFH KEO) KIg) KJ9) KHM) KB0) KBt)) (q (a (a (a (a (a (a KFG KDs) KIh) KJ8) KBq) KES) KB3)))) (b 132 (l (o (q (a (a (a (a (a (a (a (a (a (a KAt KK1) KDJ) KLM) KB5) KCY) yO) KDB) KC7) KDa) Kgn)) (q (a (a (a (a (a (a (a (a (a (a KGD KK0) KBZ) KLL) KB1) KCT) KEL) KC8) KCe) KDb) Kgm)))) (l (o (q (a KGH KB3)) (q (a KBm KBt)))))))))) (b 155 (b 144 (b 138 (b 135 (b 134 (l (o (q (a KEi KEH)) (q (a KEj KBh)))) Kc6) (b 136 (l (o (q (a (a KCg lX) KCY)) (q (a (a KiC KAY) KCT)))) (b 137 (l (o (q (a (a (a (a (a KBa KDb) KCT) KCe) KIh) KOF)) (q (a (a (a (a (a KLx KDa) KCY) KC7) KIg) KMx)))) (l (o (q (a (a (a (a (a (a (a (a (a (a KvW KBJ) KDA) KBt) KAf) KLQ) KCT) KCe) KAx) KCy) KBU)) (q (a (a (a (a (a (a (a (a (a (a KvX KDe) KC6) KB3) KAi) KLO) KCY) KC7) KAw) KCx) KDi))))))) (b 141 (b 139 (l (o (q (a (a (a (a KPi KBe) KBq) KER) KBV)) (q (a (a (a (a KDG KDt) KHM) KB7) KDN)))) (b 140 (l (o (q (a (a (a (a (a (a (a (a (a (a KAA KEX) KCT) KEL) KBV) KCs) KBZ) KJa) KCe) KAx) KCy)) (q (a (a (a (a (a (a (a (a (a (a KEM KEV) KCY) yO) KDN) KCr) KDJ) KHh) KC7) KAw) KCx)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a Kxd KAx) KBm) KCY) KCx) KAY) KEO) KC7) KDG) KDt) KDe) KB7)) (q (a (a (a (a (a (a (a (a (a (a (a Kxe KAw) KBW) KCT) KCy) lX) KDs) KCe) KDH) KBe) KBJ) KER)))))) (b 142 (l (o (q (a (a (a (a (a (a (a (a (a (a (a KFK KEV) KDF) KAi) KCT) KDs) KAY) KAt) KC7) KDG) KDt) KBI)) (q (a (a (a (a (a (a (a (a (a (a (a KFJ KEX) KDE) KAf) KCY) KEO) lX) KAq) KCe) KDH) KBe) KFG)))) (b 143 (l (o (q (a (a (a (a (a (a KCV KBN) KCY) yO) KBd) KdB) KBI)) (q (a (a (a (a (a (a Kxf KEi) KCT) KEL) KDI) KdC) KFG)))) (l (o (q (a KEI KAv)) (q (a KAS KAu)))))))) (b 149 (b 146 (b 145 (l (o (q (a KEj KER)) (q (a KEi KB7)))) (l (o (q (a (a (a (a (a (a (a (a KEM KEO) KBN) KBW) KBe) KBp) KBT) KHM) KER)) (q (a (a (a (a (a (a (a KQT KEi) KBm) KDt) KBo) KCG) KBq) KB7))))) (b 147 (l (o (q (a (a (a (a (a KCV KBX) KBt) KCT) KAY) KAt)) (q (a (a (a (a (a Kxf KDj) KB3) KCY) lX) KAq)))) (b 148 (l (o (q (a (a (a (a (a (a (a KZG KCW) KEi) KBm) KDt) KBo) KEb) KB7)) (q (a (a (a (a (a (a (a KBq KCV) KBN) KBW) KBe) KBp) KAb) KER)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a KvW KFG) KCV) KCr) KBT) KBe) KHM) KEX) KBt) yO) KDN) KAf) KBZ) KCe) KDI) KCy) KES)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a KvX KBI) KCW) KCs) KCG) KDt) KBq) KEV) KB3) KEL) KBV) KAi) KDJ) KC7) KBd) KCx) KB0))))))) (b 152 (b 150 (l (o (q (a (a (a (a KgX KCY) yO) KDN) KBZ)) (q (a (a (a (a KgW KCT) KEL) KBV) KDJ)))) (b 151 KPr (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KiA KDC) KBT) KDA) KDj) KDq) KB0) KCT) KEL) KCW) KAf) KDJ) KCy)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a KFK KC8) KC5) KCG) KC6) KBX) KBr) KES) KCY) yO) KCV) KAi) KBZ) KCx)))))) (b 153 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a KFK KCg) KAj) KAd) KA5) KFt) KC5) KCT) KDp) KAi) KCV) KC6) KBm) KCx) KBN)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a KFJ KCf) KAm) KAg) KAy) KFq) KDC) KCY) KGw) KAf) KCW) KDA) KBW) KCy) KEi)))) (b 154 (l (o (q (a (a (a (a (a (a (a (a (a KvW KCr) KBT) KBe) KEZ) KB7) KCY) yO) KDN) KAf)) (q (a (a (a (a (a (a (a (a (a KvX KCs) KCG) KDt) KEY) KER) KCT) KEL) KBV) KAi)))) (l (o (q (a (a (a (a KLK KDt) KBo) KHM) KB7)) (q (a (a (a KxW KBp) KBq) KER))))))))) (b 166 (b 160 (b 157 (b 156 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KD8 lX) KDe) KBX) KB7) KD1) KAD) yO) KBV) KAq) KC7) KEi) KDa)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a KEC KGC) KAY) KBJ) KDj) KER) Kxg) KAS) KEL) KDN) KAt) KCe) KBN) KDb)))) (l (o (q (a (a (a (a (a (a KEr KBW) KBe) KBp) KBT) KHM) KER)) (q (a (a (a (a (a KxL KDt) KBo) KCG) KBq) KB7))))) (b 158 (l (o (q (a (a (a (a (a (a (a lX KFG) KAq) KBZ) KEO) KCe) KCy) KEZ)) (q (a (a (a (a (a (a (a Kct KBI) KAt) KDJ) KDs) KC7) KCx) KEY)))) (b 159 (l (q (a KKG KFY))) (l (q (a KKI KFZ)))))) (b 163 (b 161 KFe (b 162 (l (o (q (a lX KA0)) (o (q (a (a KEC KED) KA0)) (q (a (a KKM KGC) KA0))))) (l (o KGy (q (a KDp KEC)))))) (b 164 (l (o KIt KH2)) (b 165 KSF KF3)))) (b 172 (b 169 (b 167 KdN (b 168 KtV (l (o (q (a KBj KEL)) (q (a KSM yO)))))) (b 170 Kxh (b 171 KE4 (l (o (q (a (a (a (a (a (a (a Kxd KBZ) lX) KFG) KEZ) KEO) KCe) KCy)) (q (a (a (a (a (a (a (a Kxe KDJ) KAY) KBI) KEY) KDs) KC7) KCx))))))) (b 175 (b 173 (l (o (q (a KAx KAi)) (q (a KF7 KAf)))) (b 174 KFI (l (o (q (a KAA KGb)) (q (a KEM KFX)))))) (b 176 (l (o (q (a (a (a (a (a (a (a (a (a (a KAq KDH) KDE) lX) KFG) KEX) KBe) KEO) KAf) KCe) KCY)) (q (a (a (a (a (a (a (a (a (a (a KFM KDG) KDF) KAY) KBI) KEV) KDt) KDs) KAi) KC7) KCT)))) (b 177 (l (o (q (a KFJ KGb)) (q (a KFK KFX)))) (l (o (q (a (a (a (a (a (a (a (a (a (a KAt KDG) KDF) KAY) KBI) KEV) KDt) KDs) KAi) KC7) KCT)) (q (a (a (a (a (a (a (a (a (a (a KGD KDH) KDE) lX) KFG) KEX) KBe) KEO) KAf) KCe) KCY)))))))))))) (d 157 (s 6 9 9 0x13343a390458209613241) (d 121 (s 7 9 3 0x529249b) (d 98 (d 169 (s 6 12 17 0x80a400c2b08ec0158e60031418234108108224124034f61c081) (d 173 (d 171 (d 162 (d 163 (s 8 9 2 0x201a2) (d 19 (s 8 9 2 0x31d13) (d 18 (d 89 (d 164 (s 7 10 8 0x8224a424982049846481) (d 92 (d 90 (s 6 9 15 _hJ) (d 172 (s 6 12 19 0x809804c2b08ec01185805802a0031418214188188204104014f61c881) (d 88 (s 6 11 16 _hK) (s 6 10 13 0x1c72a987140c370c447010c624c23725b)))) (s 6 9 14 (KB _hJ 82 0x1061e6ff060701)))) (d 114 (s 6 11 17 0x3852067b30005120a61c600ca3123108090511e6098c901) (d 164 (s 6 10 9 0x1084c608264581045826441) (d 87 (d 88 (d 92 (d 172 (d 90 (s 6 9 15 _hJ) (s 6 11 18 0x20118918348c8384ea0f00841402980650624418aaa2dc8441)) (s 6 11 16 _hK)) (s 6 9 14 (KB _hJ 82 0x1061e6ff060701))) (s 6 11 14 0x1c24002067968385120c801c28c03946246f89b)) (s 6 11 14 0x1c24002067968385120a605c28c03946246f89b))))) (s 5 6 2 0x832)))) (d 163 (d 87 (s 6 12 14 0x500801b82b2b0ceb0180850580055480c18f58239b) (d 164 (d 89 (s 7 10 8 0x8224a424982049846481) (s 6 12 15 0x500801b82b2b0ceb0180650150580055480c18f58239b)) (s 6 13 15 0x4c0455180708720008003084c31350608241121020415a241))) (s 8 9 2 0x201a2))) (s 6 11 16 0x87223a0098e400450c1141502a082084029e80a0ca81)) (s 6 11 16 0x51f0ac4740131c8008a182282a05410410a08096ca81))) (d 162 (d 163 (s 8 9 2 0x201a2) (d 19 (s 8 9 2 0x31d13) (d 18 (d 3 (d 174 (d 89 (d 87 (d 171 (d 169 (d 88 (d 92 L6 Nt) (d 92 (s 6 8 15 0x818a74474043424044408244515c5b) (d 161 Md (d 161 Lq Mo)))) L7) (s 6 11 15 _hL)) (d 88 (d 175 (s 6 13 17 0x8002c582085ca5070a3982020e4843002908a8860e1e1045c40909b) (d 92 (d 167 (d 165 (d 171 (d 169 L6 L8) LR) (d 123 (d 171 Ls (d 168 Lg Ln)) Mp)) Lo) Nt)) (d 175 (s 6 13 18 0x100058b0410b94a0e14730404189004843002908a8860e1e1045c40909b) (d 92 (d 167 (d 171 (d 123 Ls (d 165 (d 169 (s 6 8 15 0x818a74474043424044408244515c5b) L8) Mp)) (d 165 LR (d 168 Lg Ln))) Lo) (d 161 Md (d 161 Lq (d 171 (d 164 (d 173 (s 7 10 8 0x8224a424982049846481) (d 169 Mo (s 6 11 19 0x80e038c14034ac4728210e6154020419e608209851a2a094c981))) (s 6 9 14 (KB _hJ 82 0x1061e6ff060701))) (s 6 12 22 0xc0906f08d2006011832020832035002c404f1802011c01000c104305161a1010c1)))))))) (d 114 (s 5 11 16 0xe000c0331c71c03a8e48620405942084011e708cb963) (d 92 (d 87 (d 171 (d 169 (d 88 L6 (s 6 9 15 _hM)) L7) (s 6 11 15 _hL)) (d 169 (d 171 (d 88 L6 (s 6 9 15 _hM)) (s 6 11 16 (KB _hL 121 0x4398ee93d63949))) Mr)) (s 6 11 20 _hN)))) (s 6 8 6 0x8f7d67407343)) (d 88 (d 176 (d 90 (d 92 (d 89 (s 6 11 20 _hO) (d 169 (d 171 L6 (s 6 12 23 _hP)) (s 6 11 19 0x62460e2b09a4018290120020c81ac0314224601030821558e041))) (d 89 (d 161 Mc Nz) Mx)) (d 177 (d 174 (d 175 (s 6 11 16 _hQ) (d 92 (d 167 (d 171 (d 169 L6 (d 87 L7 (d 89 (d 165 L8 O0) Mr))) (d 87 M8 (d 89 (d 165 LR (d 168 Lg Ln)) (s 6 11 16 (KB yG 78 0x20180600009292149498c1c43))))) Lo) (d 89 (d 161 Mc Nz) Mx))) (d 92 M9 (d 89 (s 6 11 21 0x58f5d81348138320420181102404724448c0202e00e03833acc5ce0b81) Mx))) (s 6 11 16 (KB _hQ 155 0x3)))) (s 6 10 17 0x9119107141072144212589309004020345a9740601)) (d 114 (d 4 (d 133 (s 5 13 22 0x43ba124000110d086860638508d040a1085322418606006181805822d01010c5c0c20c1) (d 176 (d 89 (d 92 (d 171 (d 123 Ls (d 169 (s 6 8 15 0x818a74474043424044408244515c5b) (d 87 L7 (d 165 L8 Mp)))) (d 90 (s 6 11 20 (MH _hO 210 0x9 138 0x1)) (d 177 (d 174 (d 175 (s 6 11 17 (O5 _hQ 11 0 0x20156391151277acfc9b)) (d 167 (d 87 M8 (d 165 LR (d 168 Lg Ln))) Lo)) M9) (s 6 11 17 (KB _hQ 66 0x1003c628a704d9c7114069c83502281))))) (d 171 (d 161 Md (d 161 (s 6 13 21 0x100061d8ac21a7005808c0ce043000811c0ce004040678c00e0230118bac08232301) (d 169 Mo (d 87 L7 (d 165 L8 (s 6 13 19 0x40088001c3091881c11c0810c3021830c1cf0c10d0470a1d02000208932381)))))) (s 6 12 22 (MH qY 253 0x9 176 0x801)))) (s 5 11 20 0x52056689700066e0cc11441803c0e09c12b2508e0940310b30700e4)) (s 5 10 24 0x14438c4c5070b84204c3149c1705a2700e070cf0310c0c220c380e0385c1))) (s 6 15 23 0x138bea0001903505601008280811520b0056009a823480160c840804100800d3ca8112152c0058002c08b01)) (d 92 (d 176 (d 90 (s 6 12 24 _hR) (d 177 (d 174 (d 175 (s 6 11 17 (KB _hQ 95 0x801e29453826ce38f83800f)) (d 167 (d 171 (d 169 (s 6 9 15 _hM) (d 87 L7 (d 89 (d 165 L8 O0) Mr))) (d 87 M8 (d 165 LR (d 89 (d 168 Lg Ln) (s 6 11 16 (KB yG 78 0x20180600009292149498c1c43)))))) Lo)) M9) (s 6 11 17 0x40071840cf2906c0011e44904602615a12531b441244292))) (s 6 10 19 0x911910680047221072144212589309004020345a9740601)) (s 6 12 23 (KB _hR 193 0x5557d52c6906be0a61181001)))))) (s 5 6 2 0x832)))) (d 163 (d 18 (s 8 9 2 0x32112) (d 19 (d 3 (d 92 (s 6 11 14 0xe08a640e240e1b8870071dc71c30b741dc7843) (d 89 (d 161 (s 6 12 21 0x1400c3c2b08d4006011834020834034002c40cf1804030c10c204105061c0c1) (d 161 Lq (s 6 12 22 0x1c0043c2b08d2006011832020832035002c404f1802021000c104305161a1010c1))) (s 6 11 20 _hN))) (d 88 (s 6 11 16 0x6006a10389030e21421053306701e08413ad45ce0bc1) (d 89 (s 6 12 18 0xa00468687190486100105082093483580b03580041053ed7581b01) (d 114 (d 92 (d 171 (s 6 10 18 0xc20814b60841d80218865089320c4020c5661d0f10481) (d 90 (s 6 12 23 _hP) (d 173 (d 166 (d 4 (s 6 13 22 0x6027048018c0455c0481028e0460440010408045001d0100880462a8061c10454200104) (s 6 12 25 0x4048031810ae0481052011822001081011801101011011830800d0406202115080080081101)) (d 4 (s 6 13 23 0x400cf021261838640f04a041c2871c4145012809e0c880883226a0184030951400a00882881) (s 6 13 24 0x4011c01350b07148260900410114184041a4401200a60d2811833a690182038951000801283281))) (s 6 12 14 0x38a4b014b0432804a4483280503296d0750f281501)))) (s 6 11 19 0xa051708d204a0c8108320415940102380e0ce1892c0f03ce0b81)) (s 6 11 18 0x1408a660c8006388850e21421053506b02c1ad6f0f43d60d81))))) (s 5 6 2 0x832))) (s 8 9 2 0x201a2)))))) ⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR1 r5,⟨OR1 r6,OR1 r7⟩⟩⟩,⟨⟨OR1 r7,⟨OR1 r8,OR1 r8⟩⟩,⟨OR1 r9,⟨OR1 NG,OR1 NZ⟩⟩⟩⟩,⟨⟨⟨OR1 OI,OR1 OZ⟩,⟨OR1 Pc,⟨OR1 OP,OR1 LQ⟩⟩⟩,⟨⟨OR1 LQ,⟨OR1 Oc,OR1 Ot⟩⟩,⟨OR1 PM,⟨OR1 Oo,OR1 Oo⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Pr,OR1 PN⟩,⟨OR1 PN,⟨OR1 Qo,OR1 My⟩⟩⟩,⟨⟨OR1 My,⟨OR1 My,OR1 NA⟩⟩,⟨OR1 VH,⟨OR1 Sj,OR1 Tw⟩⟩⟩⟩,⟨⟨⟨OR1 RC,⟨OR1 Sl,OR1 PZ⟩⟩,⟨OR1 PZ,⟨OR1 Oe,OR1 Oe⟩⟩⟩,⟨⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩,⟨OR1 TM,⟨OR1 St,OR1 St⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR1 St,OR1 Sx⟩,⟨OR1 Sx,⟨OR1 Sx,OR1 Vh⟩⟩⟩,⟨⟨OR1 Vh,⟨OR1 Ux,OR1 Ux⟩⟩,⟨OR1 r57,⟨OR1 ZF,OR1 Wi⟩⟩⟩⟩,⟨⟨⟨OR1 Wi,OR1 r61⟩,⟨OR1 r66,⟨OR1 r73,OR1 qJ⟩⟩⟩,⟨⟨OR1 Zt,⟨OR1 lG,OR1 r77⟩⟩,⟨OR1 wB,⟨OR1 lF,OR1 r81⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r83,OR1 r84⟩,⟨OR1 no,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR1 BC6,OR1 BC6⟩⟩⟩,⟨⟨OR1 dji,⟨OR1 Ajo,OR1 AIn⟩⟩,⟨OR1 AIn,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let AbR:ℤ:=(if 0<zg then 1 else 0)
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AJZ:ℤ:=((zR-zT)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let ANw:ℤ:=((AIu+ANv)/2)
  let AKZ:ℤ:=((AJZ)/2)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  exact Gap74.uci (b 22 (b 11 (b 5 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zX) (b 4 (l zY) (l NN)))) (b 8 (b 6 (l za) (b 7 (l zd) (l oR))) (b 9 (l AL0) (b 10 (l AK3) (l AJZ))))) (b 16 (b 13 (b 12 (l AIu) (l ASM)) (b 14 (l ANv) (b 15 (l AJD) (l ANw)))) (b 19 (b 17 (l AKZ) (b 18 (l AaS) (l AeQ))) (b 20 (l YM) (b 21 (l zg) (l zh)))))) (b 33 (b 27 (b 24 (b 23 (l zk) (l zl)) (b 25 (l zm) (b 26 (l AbR) (l XL)))) (b 30 (b 28 (l XQ) (b 29 (l tF) (l zo))) (b 31 (l NQ) (b 32 (l zs) (l NC))))) (b 39 (b 36 (b 34 (l zy) (b 35 (l KQ) (l LO))) (b 37 (l OR) (b 38 (l ((zk)/2)) (l (zl/2))))) (b 42 (b 40 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (b 41 (l ((zm+1)/2)) (l zT))) (b 43 (l zQ) (b 44 (l Ki) (l zU))))))) (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l (q (a KEf KeB))) KHr) (b 3 (l (q (a (a KAb KCE) KCf))) (l (o KE7 (q (a (a KEb KCI) KCg)))))) (b 6 (b 5 (l (q (a Kpo Kji))) (l (q (a (a (a Ktd KCE) KDN) KBt)))) (b 7 (l (o (q (a Kpp KsO)) (q (a (a (a Kxi KCI) KBV) KB3)))) (l (q (a Kxj KDN)))))) (b 12 (b 10 (b 9 (l (q (a KBQ KEO))) (l (o (q (a Keu KBV)) (q (a KBk KDs))))) (b 11 (l (o KTu (q KUL))) (l (q (a KMa KC8))))) (b 14 (b 13 (l (q (a (a KBq KAM) Km6))) (l (q (a KAq Kgc)))) (b 15 (l (q (a KAw Kgm))) (l (q (a KHB KDi))))))) (b 24 (b 20 (b 18 (b 17 (l (q (a (a Kei KEi) KEY))) (l (q (a KLD KSk)))) (b 19 (l (q (a KBD KIc))) (l (q (a Kei KIe))))) (b 22 (b 21 (l (q (a KGV KMx))) (l KDL)) (b 23 (l (q KMB)) (l (q (a (a (a KBV KBt) KFo) KAF)))))) (b 28 (b 26 (b 25 (l (q (a (a (a KDN KB3) KCp) KAB))) (l (q (a Kh7 KDq)))) (b 27 (l (q (a Kh8 KBr))) Kbx)) (b 30 (b 29 (l (q (a KEf KGC))) (l (q (a (a KFJ KeD) KB0)))) (b 31 (l (q (a KiF KAb))) (b 32 KCc KLS)))))) (b 49 (b 41 (b 37 (b 35 (b 34 (l (q (a (a KAu KDF) KA6))) (l (q (a (a KAv KDE) KA2)))) (b 36 Kxk KSm)) (b 39 (b 38 (l (q (a KAB KEN))) (l (q (a KAF KCK)))) (b 40 Kxl (l (q (a (a (a KCs KES) KC6) Kd8)))))) (b 45 (b 43 (b 42 (l (q (a (a (a KCr KB0) KDA) KeE))) (l (q (a (a (a (a (a KMA KAu) KBr) KER) KDA) KeE)))) (b 44 (l (q (a (a (a (a Kpt KHM) KAM) KBV) KCm))) Kpu)) (b 47 (b 46 Kpv (l (q (a (a KER KD4) KAv)))) (b 48 Kpw (l (q (a (a (a (a (a (a KKp (m 15 KB0)) Kxm) KC6) (m 6 KBZ)) KCp) KC8))))))) (b 57 (b 53 (b 51 (b 50 (l (q (a (a (a (a (a KFB KB5) KGg) KBZ) KcY) KIv))) (l (q (a (a (a (a (a KP2 KB0) KC7) KDN) KcY) KCm)))) (b 52 (l (q (a (a KHM KAI) KIO))) (l (q (a KAt Kgb))))) (b 55 (b 54 (l (q (a KDH KDi))) (l (o (q (a (a (a KBD KBN) KEZ) KBo)) (q (a (a (a (a KCG KBI) KAD) KTS) KBo))))) (b 56 (l (o (q (a (a (a KBD KIc) KBI) KBo)) (q (a (a (a (a KCG KBI) yO) KOF) KBo)))) (l (q (a (a (a (a (a KwY (m (-7) KB0)) KwX) (m 10 KBV)) (m 6 KBZ)) (m (-24) lX))))))) (b 61 (b 59 (b 58 KfC KL1) (b 60 KJ7 KAJ)) (b 63 (b 62 (l (q (a (a KAy KB0) KBw))) KFk) (b 64 (l (o (q (a (a KBV KBw) KAi)) (o (q (a (a KBw KsO) KAi)) (q (a (a (a (a KBV KB3) KFJ) KCI) KAi))))) (b 65 (l (q (a (a (a (a (a KCx KAv) KDq) KA5) KBV) KIv))) (l (o (q (a KCy KAw)) (q KhI)))))))))) (d 65 (s 4 10 12 0x501414814415c1128ca55092b1e7bb) (d 63 (s 4 10 16 0x404304850315441044c2400820d5234050fce900) (d 63 (s 4 11 16 0x3420c1209a314a384109b23403481aa433423bed51a0) (s 4 10 18 0x10410344430dc112841010022054c318443044198e860)))) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR1 r5⟩,⟨OR1 r6,OR1 r7⟩⟩⟩,⟨⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,OR1 r9⟩⟩,⟨⟨OR1 NG,OR1 NZ⟩,⟨OR1 OI,⟨OR1 OZ,OR1 OP⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 LQ,OR1 LQ⟩,⟨OR1 Oo,OR1 Qo⟩⟩,⟨⟨OR1 My,OR1 My⟩,⟨OR1 Sj,OR1 PZ⟩⟩⟩,⟨⟨⟨OR1 PZ,OR1 Oe⟩,⟨OR1 TM,OR1 Ux⟩⟩,⟨⟨OR1 Ux,OR1 r57⟩,⟨OR1 Wi,OR1 r61⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r66,OR1 iW⟩,⟨OR1 r73,OR1 Zt⟩⟩,⟨⟨OR1 wB,OR1 lF⟩,⟨OR1 r81,OR1 no⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR1 Bu5⟩⟩,⟨⟨OR1 ABf,OR1 Bir⟩,⟨OR1 Ajo,⟨OR1 u75,(by unfold K3 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((za+1-1-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let AL0:ℤ:=((za)/2)
  let AK3:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((zX)/4)
  let ASM:ℤ:=((zY)/4)
  let ANv:ℤ:=((zU)/4)
  let AJD:ℤ:=((NN)/4)
  let AaS:ℤ:=((AIu)/2)
  let AeQ:ℤ:=((AK3)/2)
  let ASf:ℤ:=((AIu+ASM+AK3)/2)
  exact Gap74.uci (b 21 (b 10 (b 5 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (b 4 (l zU) (l zX)))) (b 7 (b 6 (l zY) (l NN)) (b 8 (l za) (b 9 (l zd) (l WQ))))) (b 15 (b 12 (b 11 (l oR) (l AL0)) (b 13 (l AK3) (b 14 (l AIu) (l ASM)))) (b 18 (b 16 (l ANv) (b 17 (l AJD) (l AaS))) (b 19 (l AeQ) (b 20 (l ASf) (l YM)))))) (b 32 (b 26 (b 23 (b 22 (l zg) (l zh)) (b 24 (l zk) (b 25 (l zl) (l zm)))) (b 29 (b 27 (l XL) (b 28 (l XQ) (l tF))) (b 30 (l zo) (b 31 (l NQ) (l zs))))) (b 37 (b 34 (b 33 (l NC) (l zy)) (b 35 (l KQ) (b 36 (l LO) (l OR)))) (b 40 (b 38 (l ((zk)/2)) (b 39 (l (zl/2)) (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)))) (b 41 (l ((zm+1)/2)) (b 42 (l zQ) (l Ki))))))) (b 31 (b 15 (b 7 (b 3 (b 1 (l (q (a Km3 KCk))) (b 2 (l (q (a (a Kdu KCK) KFl))) (l (q (a KEN KAG))))) (b 5 (b 4 KHr (l (q (a (a KAb KCL) KCf)))) (b 6 (l (o KE7 (q (a KwQ KCg)))) (l (q (a Kpo KuF)))))) (b 11 (b 9 (b 8 (l (q (a (a (a Ktd KCL) KDI) KB0))) (l (o (q (a Kpp KIP)) (q (a (a (a Kxi KCP) KBd) KES))))) (b 10 (l (q (a Kxj KDI))) (l (o (q (a Keu KBd)) (q (a KBk KDs)))))) (b 13 (b 12 Koe (l (q (a (a KBt KAM) Kgm)))) (b 14 KG5 Kxn)))) (b 23 (b 19 (b 17 (b 16 KxM (l (q Kxo))) (b 18 (l (q (a (a (a KEq KCG) KFG) KHG))) (l (q KQK)))) (b 21 (b 20 (l (q (a (a (a KDI KES) KCp) KAB))) (l (q (a Kh7 KIJ)))) (b 22 (l (q (a Kh8 KHO))) KSa))) (b 27 (b 25 (b 24 (l (q (a KEN KGC))) (l (q (a KKf KB7)))) (b 26 (l (q (a Kh4 KAb))) KCc)) (b 29 (b 28 KLS Kps) (b 30 Kxk KMp))))) (b 46 (b 38 (b 34 (b 32 (l (q (a (a KBw KAq) KB7))) (b 33 Kxl KAJ)) (b 36 (b 35 (l (q (a (a (a KeA KER) KeB) Kd8))) (l (q (a (a (a KeC KB7) KeD) KeE)))) (b 37 (l (q (a (a (a (a (a KC6 KAv) KIJ) KCD) KeB) Kd8))) (l (q (a (a (a (a (a KDA KAu) KHO) KEf) KeD) KeE)))))) (b 42 (b 40 (b 39 (l (q (a (a (a (a (a KAw KAv) KIJ) KAt) KBd) KIv))) (l (q (a (a (a (a (a KBZ KAv) KB3) KAM) KBd) KCm)))) (b 41 KeG Kpv)) (b 44 (b 43 (l (q (a (a KEf KD4) KAv))) Kpw) (b 45 (l (q (a (a (a (a (a (a KLp (m 15 KB7)) Kxm) KeB) KeK) KCp) KBG))) (l (q (a (a (a (a KCB KGg) lX) Kgb) KIv))))))) (b 54 (b 50 (b 48 (b 47 (l (q (a (a (a (a Kd3 KC7) KDI) Kgb) KCm))) (l (q (a (a KB3 KAI) Kgn)))) (b 49 KxP KDm)) (b 52 (b 51 (l (o (q (a Kxp KBq)) (q (a (a (a (a KCN KBT) KBI) KOF) KBq)))) (l (o (q (a Kxo KBq)) (q (a (a KxR KOF) KBq))))) (b 53 (l (q (a (a (a (a (a KsJ KpW) KsO) KpX) KeK) (m (-24) KBD)))) KJ7))) (b 58 (b 56 (b 55 Kd2 KFk) (b 57 (l (q (a (a (a KBd KB0) KFo) KAF))) (l (o (q (a (a KBd KBw) KAi)) (o (q (a (a KBw KIP) KAi)) (q (a (a (a (a KBd KES) KFJ) KCP) KAi))))))) (b 60 (b 59 (l (q (a (a KDI KFK) KAf))) (l (q (a (a KC5 KAf) KAA)))) (b 61 (l (o (q (a KBd KEC)) (o (q (a KDI KEC)) (q (a (a KEN KB7) KAA))))) Ken)))))) (d 57 (d 61 (d 60 (s 5 11 12 _hS) (d 60 (s 6 7 2 0x22f6) (s 4 10 15 0x140500511452008457044a3500a65052552bbb))) (s 4 10 16 0x40c3148855104113090120d000cd234050ace102)) (d 57 (d 61 (d 60 (s 5 11 12 _hS) (d 60 (s 6 7 2 0x22f6) (s 5 11 14 0x140280142285200e114e084a1a8028ca052876b))) (s 4 11 16 0x4041c040b621ea70418ac240240d000136c6833cc202)) (s 4 11 13 0x500a01415003114e10546aa10a22b3a40a2))) ⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR1 r6⟩⟩,⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,OR1 r9⟩⟩⟩,⟨⟨⟨OR1 NG,OR1 NZ⟩,⟨OR1 OI,OR1 OZ⟩⟩,⟨⟨OR1 OP,OR1 LQ⟩,⟨OR1 Oo,OR1 Qo⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 VH,⟨OR1 Sj,OR1 RC⟩⟩,⟨⟨OR1 PZ,OR1 PZ⟩,⟨OR1 Oe,OR1 Oe⟩⟩⟩,⟨⟨⟨OR1 Rb,OR1 TM⟩,⟨OR1 St,OR1 Ux⟩⟩,⟨⟨OR1 r57,OR1 Wi⟩,⟨OR1 r61,OR1 r66⟩⟩⟩⟩,⟨⟨⟨⟨OR1 iW,OR1 r73⟩,⟨OR1 r77,OR1 wB⟩⟩,⟨⟨OR1 r81,OR1 r84⟩,⟨OR1 no,OR0⟩⟩⟩,⟨⟨⟨OR1 Jfg,OR1 Bir⟩,⟨OR1 eqA,OR1 Ajo⟩⟩,⟨⟨OR1 Ajo,OR1 mX⟩,⟨OR1 BXE,(by unfold K3 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
