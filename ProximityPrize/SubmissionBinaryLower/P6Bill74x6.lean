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
private def oU:=0x1b8de3fc9fe47d22159b68df0800b3071de3caf6087f
private def kY:=0x413d02c51ea09f1afa77b4d3774d4d37b4d4d324b3bfbda4bda8514292825412f04f7c236e851
private def iZ:=0xe1ff3b6766cfd9446bf93f3e5c9a4f55178e94ba6424d4d9b4a13d80467c13f46e4d51c13
private def oJ:=0x14b1c4466397594c9815722c68e67919467405857a4a33a604d19178383c5a28ce51913a3294611ca2fe2c916359cbde2ccca33a3a320e587f8b37
private def rZ:=0x9e1f0fe7e7c9f198e3d407988f4cca32144c3b1ea1fda08c82633e3f0f684
private def jY:=0x1c007001804400292060002528060804301980d40250086051c1010e1c00707
private def oK:=0x203a00203101707103083500540c1440218408210820170508e083103101103
private def tY:=0x180e800180c801542cb835001440a450c021c143800824601541468e100c3030c00a004804501
private def yG:=0x28075c0840029122040205407502040550082010c102051008403441078c0e051004412802
private def yH:=0xc0dc00305543881ce007408ca18084081021030204602a840400248306185
private def qY:=0x604200980020012384044188012009006004605300b00d000b01400900880438d3021c16e04b81
private def zI:=0x20630c821011f77c3346d0249480084203b112
private def _hc:=0x2ab38251c052082a0320410104170850150208314114208109c143
private def yF:=0x30a809c048e06409834590140101
private def _he:=0x31260d806ae124058c231051190670d0b409024088020e01
private def _hf:=0x40220a706400440401203408202205804205087402802800591102708401
private def _hg:=0x143ec1543500aad0820351823081ac050fc24e208220840885381
private def _hh:=0x20c10220210310014031580810180340108040220520408e280285181
private def _hi:=0x8cb50052f21514050a086a05105046182a02a007c33831c2104102102103103881
private def _hj:=0x200e6002015c07181d3004d02f1440084040c08506040480170101800448403100c081
private def _hk:=0xa00203201706200300202083500540d0120a10b203082100409806096202101
private def _hl:=0xa00203401706200303083500540d0120a20b203082100409804101096402201
private def _hm:=0xa8b600d0072e610604180d083023058843050c728288288084338730518b981
private def _hn:=0x206e190022f4208150410220b0108284740500a002cb20a209c4201
private def _ho:=0x100709303600d018610c40a2190338340c8110120240440081c01
private def _hp:=0x201103f0c80117a1040a8208098020b010830c640500a003cb210e1601201
private def _hq:=0x40601335032310882484405804088220c9680881
private def _hr:=0x401ae2020900111fa414223a8190083002041021410409204901d416a0290648d2e17019703481
private def _hs:=0x80e06cc142fc060090510041501201e05c028188d405c1a00d01
private def _ht:=0x40a30a641310106881e09080403301280701882880983386209a88981
private def _hu:=0x7169050209260303900900402c09c03032002044b301
private def _hv:=0x81dc8419074390c2208044c8021202
private def _hw:=0x19166105d0490698340d02880406a04a028198530281a4640880900d4018420021cc1
private def _hx:=0x1010c5a8018d082597a83181192b08181
private def _hy:=0x405404c1520092812400822058050204638a
private def _hz:=0x6042c138414033e4440c02d16418822c22c21c14402c244244134265554a
private def _hA:=0x20230160010021a3e60810106901102a070130430060681b026022094a9ca
private def _hB:=0x817034050220100409c0205084488022c8247202
private def _hC:=0x68438140004437e48408038f0814c19023841c02018001024824811c24d538a
private def _hD:=0x30340502205027010144e02410802050340902409032488021501
private def _hE:=0x2017083004043c1211802202202108103802800283110705300201401
private def _hF:=0x8084031c810020f301481800201203103a0060240010140160248248d404705902481
private def _hG:=0x50643a80a0492082022024021033082022001812c02840c040b1c12802852c1
private def _hH:=0x400bc81420586201202a070020220440e01b02602a094030138061902904702600c2bc1
private def _hI:=0x60028cc0011070260560030460870270010710a601706104
private def _hJ:=0x30261d4367ddf0cd0b300ce409461044053192
private def _hK:=0x1012018398009e36720983300308c2e014c608213580c50
private def _hL:=0xa0d8062d5e37c3392cc033902a184113d50
private def _hM:=0x90f2014033832000800854002024c7482202101a0220420210208d802a18710
private def _hN:=0xa0f201603504080085200302547502202101b1b802a8110509070c103
private def _hO:=0x511606a0c4004008c6095d88b50a206aa84580541c28390
private def _hP:=0x1290022100905c5740911044019c8450
private def _hQ:=0x4a400868020120b8ae8122208802d1308450
private def _hR:=0x8152010c8347ddf0cd1b4092130c800842d438c3
private def _hS:=0x10344d0981074f2a10fc1859250281e1714a5d0
private def _hT:=0x39b4e3021dfc5c1591dc28b1490482e2728c9d8a3
private def _hU:=0x10241a0e341072020c23100208812089321c8320482
private def _hV:=0x206401c2f01a12e1143bcf70280e0320011a405c329021420c40a82
private def _hW:=0x21920c4647d2f20a022184022901408871008123113
private def _hX:=0x8224c0d0c5c39b062e81613152510
private def _hY:=0x4053042151f8534048190010a10a80921882082335009d0
private def _hZ:=0x83401100e0cebc052082084320680c204c9390
private def AWq:=0x8338260678f8113070280c4204c202405c40c392e40081083
private def AVL:=0x8070041aa3e7c5342d8061f064321f
private def AVM:=0x48310014280208c40140220141440640430130208108f38c303
private def AV6:=0x90c223fdf19c0a0282812089b068108440bf
private def AXp:=0x8530ba22830202a01502a0210118e20244320040124124018e1c8400402203
private def AbW:=0x204c010084869f2f8b904418dc18a910
private def Adl:=0x8340170875e029041042190340610260c47390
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
private abbrev JA:=(uM 0x41cf450)
private abbrev JB:=(uB 0x5210087)
private abbrev JC:=(uA 0xbd4b4b)
private abbrev JD:=(uHj 0x3ebcb19a3827a439259048468f9a78e8794b0472cb6)
private abbrev JE:=(d 98 JD (uBp 0x5f0ebe1704db12e8ba2ee0f2a25da3864b74408297024fa77))
private abbrev JF:=(jU 7471510 0x2337f5011d999382fe6107e5e4e64f1d350ca06149f12e7231)
private abbrev JG:=(uEU 0x3d9e685e4a53897ab6b1d17072b2338f66463a4fd060602f6e6e77)
private abbrev JH:=(uB 0x5813a80)
private abbrev JI:=(d 135 (uB 0x40988bf) (uB 0x4d18a8c))
private abbrev JJ:=(jU 9603609 0xee1848841901dcc363f4b214e21ac6405718886383215a42fd86c5e861049290b3)
private abbrev JK:=(uAz 0x81aec884d)
private abbrev JL:=(uA 0xba4b4c)
private abbrev JM:=(uAz 0x80258d24e)
private abbrev JN:=(uWp 0xe310fb9c0af00915e48775a8266bdfc352540fb1fa7822431405195f6b14c1067)
private abbrev JO:=(d 97 (uEK 0xfc7e7c1af221c4a33434aa9045c53344a55fadc5a557) (s 4 11 26 0x244503a00a15910a1640501211205063c5412411c6900c8944602f91448801069059430a))
private abbrev JP:=(s 4 12 22 0x700c04ba10802619a03064414113028c04628c22367814643014474804859a878a)
private abbrev JQ:=(uDQ 0x5fbd7ce179ebd35ec9f563d7ca5ccff95e2d881052c1810befdbf)
private abbrev JR:=(uSf oU)
private abbrev JS:=(jU 5348116 0xdc6f2765c890fc8fa442b36d1be0933071de3caf6047f)
private abbrev JT:=(jU 4201234 0x2d8ea97306562ea84291d41474798106d4b445bb4)
private abbrev JU:=(uAR 0x801303758d)
private abbrev JV:=(uAR 0x8052c3758d)
private abbrev JW:=(uAc 0x200e435115ae62)
private abbrev JX:=(uAc 0x2009f35275284d)
private abbrev JY:=(uBl 0x28d4110d)
private abbrev JZ:=(jU 3187724 0x78cf8a0a21100563a12f06d)
private abbrev Ja:=(d 218 (jU 5350291 0xd9bd02949ef9303e68910e0f1d071a24d28287951bf0ff) JZ)
private abbrev Jb:=(uB 0x5a90087)
private abbrev Jc:=(uAF 0x4d52e82631008058)
private abbrev Jd:=(uBa 0x21d)
private abbrev Je:=(jU 12915221 kY)
private abbrev Jf:=(uEP 0x5f1489522f0b802d6897495954625c7662c57babf)
private abbrev Jg:=(uAA 0x9b58426621203c)
private abbrev Jh:=(jU 5282332 0x8c5efcf32ad2314e2e684934a60b23fb41720992912c928e4)
private abbrev Ji:=(uJA 0xc3108530882c332300c82210b00822f65b188272)
private abbrev Jj:=(uGo 0x3738bfd1f488d344da46f842059838ef1e7fa47497)
private abbrev Jk:=(uEl 0x804a429844161a11806430889042f65c20c250)
private abbrev Jl:=(uAR 0x8055c21490)
private abbrev Jm:=(uQX iZ)
private abbrev Jn:=(uY6 0x787cbaabba6e94f4689a5209c579b051125175d75365c8bd23061ebb7)
private abbrev Jo:=(jU 15045276 oJ)
private abbrev Jp:=(uLx 0x3861c3e7fd123a69cfad1952921bdf78808bde3d117b8b841c3cfdee8f723d91c01327195a80086edb49ef23bdcdf404)
private abbrev Jq:=(uVV 0xf83f979d5eef7327d1f4c7150599ebb85120759e5d8161da9e05990ccc8e80f73d1e4)
private abbrev Jr:=(uPo 0x5854f739a8bc4dec9c9ae23b4786e2b002a2ef4676e13)
private abbrev Js:=(jU 5315346 0x270584ffc8f2d223a6a144f6a069dc7149450f)
private abbrev Jt:=(jU 11834011 0x70c70fafe891a69cf5a354a90dcbfbc8097bcf44bdcb854aa977ba3297ba5723819caab0d086e3e1a27ef237b970f5f0d13)
private abbrev Ju:=(jU 5280411 0x3e1ead763aee9b653d1c4e63436bdd842a532c8f5d75765d9c8c071ebb7)
private abbrev Jv:=(uSf 0x6e379ff1ff8d22359b48df0840b3071de3cbf60897)
private abbrev Jw:=(uYg 0x5c5e5ee7799569189e5ccc413a0fed0b904c8f470ad48e4)
private abbrev Jx:=(uNv 0x8879a3aeaae69ba53d1a26946d5579b051464a2eba6a6cb8ad3061ebb7)
private abbrev Jy:=(uIJ 0x8030a068a40a861092)
private abbrev Jz:=(jU 11737751 0x89c44fdfde471d3b4b3ecb46af13e4802837789139113678aff2657444e848d0448761af8be7f44fdf)
private abbrev J0:=(uSe 0xe17dbb1aaf675a791ea51a29112bacc21c48c8555cb2594b8457e91d02ed76f)
private abbrev J1:=(uPf 0x277c4effcfc92392ff45e97a5989de4ecf2210b689d9e7926277b11260ece7b233b37614ec24576f52852cd4a679d80ecedea54)
private abbrev J2:=(uSS 0x220f03ebae6af7f524f47a46d15d36042c8d572f9352e2a700ed76f)
private abbrev J3:=(jU 15045276 (MH oJ 421 0x14144a64508bd5 212 0xe69))
private abbrev J4:=(jU 3152660 0x61c1cafce64208731265f1112102930c25d563f)
private abbrev J5:=(jU 5348125 0x1c2f87b1a57b3ad3c47a9468a444aeb3087123215572c9652e113c4fa23a05dae6f)
private abbrev J6:=(uPk 0x1c23e5f88c6304c482719a1ac37)
private abbrev J7:=(jU 10492699 0x3863879bba2479a53f6892954375ef20127bcba24f7270a48a70e0f743293dd15c87033a4450d10db4363de473dcde86c)
private abbrev J8:=(jU 5315356 0x1e0fafae52bddd493c8ea228890ae9b0142122aae5d26a5c42fa23819ae6f)
private abbrev J9:=(jU 11836187 0x70c387f0fd111d34d3eb4654a486f7de2022f78f445ee2e12955af72328bdc95c47019e554c3410ddc353de23bdc5c3cbf0d4)
private abbrev JAA:=(jU 7346976 0xb85f9f4e4746675f9992a96d4f1394e5591691912af82686806c820b04b5e848464b05acb44e47270491cb4)
private abbrev JAB:=(jU 3185437 0x585dbcaf5d2655a462f14cac082207f355052099248e488e4)
private abbrev JAC:=(jU 3187593 0x1c2d7f5592c4fe60c8)
private abbrev JAD:=(jU 3187593 0x1c2d1f5592c4fe60c8)
private abbrev JAE:=(jU 3187593 0x1c2c9f5592c4fe60c8)
private abbrev JAF:=(jU 3152659 0x103172bf3990c749845444744860a58a7d11cc)
private abbrev JAG:=(jU 12722973 0x1dcc27bf0f9ebe150f8e81899135d53be203724ef89ebc49df3e130a849de04f7101c8dd5c2e53128135c829aa9df627b893becee626254)
private abbrev JAH:=(uFL 0x80143438826a492)
private abbrev JAI:=(uE 0x83745d5650)
private abbrev JAJ:=(jU 5345949 0x137abae8d2e2fc4f9e589af1378d32d3275d5d257306387b10c3c8d9bb13)
private abbrev JAK:=(jU 4266766 0xb85c1f6c575a4475a8ded40d771d5f)
private abbrev JAL:=(uG 0x1005b14d3856)
private abbrev JAM:=(uDU 0x703f87b5537cbc158f45e63da3930f12708e6491ce923aa212bc8938900013048f47476f04)
private abbrev JAN:=(jU 5249820 0x1fb75afcda84e470c890944515a68412242090d59313258517e28e42d006d66f)
private abbrev JAO:=(jU 6396824 0x1fc1ebe931bfa557e89b27c881d28ef464c2ba324118414d31f4447a4)
private abbrev JAP:=(uB 0x565008a)
private abbrev JAQ:=(uBT 0x4060c874492c8241211908450)
private abbrev JAR:=(uOE 0x4f3eee7a394a3a46e0da4aa1554800f527b560499513308cfa8837113)
private abbrev JAS:=(jU 10490650 0x1bfa78de17c06c8dd22d46c4da709d55991b48d91b8463756569c6fc0b91752311951958dc4c8b0f46cdc2e13)
private abbrev JAT:=(uEl 0x8580225844161a11806430889042f65c20c250)
private abbrev JAU:=(uJA 0x181078530882c362300c82210b00822f65b188272)
private abbrev JAV:=(jU 5249948 0x3e0f58ce6d415c322425114569a1048908243564c4c96142fc51c85a00c9cac6f)
private abbrev JAW:=(jU 5348113 0x5f375edf1952bae9aa5a69ae4889a58307fa94b7)
private abbrev JAX:=(jU 10720027 0x6709be9fb8cd806cee9591342a226cd064440da27b08bc4b2884c8460f9b21e89d6058244e6644c8e2226ea2737)
private abbrev JAY:=(jU 9642907 0xcd5bc9fcc4c8dd16e2188b71cc36996f231c2d25a2587d19ade3880106225bc8018052de2d119e2b7c004)
private abbrev JAZ:=(jU 4270992 0x400c7fccc67e9627c161c040c259d41056804)
private abbrev JAa:=(s 8 10 8 0xaf91540d014111143900)
private abbrev JAb:=(jU 3185676 0x1e93ca15f5b1ab32025e08e4)
private abbrev JAc:=(d 257 JAa JAb)
private abbrev JAd:=(jU 3154834 0xa3454af0daa91a408c99144270835a9513f)
private abbrev JAe:=(jU 5319568 0x7ecbccfac163c2c1c12c19698908b9601660308)
private abbrev JAf:=(uRD 0x3259abff4cc410047316459508273647e61bfee769ccf9a326ca4e6f)
private abbrev JAg:=(jU 8561560 0x655bc9f9832368b621116c721b196e4630b0801b0963e89adc701c096f85b8b08ce2b7d)
private abbrev JAh:=(jU 6396949 0x1bcf7e07f4c27d2234d12948cf96345061068ef1e0ff5b0a097)
private abbrev JAi:=(jU 5348371 0x6f53f83ff1a446b365308972840b3009fc79a627d82097)
private abbrev JAj:=(jU 4269073 0x6b0f7d2c90acf2208782082c403fd5be20a10f)
private abbrev JAk:=(jU 4267025 0x2f53f6c15d6915e59588b1845013f1cd629e097)
private abbrev JAl:=(jU 4201491 0xf7fd50a507ea08ba52694090cf9ca87f94245b877)
private abbrev JAm:=(uI 0x8c50674b)
private abbrev JAn:=(uA 0xb54e4d)
private abbrev JAo:=(uC2 0x2fc5e9c57bb5b0b1f3b37a8f8d82926222a28280c0bd2fa733)
private abbrev JAp:=(uB 0x401849b)
private abbrev JAq:=(jU 4266771 0x78d17d5548703f7bd74c71bd3c0544105e47c97)
private abbrev JAr:=(jU 4268943 0x7c6f4a3f2e443851a153823c1802f10f)
private abbrev JAs:=(d 183 JAr (jU 5315355 0x5cce91f9e7c13d1d1490c2896e35096528611c18631308fb90b6cd447))
private abbrev JAt:=(jU 4266896 0x3f7fd76d56530893421800bf84f511)
private abbrev JAu:=(uVM 0x1fc4e7e4fc1d55e6bd31eab686943306cf7e53caf7c6a2d)
private abbrev JAv:=(uQW 0x2feb2bf6a5f15f5052a1a5f3b5d1de5f21aa8029f00488f4d532fda3ccbe80e08d)
private abbrev JAw:=(uA 0xbd4d51)
private abbrev JAx:=(uL 0x34cf)
private abbrev JAy:=(uAz 0x9217c924f)
private abbrev JAz:=(d 57 JAx (d 94 JAy (d 67 (jU 9638548 0xff96831d2c4f31f9396310f7c9e9f47a1c16edf14d0bac5617cc8f447) (uHF 0x45cc834a527c0459ca2a3c9ecc0493e52007b7aa3a9a97e23d98bf))))
private abbrev JA0:=(d 94 (uAG 0x1f4b3d45d69d655a503d1a3c98008539669f5e0f) (uMl 0x39e0b61464e8630739e708999ce48ceb24c4227c4ec362b0d94c71caa48bf63))
private abbrev JA1:=(uK 0x8d686641405f)
private abbrev JA2:=(uGo 0x1bf7f37f3bd32359b49944b942059833f1e69d3b04a7)
private theorem bk {c:Context} {g:AZV} (i:Nat) (l:known c (follow g i false) ->False) (r:known c (follow g i true) ->False) (h:known c g):False:=
 (choose h i).elim l r
private def NT:=XO d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI].getD i JA) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(ubA),(uH0),(uHF),(uG),(uAz),(uDF),(uDG),(uFe),(uC8),(uSc),(s 4 13 24),(uBW),(uJ0),(uAf),(uB),(uAu),(uWY),(uAR),(uGc),(uJK),(uKo),(uE3),(uJe),(uBX),(s 4 13 22),(s 4 11 20),(uAI),(uDQ),(uWU),(uGy),(uXx),(uXe),(uBz),(uLv),(uMg),(uGz),(uJ1),(uJs),(uGK),(uHB),(uDM),(uIc),(uDP),(uQK),(uZo),(uTN),(uGM),(uB3),(uAO),(uHo),(uXF),(uMu),(uMP),(uJq),(uOS),(uDO),(uFu),(uOb),(uLQ),(ua8),(uJX),(uTe),(uKl),(uMp),(uQh),(uYb),(uEA),(uIq),(uT9),(uEy),(uMO),(uOA),(uMy),(s 3 14 23),(uFm),(s 4 12 24),(uDq),(uAT),(s 3 8 27)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 4 7
theorem SdW {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU:ℤ}
 (r0:AC6 Lr KW)
 (r1:sX Lr KW)
 (r2:WB NP KW)
 (r3:A7c NP PK Lr)
 (r4:A0T NP KW PK Lr)
 (r5:0<=Nb)
 (r6:AWr Nb PK KW x8)
 (r7:bZx Nb PK KW x8)
 (r8:AC6 Nb MI)
 (r9:sX Nb MI)
 (NG:AGY x8 LH)
 (NZ:ABR x8 LH)
 (OI:AFD MJ Ri LS)
 (OZ:AGY x5 LU)
 (Pc:AGY x4 Kp)
 (Nu:AGY x7 KN)
 (Qg:Cz7 MJ Ri La)
 (OP:AGY Kp Ku)
 (LQ:ABR Kp Ku)
 (Oc:AGY LU KV)
 (Ot:ABR LU KV)
 (O6:AGY KN KL)
 (PM:ABR KN KL)
 (Oo:0<=x8)
 (Pr:0<=Mq)
 (PN:Ar3 x8 Mq Nk RG)
 (VR:AUk x8 Mq Nk RG)
 (UW:AFD PK Nk MJ)
 (Qo:ABe PK Nk MJ)
 (PT:0<=Lr)
 (My:sX Lr PK)
 (TS:AN7 KW NJ)
 (NA:APf RG)
 (Vo:0<=TU)
 (Vg:ARH Nk x9 x0)
 (WK:AXK Nk x9 x0)
 (yk:AFD x1 x9 MD)
 (VH:ABe x1 x9 MD)
 (Sj:BD7 PK Lr KW x8 x2)
 (XZ:ABe NP x8 x2)
 (Tw:ASh Nk MJ x8 x2 MI x1)
 (Rk:0<=MJ)
 (RC:0<=OV)
 (Sl:0<=x3+NJ)
 (PZ:ATp MJ Ri)
 (Oe:Ap2 x5 NJ x8 x2)
 (Rb:AyP x5 NJ x8 x2)
 (TM:Ahc x6 Nk MJ Ms x8 x2)
 (St:AmT x6 Nk MJ Ms x8 x2)
 (Sx:Acp x4 Nk MJ x3 x8 x2)
 (r50:Af4 x4 Nk MJ x3 x8 x2)
 (r51:Abo x7 Nk MJ Ri x8 x2)
 (ZM:BLT x7 Nk MJ Ri x8 x2)
 (r53:ATp x5 x6)
 (Yh:ALU x6 x4 x7)
 (Vh:iX MJ MD)
 (Ux:WB MJ MD)
 (r57:iX RG x0)
 (Zy:WB RG x0)
 (ZF:Bbf Ms OV Nk)
 (Wi:iX Ri TU)
 (r61:WB Ri TU)
 (lS:CYM NJ OV x8 x9 Nk LH)
 (r63:ABe MJ Ri LS)
 (r64:sX x5 LU)
 (r65:sX x4 Kp)
 (r66:sX x7 KN)
 (yU:B6D La O9)
 (iW:Avo Kp Ku MU)
 (kQ:Fy7 KV MU Kp KL)
 (oL:0<=10*NJ+(-7)*Ms+(-1)*OV+2*x8+9*x9+(-7)*Nk+4*LH+10*Ri+5*O9)
 (r71:0<=3*NJ+(-1)*Ms+(-3)*OV+(-1)*x8+2*x9+6*LH+6*Ri+3*O9)
 (r72:0<=9*NJ+(-6)*Ms+(-2)*OV+5*x8+25*x9+(-14)*Nk+4*LH+27*Ri+3*O9+4*MU)
 (r73:0<=23*NJ+(-17)*Ms+14*x8+90*x9+(-51)*Nk+14*LH+161*Ri+10*O9)
 (qJ:Exo x8 Mq Nk Ri MJ)
 (Zt:(0<=MJ+(-1)*Ri\/0<=4*MJ+(-1)*x8+(-1)*Mq+2*Nk))
 (lG:0<=-1+(-1)*NJ+Ms+(-2)*x9+Nk+(-2)*LH+(-2)*Ri+(-1)*O9+(-1)*MU)
 (r77:vL x0)
 (wB:Ar2 Kp Ku)
 (r79:Ar2 LU KV)
 (lF:oW KV)
 (r81:vL MI)
 (zO:Fya MJ Ri La)
 (r83:oW La)
 (r84:(0<=-1+(-1)*MJ+Ri+4*La\/0<=MJ+(-1)*Ri+(-4)*La))
 (r85:oW LH)
 (r86:oW LS)
 (r87:vL KL)
 (r88:Ar2 KN KL)
 (r89:BA7 Ku)
 (r90:oW KN)
 (r91:BiC KV)
 (r92:oW KL)
 (r93:CSw Ku)
 (r94:BiC KN)
 (r95:DHQ KV)
 (r96:Fyb MJ Ri La)
 (r97:CSw KN)
 (r98:(0<=-1+(-1)*x2+(-1)*x7+(-1)*x8+LS+KN+(-1)*KV+(-1)*MI+MJ+Nk+Ri\/0<=x2+x7+x8+(-1)*LS+(-1)*KN+KV+MI+(-1)*MJ+(-1)*Nk+(-1)*Ri))
 (r99:AOl LS)
 (AEd:AOl KL)
 (AUs:vL La)
 (Adu:BAI KV)
 (AeV:Aag LS)
 (AZq:Aag KL)
 (Af7:AOl La)
 (Ajv:BNr Lr KW)
 (AcF:oW Ku)
 (AmX:CNs KW)
 (Ak5:CNs LU)
 (AcP:Bvq KN)
 (Am3:Fy2 x5)
 (AeJ:(0<=-41+(-1)*x3\/0<=40+x3))
 (AlZ:(0<=61+(-1)*Ms\/0<=-62+Ms))
 (Ar8:HpU NJ)
 (Ar9:Bvq MU)
 (Agm:CSu KW)
 (AuN:CSu x1)
 (Atd:Bkc MJ)
 (AuO:CSp LU)
 (ArY:FPV Lr)
 (A4U:Ckb MD)
 (A7h:CD8 KV)
 (BDD:D5z OV)
 (BDE:(0<=56+(-1)*x5\/0<=-57+x5))
 (BDF:(0<=-29+(-1)*NP\/0<=28+NP))
 (BFQ:GlB x2)
 (BFR:BQ5 KW PK)
 (BFS:HpW NJ)
 (BHe:CH7 KW)
 (BKV:Azm KL)
 (BKW:(0<=4+2*LH+(-1)*LS+(-1)*Kp+KN+NJ+(-1)*Ms+O9+2*Ri\/0<=-5+(-2)*LH+LS+Kp+(-1)*KN+(-1)*NJ+Ms+(-1)*O9+(-2)*Ri))
 (BKX:(0<=(-1)*MJ+Ri+4*La\/0<=-1+MJ+(-1)*Ri+(-4)*La))
 (BHf:Aag La)
 (BHg:(0<=-1+(-1)*x2+(-1)*x6+(-1)*x8+(-1)*x9+Kp+2*La+(-1)*KL+MJ+(-1)*NJ+Ms+Nk+(-1)*OV+(-1)*O9+(-1)*Ri\/0<=x2+x6+x8+x9+(-1)*Kp+(-2)*La+KL+(-1)*MJ+NJ+(-1)*Ms+(-1)*Nk+OV+O9+Ri))
 (BKY:Ar2 LS La)
 (BMv:CAH LU)
 (BMw:Azm LS)
 (BMx:BAI KL)
 (BPq:A3c LS)
 (BPr:(0<=-1+2*x2+x8+2*LH+LS+KN+Ku+(-1)*KL+(-1)*MJ+NJ+(-1)*OV+O9+2*Ri\/0<=(-2)*x2+(-1)*x8+(-2)*LH+(-1)*LS+(-1)*KN+(-1)*Ku+KL+MJ+(-1)*NJ+OV+(-1)*O9+(-2)*Ri))
 :False:=by
 exact Gap74.uci (jYh x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU)
  (PjQ (l (q (a CT9 ALP))) (l (q (a jVm ANQ))) (l (q H2r)) (l (q (a (a jVz jV3) jVm))) (l (o (q H7P) (q (a (a jVu jV5) jVX)))) Bij (l (q (a (a (a jVd jV5) YL) (v 8)))) (l (o Bs2 (q (a (a (a jVw jV3) ZA) WI)))) (l (q (a DTo Aid))) (l JYa) Dsu CtO (l (q (a (a jVO ASO) API))) Gyg Gzb H72 (l (q (a (a E0N AO1) BRI))) (l (q (a vW AY7))) (l (q H8w)) (l (q (a jVL Aah))) (l (q (a BzX Ae8))) (l (q Gzc)) GzZ Asy BGX (l (q (a (a (a (v 8) jVf) BKP) ARI))) (l (q (a (a (a WI jVp) A4T) AL2))) (l (q (a (a jV3 jVy) Agh))) (l (q (a (a jV5 jVa) Asx))) BSm (l (q (a jVm BwG))) H05 GyH CZe H7J H7K (l (q (a DI8 Af6))) (l (q (a C1x Am0))) (l (o (q (a (a jV3 jVm) ZA)) (q (a (a (a jV3 jVm) WI) jV8)))) (l (q (a (a jVz (v 8)) jV7))) (l (q (a (a (a (a (a jVy jVb) (v 8)) (v 2)) jVS) (v 1)))) BMn Bbo (l (q (a (v 3) jVv))) (l (o BqC CZh)) (l (q (a (a (a Aie jV9) AMU) Ak4))) (l (q (a (a (a AdO jVv) AOQ) A5t))) (l (q (a (a (a (a (a Adp jVy) Agh) jVV) AMU) Ak4))) (l (q (a (a (a (a (a Adr jVa) Asx) jVs) AOQ) A5t))) (l (q (a (a (a (a (a (v 4) jVy) Agh) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVa) Asx) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) jVy) jVb) ASO) (v 8)) (v 2)))) (l (q (a (a (a (a (a kH jVa) jVO) AO1) WI) sC))) BzY BgR (l (q (a jVO jVR))) (l (q (a jVb jVU))) (l (q (a AL2 jVj))) (l (q (a ARI (v 0)))) (l (q (a (a jVs BPl) jVy))) (l (q (a AO1 ASD))) (l (q (a ASO AOm))) (l (q (a (a (a (a (a (m 15 jVv) (m (-20) jVt)) AMU) B25) A4T) ANR))) (l (q (a (a jVb AO1) AOn))) H73 H75 H76 (l (q (a Bd5 jV0))) (l (q (a (a vW AY7) jVW))) (l (o (q (a (a Aah jVW) vW)) (q (a (a Ab6 jVW) vW)))) (l (q (a (a (a (a (a (a (a (a (m 10 jVv) (m (-7) jVV)) jV1) AMU) E1g) (m (-7) jVa)) Bsy) (m 10 AO1)) (m 5 jV0)))) (l (q (a (a (a (a (a (a (a E08 jVs) GzM) WI) jV6) Ctl) (m 6 AO1)) E04))) (l (q (a (a (a (a (a (a (a (a (a (m 9 jVv) FU4) BXu) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jVa)) Bsy) (m 27 AO1)) E04) CmZ))) (l (q (a (a (a (a (a (a (a (m 23 jVv) (m (-17) jVV)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) jVa)) FVX) (m 161 AO1)) (m 10 jV0)))) (l (o (q (a (a (a WI jVp) A4T) (m 4 AO1))) (q (a jVb AO1)))) (l (o (q (a jVO ASO)) (q (a (a (a CO2 WI) jVp) A4T)))) (l (q (a (a (a (a (a (a (a DAC jVV) AM2) jVa) AL3) CO3) jV4) jVx))) CT5 (l (o (q (a jVq AeG)) (q (a C97 AY7)))) (l (o (q (a jVk Ae8)) (q (a CT6 Aah)))) DTk DtK (l (o (q (a (a DTe AO1) BRI)) (q (a (a D74 ASO) Bd5)))) Cfd (l (o (q (a (a B29 AO1) BRI)) (q (a (a jVO ASO) Bd5)))) BXr BqF Dfo (l (o (q (a jVo Ab8)) (q (a Dfq Ab6)))) (l H6S) CJV (l (o (q Gxi) (q H7e))) Dfn (l (o (q (a Am1 jVg)) (q (a (k 3) jVT)))) (l JZj) (l Mdh) (l (o (q (a (a E0Z AO1) BRI)) (q (a (a ENm ASO) Bd5)))) (l Mf4) (l (o (q (a (a (a (a (a (a (a (a (a CZd kH) WI) tG) jVM) jVn) jVl) jVO) jVa) AO1)) (q (a (a (a (a (a (a (a (a (a (v 2) (v 7)) (v 8)) jVN) jVo) jVZ) jVS) jVb) jVy) ASO)))) Dfp (l F7M) CA4 (l (o (q (a (k 4) jVn)) (q (a AwY jVZ)))) ENw (l Gv3) DTc (l (o (q (a CtY ANQ)) (q (a jVX ALP)))) DTu (l (o (q (a CA1 ZA)) (q (a CZc YL)))) (l MhV) JZw (l (o (q (a (k 40) Zx)) (q (a FUR (v 5))))) (l (o (q (a FUR jVP)) (q (a (k 40) (v 3))))) (l MlO) (l (o (q (a (k 42) jV9)) (q (a FUS jVv)))) (l (o (q (a (k 9) jVx)) (q (a BqD jVW)))) (l (o (q (a CJS ZA)) (q (a CfV YL)))) (l (o (q (a CJS jVe)) (q (a CfV (v 1))))) JXE Je5 (l (o (q (a (k 49) jVm)) (q (a E0M jVX)))) (l Men) (l Meo) (l (o (q (a (k 41) jV1)) (q (a DtC jVt)))) (l (o (q (a (k 56) Zx)) (q (a (k (-57)) (v 5))))) (l (o (q (a Eet jVz)) (q (a (k 28) jVu)))) (l Mfs) (l (o (q (a ZA jV3)) (q (a Bs0 jV5)))) (l (o (q (a (k 36) jV9)) (q (a (k (-37)) jVv)))) (l (o (q (a (k 17) ZA)) (q (a CtT YL)))) (l H6O) (l (o (q (a (a (a (a (a (a (a (a (k 4) ANR) jVN) jVq) jVM) jVv) jVs) jV0) Bzf)) (q (a (a (a (a (a (a (a (a AwY AL3) tG) vW) jVo) jV9) jVV) jV4) CO3)))) (l (o (q (a (a jVb AO1) BRI)) (q (a (a C1z ASO) Bd5)))) DtB (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a CZd jVQ) WI) Yc) vW) AW4) jVi) jVO) jV9) jVV) jVa) jV1) jV4) ASO)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (v 2) (v 6)) (v 8)) (v 9)) jVq) AYs) jVh) jVb) jVv) jVs) jVy) jVt) jV0) AO1)))) (l (o (q (a jVN AW4)) (q (a CA0 AYs)))) JXk (l H2k) (l Mew) (l Gus) (l (o (q (a (a (a (a (a (a (a (a (a (a (a Eed (v 8)) ANR) tG) jVM) jVT) jVi) jVb) jVv) jV1) jV0) Bzf)) (q (a (a (a (a (a (a (a (a (a (a (a jV8 WI) AL3) jVN) jVo) jVg) jVh) jVO) jV9) jVt) jV4) CO3)))))
  (d 69 (d 44 (d 75 (NT 0xd8a051038d53ca84a9fbe993e38be99ae6b317c32809c6953d309d82168ae23a70a58a03250b1908933992cf65307cabad890920453c2b6251112e821d89e2a794cfea187e7a373c40a273cdb841ea1c2388e82650cf4390ef0e6fcf97274dc91de2008e0aa1549a5358e659e7025a21690800cc868b07e0c1c912f12ca5925398ae594b2286fdc8b9521bb5af851cd0b89e0382a6a663ca2b5917ec1416aa704783c2503551611522a2268ad152292321f8d49ada7970801a98128070493094980a1080450063941054051288a723512890e81401120ceb0d03f6b6fba4394011010a86430a4e25eb6d20fa3bd226b6f4d6deb5b64d6d25caddbd224d7faaec15761b5b799389c24b5f0f69a15198074d0394d175c8509724f4101808f6624ea774b9c8e145a81f2177ecbbaac5e12624261e80e0a70d4a215408186c842d2624300602827468482444220205a7c1406ea6f3eb99986de639a1207d137be6a6d3cd974d49a388d3f3e66678700e03a4c15137af36898ef0b4121614807053ca080264ce4d0242f510aa4530801549e4a308181383c9d068425011198303a493093497222086a43f46f3261e94a5e1983ea74b5119201d0a9c18ca73232229da15025a78d22901cde8e6329a11bc1ec1e82e9bb03919a04cf39c26e7b327dcd94ccb994646071d95648c0301926e5672ecd055e2181e8a2b429a086857c78ee88f2eab2584196322df912f9f1dc82be0e534281d00e33) (NT 0x2a9406c35279c99f9ea4179e2a419b4f08ba470cd479099838dca7bee3cbc934edc3731d4cde57f36b99dd070952662f1b862015e91722945e441f99a35e618faf11c5d3396127252a2400f7f50e64a91c0b22e289748cd96cc9ec1ad12f0e1397e2c8dcd39a0a232674f910ccd448f91ca3f4748c73ef81ba8488fd40785d9d96127252a2300e0839971cd8f066528f26a4804784f98009c593166d3c9010b4b77b2c668e0a3c392a1c713d43c544d4f481088af51038d8e3fcc5f8f3173650187f45ee7978f0b1867652fa5f45e85c45bc7b242c79e0795b26d52f92f79de43c973c22b94e5cd5a18f1e4dd80309e1dcd3a5b1f249d4991308ef1fca8a02a5e46494f1ee69d4a81551422513e2a98d9b21ac2cf17278f4e8908a1e1b50ea290364c2c4b9241457f219995726ae4d2e4a2e41143e8e6649e6643d487dc9940d9961ec252e3480f309b235db59c210a786e87264b939d901235ae490e68ac3baa55c92eb912e4138ce3d529f5483523cb93bd907dc9761cb242e3280e6c12bfa4afdd84084267300028d8434ae204489a8b66295e52bc92b912b05ebcc6866cc4f6cc02e8e578d84195e870d59a97188075620521106460144bab85f9ace30bcf5094c918c1105c9d104a21949115cc82382171e5320d1194ef0ec5115c170451124585023d608acaf1797c5f397099ed174bc5cf87aa8bc87c349be4d042ae0a7aec341dd68c431efe709cff3c7c63859b4c0306394c13e98edf1f4a7177b4cfef1fd4300c064bd06d5314c67771386f356c5e17b5f3cb826d89745d177079522e91c325ba20414b814faee1990eb8405889501c7f5d5e5f3d7abe72e133da2e978b9f0f551790f86937c9a0855c14f5d86a3baf18863dce139ffe78f8c70b3698060c729827d31dbe3e94e2ef699fde3fa860180c97a0daa6298ceee270de6af978bdf5f397099ec978bc5cf87aa8bc87c349be4d042ae0a7aec3319d808b08bc170bd3eb38d35094c918c1105c9d104a21949115cc82382171e5320d11953b1449704511245820c68785501d899813c53005e03984660370c3800c06608f01984cc31489e88cc2cc3199f1841cc7a93d018a4cdc270be69239)) (NT 0x14caa36280d49a4a02048dfd80473e2664e0bf9821f97939a3c74d37171414527c5b9d01c8065c3b01d522302c9239028df6f37f5dc5cb0704aa6417e4308011dc584531688b22d2f28791ca3d99970801a9510807443f1a198600c4ac0fb8f01c650050942144141648e71c23955b14b0dcd735059039c98680564d1035119101c03736413208c84320430a65c6ee3711b9b205a2c84b120cf4a6cc7cd4d120c4b8c04554e04eaa240ee793f224cb9c749af86043a9b2edaabe4429371812da4e8da374f46a610e69fb4f60c79bac3f5d87063932621160a00485e13)) (d 85 JC (d 54 (d 92 (uDQ 0x5ffd7a6e57cbd75e49f5697ca5ccdf95e2d481052c5810befdbb) (d 53 (d 83 (uWU 0x2ced9659edc6d3ac02237326e62b19667259290b138521b9b58cb18da199764a37b) (jU 15047191 0x158fe3ff6675fe3a1ec77809f12b1e49d7c0324b8c4f09158f158ceb185632562358cfcf09376532826513eb192ae5f)) (d 81 (d 4 (uGy 0x2fd75f17c715f3e4706c2d554c5420547090c803134fb4828184) (d 44 (uDF 0xca4464216931218030141363424122351110183e) (d 38 (uXx 0x282f8afec8e8a0b4151818a82cc74fedc68f02828242470ebfe45a24702158b1811d0a68b1029894cfe3a25059e42b4b11) (d 83 (uAz 0x93108b050) (d 74 (d 98 (d 87 (uXe 0x17ead8e40e8d55d46d4061be54de8f91793a99ccaa68469efa2fa0b8f5f8f329f321381b017fd2f97a692fa2f8f2f97) (d 99 (uBz 0xbdf5ee8598912e96e144f10081c6f2c54f40011e77) (d 100 (jU 6427290 0x2b95e3f89a357ca51c9cdc1b5008a7883f5973563e66c599e7e0ab9d38b98) (d 101 (uAR 0x8055220c8c) (d 102 (uLv 0x19f967fee166ce867e7a000460c4cfe33a628e0967833a1991984bdc7c13193331c102605a2cf5cf4332336) (d 82 (NT 0x13d0e4d18a8c01c7f86360db0fb9c6875929d3a275acc8d37877123c58070e64e1c36e328c7713f706c4cf1fd83b892f3a3703dff4ed3a46e3f1001620581be11b893ee30b246cc8c384fbac2cd6128ffe8d22b8d25f1061806178fc9f786991a6a34806a8d8d0d803b39a0d26a369b8de85421acf486166183626aefb9c6875929d3a275acd9e1dc48f1601c3993870db8ca31dc4fdc1b133c7f60ee12636302700e9fdf258f3b506394e09b562194e499a651fa49063f24430900e09c7f399e09926c213be47eb8c4dbc966c4e64a8a66423e80f3789172109398fdad9994cc7d2825e1e3af088510fc0cfa78519638d78f8da8f8be0791df2fc8f1bc1f2406f4649f23c0036c4f0745f1f9e4f8ea5ab0a2e78df6e6f7cd8e9508d27a33e1000660d1be5cef59823b858e3c293fd74d9d0b464fa569327d27c9c3c55d9f54ea749a2424e8fd27f43049f3f3a18bc24c4a584a01c6f06ebcdf3f4a84693d19f080033068df2e77acc11dc2c71df0f5f3a18989a7a9b2ca7a308e6e26253c9a47924679c7cd4cc49e2280813cfcc1cdc456fe00425cc3de9e7234f51e594f4626522713b535349441ce8f64fb070909e7e6761f36f02831faedbd89f3973d2e9135c9ae32bcd01ccc0795861c7d77a288d868d79bd6ad998e2264fa45c724fcb5b0f591f511c58195a187c9e3e24c2247d36643e8624f9f59d896d3c1178aaf93650b922989727d1c2c2814271d90424707e870113e9c544843859d9fe3cff3d8b8f671367eb17000a0967ee784de3c31721d539e33d26f99c3fe48f674ce7549f545a99be7f3cec5967dacd86d371bce05e138f63a7520de78d908f8c8fc8f787e24d78a19196db8316f8c4cec7c7ee4f341099771391cce8753b1dcf0793d1ecf87d0be2e878f0153ec9abf1d9147e2d07b20724869e50158d1c63793098472011fa23a434f0a092a3bf0401ac8e492100c63dfcedd3f1e32a7d9357e3b228fc5a0f640e490d3ca074732793698472011fa23a434fca086c38bc3f3febc32a70c8154f9d49914f904276187525da9cae25c2b7193d4d93647511413f1ae9769eca0a2bfff17f9397d5c0bf2e249971b82dbe6bf0b0d8acce1716fb2f80897f0442649060b92fe2c0be470a09ebb8f0f37df12a7f2727271a47170313671f0f23272107f24dce4e45c08001d17af27ca088b78dc326e8e2f3a4e2bd5b58b0b85818d919d768cb0232ccc4c0c2bc7f63b8310d8c88403ec1bd7e3ebf64d5f8ec8a3f1683d90392434f280b468e35bca648239008fd11d218d91dae092a3f0f2bdf12a7f27571a47170313672f23272107f24dce4e45c08001d17af27ca07e93b6058d0fc85a42394b00a6f84510f11e750ef7028518985a03be0d8687a385c9b4c7936a385832644f3b467011cd8b061e1fb1bf006eb3a8173f3e131ca1724532fd1c2c1a938ec8212387e870108bc993d206caf9c173688627cf44be91c6d1678e09e907d63da6593b0cbe7f9d866ab902af898eadc2c3547e8429051c008c7ac9f204aa7ae08f27c354fb26afc76451f8b41ec81c9b45e08e8c5471a79369b472011fa27a474f6a08ea3bc0fe9c354f64aa5f2435a25f2a3f14921a19973c27089cd321bd3d12191182fc317019a7ea0969f8df3733abb68d1d89a7d53ca94fa685f9b80b65de6297f304d3c31fdaecb64ed8dca7c9a6b10d9b841894e8ac038be17c4780a9f64d5f8ec8a3f1683c6e881c921a79409614702793c98472011fa23a434f0a0949b9a13f11037e7f7375271a48319c5b04d851507b0ec93274d6edd0885d150db388540506744faec9f120a497b300a28629180512e6f1be3cc843d1396e94539105fa074a497a43e744b4c4d474346f9fc8b74e4ea202124e638f0707fee668f0fcd9489f913637c2631e3c0518446eda3a47269e60e8e9e06de21a3e57) (NT 0x359a0d27f3b148b42a31ecf27df9eb98858e5966a20b39a5a24745309ea450a8163ff5a0ef99e7a7a287428fa49b3c3b962499307cba196e1f863b8162a7929622a90e43a86010636342700e82ce8419180512f70bf1f42cc48974b70a2788040e3796289e80008f0ee0a2362c1980e3419eb685cb4b925d86e3a807403e323c4f8420f1f8760a2262a1a00f10ddcc39dfe79b0ff627fcd3494ff2343f1b704d97bc829fa40469b8c7fb5ec9b27361b9fe260c7d3041b37155f78923f2c106460144b9783aeb7d0b31225d2dc289e201038de58a27a00023c3b8288d8b06a03b47cb45cb4b925d8dc7500e80f8d1e4f8420f3f1d852f7b215))))))) (uMp 0x3f2f79b3cbe5ce9a7d44cb94fa38ed3e3e32e9679390c7a6473cf3f3599753ba26030dd3e4e707b7)) (uQh 0x3df3c6fced26cd9918345ecdcff06de3c00471fdbd83c76cf17b7f8a6cf4)))))) (NT 0x716010941d9f5f9dba1d993b300a2de2766534fe9ccb7c7601a22d9cd9bb705b1b7475b47764d1ec5b70b725b25b11562f1d32f4a6725f5b767d583368cf8f989fed8af082817fed730685090da274a67b09110b498a1180a099211a1210a941c910884d0f8efe5c934c4ba6d4795022c89c784fa83e041873fa9e48085e43dffae4573ca62f05041cd9d1cca40a51cb615084d0b8a0b)))) (NT 0x5c359fce821440e5309becd61f257fe1ddf402c09d993ff0561df93b0532657fd15ff55fd1ebfa29913a80afd2370c6e527ff932157f0afe55fcabf8872cd0c8dc038fd269d2655568b1d74cbd24224a487a2689d3cfd1524885c3b8aa056299349c62350b0949e3de61d044b641c0a7e0d30c4193bdc0230a9912c9a850f3140519a1a0e80722302c9239028dfa5a2c12b304b0b28370b50210b13c328112a331116522a2a503e140da7f12e9f23fb99c8679e6e8a3673318398592cce11333a27ac889b2911201896361b22c0c70a261d9413e77137e747e633a5739620049608c23736629a490ba69ea1486d66cda45988af09b39b04514536f19629b29b29b39b09b29b10a41a1f1a40743edac3ed7f44ffd3bbf00b04ec793ff0ac3be4ec559457fc2bff15ffabf9fafe15f9afeaac93a815f8f57e3971e5ccff21b57e95f90e5921b1c8074ccc6f53f0e2b0a0b49951199371281a9a2e9175151e29e914dca20446d45aab2bbe292210939a181400740a4220c8c0289721ce846122211a1a84f8368dacb4118e0878a22211a0a354894899121061819c100077efdecb8916cb79647acb288bd8e1846a9e1725ad5d14110be6f5331bf35e22b8c40db81f9008890080d509508aa0a90804388548b84b95b85f8df81418a885444899d5c72fbee5f26a7349fc617627326b8293be5806ca7e2c32db884cdb68fc1361930c9c07e72f44d75cb37ab7049c0218934323100ea04d46257c1e2e4fc5c4dfe747f7721df327927c4d1e25652b00b9a55a562389cb82849f8e024a8a5553edbf6e0938043126c646001d510c2ea37eb8df5e639f7f37ede4f047c17e8e332bd12e88f471ae0c6e5a2d8ed4cf4b2581d786b5a113a5f2c2a8fe8c0971efd6c08f639ce17b8e8f8866799bf2146d10723d4e519cad09202126032e2280e5e213b3e186191c8813b202c48708b24d2134846934ec26918b249bd0d246f49bdb223233c6910d2228caf2979ffbeb8763d5b653c31f965b63fea0012561c61d35c9d2e4eae4a3dc93ffeab90b0e8e1d5cb6f7dc925c821ab342c3000e5e74f9ef3d3f3cf00a2fc34ef4bd23cf78f7bd4f294fd2a8342a4d23cf74bf6cc39e822349e2fb764cd5a312ead5a52ee2ca8f752890912f66d7aa2216c8ebddf3f5c9b2bcc5f8a7a6ba267cf0aa0004a2821c3d7961747f7bfd42546aae00b2a4ba4ac2ab15c7562c57752e1446e33))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨NG,NZ⟩⟩,⟨⟨OI,OZ⟩,⟨Pc,⟨Nu,Qg⟩⟩⟩⟩⟩,⟨⟨⟨⟨OP,LQ⟩,⟨Oc,Ot⟩⟩,⟨⟨O6,PM⟩,⟨Oo,⟨Pr,PN⟩⟩⟩⟩,⟨⟨⟨VR,UW⟩,⟨Qo,PT⟩⟩,⟨⟨My,TS⟩,⟨NA,⟨Vo,Vg⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨WK,yk⟩,⟨VH,Sj⟩⟩,⟨⟨XZ,Tw⟩,⟨Rk,RC⟩⟩⟩,⟨⟨⟨Sl,PZ⟩,⟨Oe,Rb⟩⟩,⟨⟨TM,St⟩,⟨Sx,⟨r50,r51⟩⟩⟩⟩⟩,⟨⟨⟨⟨ZM,r53⟩,⟨Yh,Vh⟩⟩,⟨⟨Ux,r57⟩,⟨Zy,⟨ZF,Wi⟩⟩⟩⟩,⟨⟨⟨r61,lS⟩,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨yU,⟨iW,kQ⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨oL,r71⟩,⟨r72,r73⟩⟩,⟨⟨qJ,Zt⟩,⟨lG,r77⟩⟩⟩,⟨⟨⟨wB,r79⟩,⟨lF,r81⟩⟩,⟨⟨zO,r83⟩,⟨r84,⟨r85,r86⟩⟩⟩⟩⟩,⟨⟨⟨⟨r87,r88⟩,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,⟨r94,r95⟩⟩⟩⟩,⟨⟨⟨r96,r97⟩,⟨r98,r99⟩⟩,⟨⟨AEd,AUs⟩,⟨Adu,⟨AeV,AZq⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Af7,Ajv⟩,⟨AcF,AmX⟩⟩,⟨⟨Ak5,AcP⟩,⟨Am3,⟨AeJ,AlZ⟩⟩⟩⟩,⟨⟨⟨Ar8,Ar9⟩,⟨Agm,AuN⟩⟩,⟨⟨Atd,AuO⟩,⟨ArY,⟨A4U,A7h⟩⟩⟩⟩⟩,⟨⟨⟨⟨BDD,BDE⟩,⟨BDF,BFQ⟩⟩,⟨⟨BFR,BFS⟩,⟨BHe,⟨BKV,BKW⟩⟩⟩⟩,⟨⟨⟨BKX,BHf⟩,⟨BHg,BKY⟩⟩,⟨⟨BMv,BMw⟩,⟨BMx,⟨BPq,BPr⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def iU:=XO d (fun i=>[JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,Ja,Jb,Jc,JZ].getD i JJ) (fun i=>[(uBa),(uL),(uI),((fun t=>jU (t%268435456) (t>>>28))),(uaH),(uFc),(uM4),(uEK),(uGw),(uEO),(uZm),(uIk),(uM5),(uEx),(uSY),(uEi),(uVG),(uGx),(uDq),(uAz),(uMi),(uYa),(s 4 7 21),(uIf),(uSP),(s 3 8 24),(uER),(uRG),(uK0),(ubA),(uCP),(uDe),(uRW),(uPK),(uFG),(uGc),(uEt),(uP8),(uC6),(uX8),(uFE),(uAR),(uIS),(uEe),(uBR),(uVv),(uAO),(uE),(uBB),(uGo),(uB2),(uII),(s 6 8 14),(uGz),(uSe),(uVq),(uCK),(uGs),(uKV),(s 6 9 16),(uB1),(uYR),(uBn),(uHz),(uVb),(uB),(uY7),(uSp),(uL0),(uMP),(uRu),(uCE),(uVN),(uSf),(uQD),(uVc),(uBl),(uFL),(s 8 10 5),(uA1),(uFO),(uUD),(uAB),(uEy),(uUQ),(uC7),(uMy),(uFT),(uFD)].getD i (uBa)) (uBa) 8 5 7
theorem SdX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE:ℤ}
 (r0:AC6 NP KW)
 (r1:sX NP KW)
 (r2:0<=Nb)
 (r3:Avo Nb NP RG)
 (r4:Af3 Nb NP RG)
 (r5:0<=Nk)
 (r6:AWr Nk RG KW x8)
 (r7:bZx Nk RG KW x8)
 (r8:AC6 Nk MU)
 (r9:AxD MD OV)
 (NG:AyO MD OV)
 (NZ:AGY x8 LH)
 (OI:ABR x8 LH)
 (OZ:AFD MD TG LS)
 (Pc:AGY x5 LU)
 (Nu:AGY x4 Kp)
 (Qg:AGY x7 KN)
 (OP:BC2 x2 x3 La)
 (LQ:Cz7 MD TG Ku)
 (Oc:ABR Kp KV)
 (Ot:AGY LU KL)
 (O6:ABR LU KL)
 (PM:AGY KN MI)
 (Oo:ABR KN MI)
 (Pr:0<=x8)
 (PN:0<=NJ)
 (VR:AUk x8 NJ PK TU)
 (UW:AFD RG PK MD)
 (Qo:ABe RG PK MD)
 (PT:0<=NP)
 (My:sX NP RG)
 (TS:AN7 KW Ms)
 (NA:WB Lr Nb)
 (Vo:APf TU)
 (Vg:0<=VE)
 (WK:ARH PK x9 x0)
 (yk:AXK PK x9 x0)
 (VH:AFD x1 x9 Mq)
 (Sj:ABe x1 x9 Mq)
 (XZ:BD7 RG NP KW x8 x2)
 (Tw:ASh PK MD x8 x2 MU x1)
 (Rk:0<=MD)
 (RC:iX TU OV)
 (Sl:WB TU OV)
 (PZ:0<=O9)
 (Oe:0<=x3+Ms)
 (Rb:ATp MD TG)
 (TM:Ap2 x5 Ms x8 x2)
 (St:AyP x5 Ms x8 x2)
 (Sx:Ahc x6 PK MD Lr x8 x2)
 (r50:AmT x6 PK MD Lr x8 x2)
 (r51:Acp x4 PK MD x3 x8 x2)
 (ZM:Af4 x4 PK MD x3 x8 x2)
 (r53:Abo x7 PK MD TG x8 x2)
 (Yh:BLT x7 PK MD TG x8 x2)
 (Vh:Aa4 x6 x5)
 (Ux:ATp x5 x6)
 (r57:ALU x6 x4 x7)
 (Zy:iX MD Mq)
 (ZF:WB MD Mq)
 (Wi:iX TU x0)
 (r61:WB TU x0)
 (lS:Bbf Lr O9 PK)
 (r63:CYJ O9 Lr PK)
 (r64:iX TG VE)
 (r65:WB TG VE)
 (r66:ABe MD TG LS)
 (yU:sX x5 LU)
 (iW:sX x4 Kp)
 (kQ:sX x7 KN)
 (oL:BT9 x2 x3 La)
 (r71:B6D Ku Ri)
 (r72:Avo Kp KV MJ)
 (r73:Fy7 KL MJ Kp MI)
 (qJ:0<=3*Ms+(-1)*Lr+(-3)*O9+(-1)*x8+2*x9+6*LH+6*TG+3*Ri)
 (Zt:0<=9*Ms+(-6)*Lr+(-2)*O9+5*x8+25*x9+(-14)*PK+4*LH+27*TG+3*Ri+4*MJ)
 (lG:0<=23*Ms+(-17)*Lr+14*x8+90*x9+(-51)*PK+14*LH+161*TG+10*Ri)
 (r77:0<=-1+(-1)*Ms+Lr+(-2)*x9+PK+(-2)*LH+(-2)*TG+(-1)*Ri+(-1)*MJ)
 (wB:vL LS)
 (r79:Ar2 LU KL)
 (lF:oW KL)
 (r81:oW KV)
 (zO:oW Ku)
 (r83:oW LH)
 (r84:oW LS)
 (r85:vL KN)
 (r86:vL La)
 (r87:BiC KV)
 (r88:BA7 Ku)
 (r89:oW MI)
 (r90:BA7 KN)
 (r91:CSw KL)
 (r92:AOl La)
 (r93:DHQ KV)
 (r94:BA7 MI)
 (r95:Ar2 KN MI)
 (r96:Dq6 KL)
 (r97:(0<=(-2)*x2+(-1)*x5+(-1)*x8+2*La+KL\/0<=-1+2*x2+x5+x8+(-2)*La+(-1)*KL))
 (r98:BNr Kp KV)
 (r99:Aag KW)
 (AEd:BA7 MU)
 (AUs:Azm x1)
 (Adu:BNr NP KW)
 (AeV:vL MI)
 (AZq:Ar2 x8 LH)
 (Af7:AOl LS)
 (Ajv:vL Ku)
 (AcF:Fya MD TG Ku)
 (AmX:A3c KN)
 (Ak5:BAI La)
 (AcP:Byz KL)
 (Am3:CD8 KW)
 (AeJ:(0<=-6+(-1)*Kp+2*KV\/0<=5+Kp+(-2)*KV))
 (AlZ:oW PK)
 (Ar8:oW x9)
 (Ar9:vL MU)
 (Agm:vL LH)
 (AuN:CAH LU)
 (Atd:Azm KV)
 (AuO:CAH x1)
 (ArY:AOl LH)
 (A4U:BAI Ri)
 (A7h:Ecv x2)
 (BDD:Azm MI)
 (BDE:BAI LS)
 (BDF:BXh La)
 (BFQ:FPR NP)
 (BFR:CSo x7)
 (BFS:Bkc KL)
 (BHe:(0<=-48+(-1)*x3\/0<=47+x3))
 (BKV:CSp RG)
 (BKW:CSp LU)
 (BKX:Bkc MJ)
 (BHf:Aag Ku)
 (BHg:Fyb MD TG Ku)
 (BKY:ELp LU)
 (BMv:FzI Lr)
 (BMw:FzL x5)
 (BMx:CAH MD)
 (BPq:(0<=-8+(-1)*LS+MD\/0<=7+LS+(-1)*MD))
 (BPr:(0<=-5+(-1)*LS+(-1)*Ku+MD\/0<=4+LS+Ku+(-1)*MD))
 (BSw:BgE MI)
 (BV4:HpF LU)
 (BZs:(0<=116+(-1)*Nb\/0<=-117+Nb))
 (BeH:Dq2 Mq)
 (Biu:(0<=-16+(-1)*Ku+MD\/0<=15+Ku+(-1)*MD))
 (Bnq:HpG Ms)
 (Bnr:GlL O9)
 (Bns:HpU LU)
 (BtI:FPR KW)
 (BtJ:CSo KN)
 (BtK:(0<=-11+MI\/0<=10+(-1)*MI))
 (B7C:Bkc LS)
 (B7D:vL NJ)
 (CE9:(0<=-7+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=6+LS+Ku+(-1)*MD+TG))
 (CFA:Ckb MI)
 (CFB:CD8 LS)
 (CFD:(0<=-8+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=7+LS+Ku+(-1)*MD+TG))
 (CPA:CAH MI)
 (CFE:(0<=2+(-2)*Ku+(-1)*KV+MI+MD+(-1)*NP+O9+(-1)*TG\/0<=-3+2*Ku+KV+(-1)*MI+(-1)*MD+NP+(-1)*O9+TG))
 (CPB:Ho2 LS Ku)
 (CFF:CSn LS)
 (CPC:Gk0 LU)
 (CPD:Gk0 x1)
 (CFG:Dq5 Ri)
 (CPE:CSp La)
 (CPF:(0<=-135+(-1)*x3\/0<=134+x3))
 (CFH:(0<=-35+(-1)*x2\/0<=34+x2))
 (CFI:Crr MI)
 (CPG:BgE Ku)
 (CPH:HpF KL)
 (CPI:(0<=77+(-1)*x7\/0<=-78+x7))
 (CPJ:Dq2 LS)
 (CPK:(0<=-11+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=10+LS+Ku+(-1)*MD+TG))
 (CZ1:C8m MI)
 (CZ2:CSo LS)
 (CZ3:(0<=-12+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=11+LS+Ku+(-1)*MD+TG))
 (CZ4:CSu MI)
 (CZ5:(0<=94+(-1)*LU\/0<=-95+LU))
 (CZ6:(0<=95+(-1)*RG\/0<=-96+RG))
 (CZ7:(0<=143+(-1)*O9\/0<=-144+O9))
 (CZ8:FPU MJ)
 (CZ9:(0<=-24+(-1)*MI+MJ\/0<=23+MI+(-1)*MJ))
 (CaA:CSp LS)
 (C2a:CSp MI)
 (C2b:DHM LS)
 (DJp:(0<=-14+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=13+LS+Ku+(-1)*MD+TG))
 (DJq:(0<=108+(-1)*LU\/0<=-109+LU))
 (DJr:(0<=326+(-1)*Lr\/0<=-327+Lr))
 (DJs:(0<=218+(-1)*x5\/0<=-219+x5))
 (DJt:(0<=54+(-1)*Mq\/0<=-55+Mq))
 (DJu:(0<=-28+(-1)*LS+MD\/0<=27+LS+(-1)*MD))
 (DJv:(0<=-15+(-1)*LS+(-1)*Ku+MD\/0<=14+LS+Ku+(-1)*MD))
 (DJw:ELp MI)
 (DJx:Dq3 LS)
 (DJy:(0<=-16+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=15+LS+Ku+(-1)*MD+TG))
 (DJz:Dq5 MI)
 (DJ0:Ecl LS)
 (DJ1:CSn Ku)
 (DJ2:(0<=132+(-1)*LU\/0<=-133+LU))
 (DJ3:(0<=398+(-1)*Nb\/0<=-399+Nb))
 (DJ4:(0<=66+(-1)*MD\/0<=-67+MD))
 (DgV:(0<=-34+(-1)*LS+MD\/0<=33+LS+(-1)*MD))
 (DgW:(0<=-18+(-1)*LS+(-1)*Ku+MD\/0<=17+LS+Ku+(-1)*MD))
 (DgX:ELq MI)
 (DgY:Eck LS)
 (DgZ:(0<=-19+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=18+LS+Ku+(-1)*MD+TG))
 (Dga:HpW MI)
 (Dgb:FPL LS)
 (Dgc:(0<=-20+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=19+LS+Ku+(-1)*MD+TG))
 (Dgd:HpF MI)
 (Dge:Fyz LS)
 (D8t:(0<=-21+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=20+LS+Ku+(-1)*MD+TG))
 (D8u:(0<=164+(-1)*LU\/0<=-165+LU))
 (D8v:(0<=165+(-1)*KW\/0<=-166+KW))
 (D8w:(0<=82+(-1)*KN\/0<=-83+KN))
 (CPL:D5z LS)
 (D8x:(0<=-22+(-1)*LS+(-1)*Ku+MD+(-1)*TG\/0<=21+LS+Ku+(-1)*MD+TG))
 (D8y:(0<=-1+x2+2*LH+(-1)*LS+(-1)*MI+Ms+(-1)*O9+Ri+2*TG\/0<=(-1)*x2+(-2)*LH+LS+MI+(-1)*Ms+O9+(-1)*Ri+(-2)*TG))
 :False:=by
 exact Gap74.uci (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE)
  (b 109 (b 54 (b 27 (b 13 (b 6 (b 3 Mdi (b 4 (l (q (a H8Y AL2))) (b 5 (l (o Bs2 (q (a H8Z ARI)))) Bkr))) (b 9 (b 7 (l (q (a (a (a jVa ARI) YL) (v 8)))) (b 8 (l (o CUC (q (a (a (a jVy AL2) ZA) WI)))) (l (q (a C1w Ahn))))) (b 11 (b 10 (l (o BZf (q D77))) (l (o ENp Bne))) (b 12 Dsu CtO)))) (b 20 (b 16 (b 14 (l (q (a (a jVU ARJ) API))) (b 15 Gyg Gzb)) (b 18 (b 17 H72 (l Je7)) (b 19 (l (q (a (a D8C ALV) Bbp))) (l Je8)))) (b 23 (b 21 H0V (b 22 GuY (l Je9))) (b 25 (b 24 (l JfA) Asy) (b 26 BAS (l (q (a (a H8d BwG) AOm)))))))) (b 40 (b 33 (b 30 (b 28 (l (q (a (a AL2 jV5) Af6))) (b 29 (l (q (a (a ARI jV3) Am0))) Bkt)) (b 31 (l (q (a jVz Bs4))) (b 32 (l JfB) H8i))) (b 36 (b 34 Gyb (b 35 C13 (l (q Jeg)))) (b 38 (b 37 (l McD) (l (q (a DI8 Aun)))) (b 39 E1i (l (o (q (a (a AL2 jVz) ZA)) (q (a (a (a AL2 jVz) WI) jV8)))))))) (b 47 (b 43 (b 41 (l (q (a (a (a (a (a jV5 jVR) (v 8)) (v 2)) jVW) (v 1)))) (b 42 BCG (l (q (a AOm jV1))))) (b 45 (b 44 (l (q (a ASD jVt))) BVt) (b 46 GzT (l (o BZf CfZ))))) (b 50 (b 48 FVv (b 49 FVw (l (q (a (a (a (a (a Adp jV5) Af6) jVX) AMU) Ak4))))) (b 52 (b 51 (l (q (a (a (a (a (a Adr jV3) Am0) jVm) AOQ) A5t))) (l (q (a (a (a (a (a (v 4) jV5) Af6) jVP) (v 8)) jV7)))) (b 53 (l (q (a (a (a (a (a jVY jV3) Am0) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) jV5) jVR) ARJ) (v 8)) (v 2)))))))))) (b 81 (b 67 (b 60 (b 57 (b 55 (l (q (a (a (a (a (a kH jV3) jVU) ALV) WI) sC))) (b 56 BqB BzY)) (b 58 BgR (b 59 Eev FUB))) (b 63 (b 61 (l (q (a AOm jVj))) (b 62 (l (q (a ASD (v 0)))) (l (q (a (a jVm Big) jV5))))) (b 65 (b 64 (l (o BwD (q (a (a jVX BqK) jV3)))) (l (q (a ALV AUz)))) (b 66 (l (q (a ARJ AOu))) (l (q (a (a jVR ALV) AOn))))))) (b 74 (b 70 (b 68 H73 (b 69 H75 H76)) (b 72 (b 71 (l JfC) (l (q (a BXq AO1)))) (b 73 (l JfD) (l JfE)))) (b 77 (b 75 (l (q (a (a (a (a (a (a (a EN9 jVm) FU9) WI) jV6) Ctl) (m 6 ALV)) Gwh))) (b 76 (l (q (a (a (a (a (a (a (a (a (a (m 9 jVV) (m (-6) jVX)) BqK) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV3)) Bsy) (m 27 ALV)) Gwh) CO2))) (l (q (a (a (a (a Mdj (m (-51) jV3)) FVX) (m 161 ALV)) (m 10 AO1)))))) (b 79 (b 78 (l (q (a (a (a (a (a (a H0L AM2) jV3) AL3) CZq) ASO) jVb))) BXt) (b 80 JXP Dfn))))) (b 95 (b 88 (b 84 (b 82 DTk (b 83 DTu BXr)) (b 86 (b 85 BqF COu) (b 87 CA4 (l (o (q Gxi) (q H7e)))))) (b 91 (b 89 (l H6S) (b 90 DTm (l JYB))) (b 93 (b 92 (l Mdk) DTc) (b 94 (l Mdh) (l Mdl))))) (b 102 (b 98 (b 96 JfF (b 97 (l (o (q (a A6s jVi)) (q (a (k 5) jVh)))) (l (o (q (a (a (a (a jV8 Zx) WI) AW4) jVh)) (q (a (a (a (a Eed (v 5)) (v 8)) AYs) jVi)))))) (b 100 (b 99 (l Mdm) E0r) (b 101 (l Mdn) (l H2g)))) (b 105 (b 103 JfG (b 104 DtK E0Y)) (b 107 (b 106 Dfp D73) (b 108 (l (o (q (a (a C10 ALV) Bbp)) (q (a (a Ees ARJ) BXq)))) JfH))))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 Ja7 (b 111 (l (o (q (a (k 6) jVi)) (q (a BRJ jVh)))) (l (o (q (a (k 13) ZA)) (q (a CmT YL)))))) (b 113 (l (o (q (a (a A6s jVq) Ae8)) (q (a (a (k 5) vW) Aah)))) (b 114 (l (o (q D7y) (q jV3))) B3A))) (b 118 (b 116 Dfr (b 117 CJP JXk)) (b 120 (b 119 (l Mfy) (l Mf1)) (b 121 ENi (l (o (q (a (k 4) ASO)) (q (a AwY AO1)))))))) (b 129 (b 125 (b 123 (l (o (q (a BSn sC)) (q (a (k 8) (v 2))))) (b 124 (l JaE) (l JaH))) (b 127 (b 126 (l (o (q (a (k 7) jVr)) (q (a A11 jVc)))) (l (o (q (a (k 43) jVz)) (q (a FUQ jVu))))) (b 128 (l Mdo) (l H1s)))) (b 132 (b 130 (l (o (q (a (k (-48)) jVP)) (q (a (k 47) (v 3))))) (b 131 (l (o (q (a CJT ARI)) (q (a CtU AL2)))) Je5)) (b 134 (b 133 JXE (l F7j)) (b 135 (l (o (q (a (a Dfx ALV) Bbp)) (q (a (a D8F ARJ) BXq)))) (l (o (q (a (k 28) jVk)) (q (a Eet jVL))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k 86) jVm)) (q (a (k (-87)) jVX)))) (b 138 (l (o (q (a (k 58) Zx)) (q (a (k (-59)) (v 5))))) (l (o (q (a Bks jVR)) (q (a B60 jVU)))))) (b 141 (b 140 (l Mdp) (l (o (q (a (a (a AwY jVN) jVg) jVU)) (q (a (a (a (k 4) tG) jVT) jVR))))) (b 142 (l (o (q (a (k 8) jVl)) (q (a BSn jVS)))) (l (o (q (a (k 38) jVk)) (q (a (k (-39)) jVL))))))) (b 146 (b 144 (l (o (q (a (k 116) jVw)) (q (a (k (-117)) jVd)))) (b 145 (l (o (q (a (k 19) jVp)) (q (a D8D jVf)))) (l (o (q (a (a CfU jVg) jVU)) (q (a (a B27 jVT) jVR)))))) (b 148 (b 147 (l (o (q (a (k 84) jVs)) (q (a (k (-85)) jVV)))) (l (o (q (a (k 63) jV4)) (q (a FVF jV0))))) (b 149 (l (o (q (a (k 42) jVk)) (q (a FUS jVL)))) (l (o (q (a (k 43) ZA)) (q (a FUQ YL)))))))) (b 157 (b 153 (b 151 JXH (b 152 (l (o JfI JfJ)) (l H1i))) (b 155 (b 154 FUE (l (o (q (a (a (a (a BRJ jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 6) tG) jVT) jVR) ALV))))) (b 156 (l (o JfK JfL)) (l H1n)))) (b 160 (b 158 (l (o (q (a (a (a (a A11 jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 7) tG) jVT) jVR) ALV)))) (b 159 (l (o (q (a Bks jVl)) (q (a B60 jVS)))) (l (o (q (a (a (a (a (a (a (a (k 2) AY7) jVn) jVS) jVU) jVz) jV0) ARJ)) (q (a (a (a (a (a (a (a ATt AeG) jVZ) jVl) jVR) jVu) jV4) ALV)))))) (b 162 (b 161 (l (o (q (a DAG AeG)) (q (a Eep AY7)))) (l H0p)) (b 163 (l (o (q (a (k 64) jVk)) (q (a (k (-65)) jVL)))) (l (o (q (a (k 64) jVe)) (q (a (k (-65)) (v 1))))))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (k 30) ASO)) (q (a D75 AO1)))) (b 166 (l (o (q (a CJT jVr)) (q (a CtU jVc)))) (l (o (q (a (k (-135)) jVP)) (q (a (k 134) (v 3))))))) (b 168 (l (o (q (a DtA sC)) (q (a (k 34) (v 2))))) (b 169 (l (o (q (a (k 16) jVl)) (q (a CmU jVS)))) (l (o (q (a (k 8) jVg)) (q (a BSn jVT))))))) (b 173 (b 171 (l (o (q (a (k 38) jVi)) (q (a (k (-39)) jVh)))) (b 172 (l (o (q (a (k 77) kH)) (q (a (k (-78)) (v 7))))) JXg)) (b 175 (b 174 (l (o (q (a (a (a (a B62 jVN) jVg) jVU) ARJ)) (q (a (a (a (a B61 tG) jVT) jVR) ALV)))) (l (o (q (a (k 20) jVl)) (q (a C98 jVS))))) (b 176 (l H1l) (l (o (q (a (a (a (a CJQ jVN) jVg) jVU) ARJ)) (q (a (a (a (a CEz tG) jVT) jVR) ALV)))))))) (b 184 (b 180 (b 178 (l (o (q (a CJS jVl)) (q (a CfV jVS)))) (b 179 (l (o (q (a (k 94) jVk)) (q (a (k (-95)) jVL)))) (l (o (q (a (k 95) ARI)) (q (a (k (-96)) AL2)))))) (b 182 (b 181 (l (o (q (a (k 143) jV4)) (q (a (k (-144)) jV0)))) (l Mfe)) (b 183 (l (o (q (a (a C12 jVl) jVO)) (q (a (a (k 23) jVS) jVb)))) (l (o (q (a CJT jVN)) (q (a CtU tG))))))) (b 187 (b 185 (l Mdq) (b 186 (l (o (q (a (k 25) jVN)) (q (a DTp tG)))) (l (o (q (a (a (a (a CmT jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 13) tG) jVT) jVR) ALV)))))) (b 189 (b 188 (l (o (q (a (k 108) jVk)) (q (a (k (-109)) jVL)))) (l (o (q (a (k 326) jVm)) (q (a (k (-327)) jVX))))) (b 190 (l (o (q (a (k 218) Zx)) (q (a (k (-219)) (v 5))))) (l (o (q (a (k 54) jVp)) (q (a (k (-55)) jVf))))))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (a E0a jVN) jVU)) (q (a (a (k 27) tG) jVR)))) (b 193 (l (o (q (a (a (a B60 jVN) jVg) jVU)) (q (a (a (a Bks tG) jVT) jVR)))) (l Mdr))) (b 196 (b 195 (l (o (q (a (k 29) jVN)) (q (a Dft tG)))) (l (o (q (a (a (a (a CfU jVN) jVg) jVU) ARJ)) (q (a (a (a (a B27 tG) jVT) jVR) ALV))))) (b 197 (l Mds) (l (o (q (a (k 31) jVN)) (q (a EfC tG))))))) (b 201 (b 199 (l (o (q (a B27 jVg)) (q (a CfU jVT)))) (b 200 (l (o (q (a (k 132) jVk)) (q (a (k (-133)) jVL)))) (l (o (q (a (k 398) jVw)) (q (a (k (-399)) jVd)))))) (b 203 (b 202 (l (o (q (a (k 66) jVR)) (q (a (k (-67)) jVU)))) (l (o (q (a (a FUV jVN) jVU)) (q (a (a (k 33) tG) jVR))))) (b 204 (l (o (q (a (a (a CtT jVN) jVg) jVU)) (q (a (a (a (k 17) tG) jVT) jVR)))) (l (o (q (a (k 34) jVl)) (q (a DtA jVS)))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 35) jVN)) (q (a ENx tG)))) (b 207 (l (o (q (a (a (a (a CZc jVN) jVg) jVU) ARJ)) (q (a (a (a (a CA1 tG) jVT) jVR) ALV)))) (l (o (q (a (k 36) jVl)) (q (a (k (-37)) jVS)))))) (b 210 (b 209 (l (o (q (a (k 37) jVN)) (q (a Eec tG)))) (l (o (q (a (a (a (a D8D jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 19) tG) jVT) jVR) ALV))))) (b 211 (l (o (q (a (k 38) jVl)) (q (a (k (-39)) jVS)))) (l (o (q (a (k 39) jVN)) (q (a (k (-40)) tG))))))) (b 215 (b 213 (l (o (q (a (a (a (a C98 jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 20) tG) jVT) jVR) ALV)))) (b 214 (l (o (q (a (k 164) jVk)) (q (a (k (-165)) jVL)))) (l (o (q (a (k 165) ZA)) (q (a (k (-166)) YL)))))) (b 217 (b 216 (l (o (q (a (k 82) jVo)) (q (a (k (-83)) jVM)))) (l (o (q (a (k 41) jVN)) (q (a DtC tG))))) (b 218 (l (o (q (a (a (a (a Ds0 jVN) jVg) jVU) ARJ)) (q (a (a (a (a (k 21) tG) jVT) jVR) ALV)))) (l (o (q (a (a (a (a (a (a (a DJC ANR) jVN) jVl) jVV) jV4) AO1) BXs)) (q (a (a (a (a (a (a (a sC AL3) tG) jVS) jVs) jV0) ASO) CZq))))))))))))
  (d 73 (d 10 (iU 0x122e270e072f807000211617001a6401074c40622c423153494004864804857001a47c020c0fc374f2914c444850272502915e1480652056797be0cb93221bac9717c78100214e1b44b3c310bc2b3d54800e06a665202e2676ceb24c0b12a2fdc5a6582cd9cd4e13386c139f94ca038eafb5f15e0295ea1e7047b5cac9fe354a87d9fa704906ca051b43d59578833083121711c1f52110a253ca01aa24ef93be93b89de0595b29de758793b933a134532fda08a69d14467689d4fc349df75a27767410fb30b4129715c1f5229a2bbf79d0394980c0b1519bf4fe11f09812e04401ec4815dccd731ccb466b816c29028504707c4850316a6c6940402e63940201e4320180e29) (iU 0x244320180ea6501c13c083974fcf3284c83373d22ea38ce8f21326bd769b99eff8f2f20c7b8f5f58706bc13110328a18a118128505a3218404048591129a20120504860678e9f079a42d398fa148d2311c8014784c7751e04c639c948645f4ea26a705a2e545e45d8e51a6d3b0cbd05dfeac292fd020e2419523184c0a92271a21128a1a404e44252dce58bce20c08e39ee242682aa5200905204904484f20e8caa224e3e03eb9f0e941f06fe96a0714f293a854433e3c09293a1c4fc21115e6e7a5a457148745020f6d01112c571f04fc10411a140a41f521c87936d1fae905095a20d8f074cf94983d5343e318b4f496d25340501f0f68a34914df40420048644e07c5b29d3714212584a2381aa39d8f388a6939a9ba9371727618ea267dc43929d50819f9109a0493eaa39303dbe8b489730cc1c8b79449618a9a229f9e4b4ae8e885a4bac27ce1f89e7523e4c8f61e5e525401ad128ce9929d395e2b49984272ac3823d7c5ed3a34d3525483e1488f1c2fca9e00002a4ba4995c2d0fce4bdde974c57941764792ed75491704caf3a2144409ae578e9c7421a10eac5720211e250fa5e34210a10a44120d1a96c4d090449405485a3fac165c4e34f89af09c1103cbc54b05611138c29a71782d644bc56180eeb4199c69f135e1382207978a960ac222718534e2f04f225e2b0c06f5b180c2e19844061b0986514118d84351034648892814070646d06433ae1743879cf73c27b26a06126409ec970a1c84918e8c8a792be24a662892ae1c8bebc3c1d27b7e13d93919340f59242480cb4248c746453c95f1170913230249570f4575f15602f0bc5f9ebf174c0bb2e8bb83ca997494813353aa04144814fa84eb86e2795be17ae7db911e040baa0d6917a5c52454389f9520c2204cb9ec47a3c10e4475f17b528557a5c59f0a4478e17e54f00002505dfe570519a150c81f1785c2fa911a34295302ca9d1a0958718e34f60d6a3f570b83f123b)) (d 79 (d 83 JL (d 56 (iU 0x3929184141fb3674f49488aa6b93623495da93f27a4fe9e938f60dbda4d4150a98a65eb98d838d4111cef55170437ba6146a286aa3d8f1a393a45272c8a82bd751d34b55693e41c828503a07cc7280403e39785fc47232985c62c2069c4d1d21428ed11b4422b3698c55c3309c6ff750c8dd3c844a7823230c0b8f8610a8690ac87780a8cb9066cd8364f787877a6eec4637c5f2768cd9389756155a5449d589ba9244908117b1686442e39d64ac2a07c867eb3f2ea81c0092a121503ab028de38f1baf8110ce4d3fc3e0243332668f8dd71ba36972eb0210ccd40bf0e6121618c1f99efe81977ad0227876e3e149b6e51998738a52660c29c1581077d199198d00a67fb3f118df3a11) (d 57 (d 89 JQ (d 4 (jU 5345936 0x5ebd7985d5d3d5153fa4422e00108e95913) (d 85 (jU 12882458 0xbff9ebff57e5d7fe014f442ffd2692ffb65754c7f17fcbfa2ffcbf6e63f914a130a64b98cc84c84c0b93517feb2613) (d 86 (uCP 0x179f8cb905d9f4e8d094f0174feb014cce5613) (d 46 (uDe 0x14891182469448a45844011240a2137cb0520c010904c640929453424) (d 82 (uAz 0x91910ac52) (d 9 (uRW 0x4be9f826f8a7c051820a7ccd129fb125b05a453c4b12c704f7ad1b6244e29fb2c4a7a7e498e2d4) (d 95 (uPK 0x23bef37f5e3bc0d2446477b6a51ddb3357bd23b847723bd1c3e61e7ef46fe2699b3d273c679bb548ef5a693) (d 92 (iU 0x3118c9c3f321943cb9b9facd97a6a3d4a8275ed0a3f0b4c264e22ff422c0800a3c01834e494f82122126e6f44bf96d96fcce3c9f2d008ab43322f2e08e2c37e38c2e25782d9de0b0e08fcd66334cb0693f614714342a83f86cfad8f89a286ba9e090260a7e39e08a8829e12ce1525f93f5c1f13456c30452004fa3842a0000470fe12a4e25f4fc137b98e14f80a30414f99a253d2637892d82d229e258963cefbd68db122714fd96253d3f3f5a829a3e33f399e0cf3f819f33004410cc59470827464591648c27fdced39328c9e6ac8320cace8c96622622e884be7e8ef84dc9c420230cc422619c7f298ab3866279c190fac53c557c192cccd2641953322612725322a03e0d) (d 102 (d 103 (uX8 0x71beb373e325fc3dbd3547c094cc2151f5ed28d5b7c915fd71a3d1ab1b92e30f41de75fd12fe09a49b2749cfc67e63575db92547d62693) (d 104 (d 105 (uFE 0x638f80bf4e67c1fc044a03f9c8cc863680f9fc2a53221c0efedf248cc7a8279ffd7e894) (d 106 (uAR 0x801562108d) (d 63 (jU 8555035 0x31e337a2e7a67fea2c11516331bcded931f46873976b1d398a71e39c9930ded78645a9c9) (d 107 (uIS 0x24cac44458fee0125ee3262f63fc937b03d27b21e38e3762d9245c0220962d022e02e3ee3f7b5b142e4) (d 108 (uEe 0x5b89c2df3c29cd52dc0645b9cc4b73f2bdda65ba58e8f75315e80104421b02c12dcfed5a9004) (d 109 (jU 3183370 0x7201e3c3301222c43) (d 110 (uBR 0xbe3e173cb1ee24f012279989c56a636b3381c4a450fdb2ee31a3880400027c981c66a5d4f) (d 111 (uVv 0xa63f9e8fd72538dc3dcb9313271ee1fe8c1a70e5ee49c81e68a9000203a3f8c98f27f13) (d 112 (d 113 (uAO 0x14f432010098) (d 114 (uE 0x8074574261) (d 7 (d 115 (d 116 (uBB 0x4f1904da799f5cce02210339c8e5840b7467193c930f96d6e723925baf99e64b2ab74f) (d 117 (jU 8590103 0x198e4c0d67c5e7c00a0c678cfb32c84d8abeb307e6994605893be9f13b3c7f307b22f) (d 118 (d 119 (d 120 (jU 6427293 0x2c41728caa7dcbb5a7942744c89e981691921f29088bd946c2b1a569cfc8313b27) (jU 5348122 0x1b0cf9745ef5c1f1cba715cb67873e4c4fe2c5b3c29d830be3fe785f)) (d 121 (jU 5315348 0x6c9ac4bcb48165b3346f8802883568279dcb8da87f) (iU 0x7a08804ce1717c9f32284cd28d14094926922086ca2d02ccdd20324d828118b87a0fbc1b072fba38bb5c59596938581a5a193c6465a56298c0c6e3f5b317c1406c603d07decf87d3f09cfe8040b0f9fc4cd194fb5a1e9482723e6c241070945cf4d4d8f22b51ea81899e9c3b85e09068442a191820a80a2476288d0399fa03d46586c201e0f8744225148b0803253a9446818bbc61cc6a391e90489ac924d28954b25c803f92e03c1f30994d18cda713a5b3e11e945e39627f174c698f4e8d12f9182681aa2ecb93ddb2749d924bc7e87f0f60752948f11f06972fc7b88fd3dc6d8f6763622f48f28f466a62f4457533047980b320322f9fa95e104b7fe68c66d389d2d9e4faf47bb7e3a8cc79c627cb130451d9f4a6e729c78fcb13c1026c603407d4af17edcfcf9f4fc763e78e23d2f2bd6698f40ff24f05e60cc33e7eae92074fba55e2fcf9f9f3e9f8ec7cf1c47a5e57acd31e81fe49e0bcc19867cfd5d240e9f742e139f2d245f2443d410604a25e4000ebde787b7cde78d194f393e3ce312153d6c0044abcb4b53c14d271f80f1f28081353e2083e3b3e13bf676b4dedf9ff2f1a8d8ec5780d46d9062bcb5a262b93b3d950a62bb315d62a5d98578f88a3dbd054646b2315e7e62babef481aa35343983f18b9cadb8eb94769eb5ae3d757689bea254b943ea43f4d3550fab5cfd17a4e0a325362283e283f573f1e5ca74f226f1f9f1e2d19136049901f9620c701b78f8fda94c81e3cf802b4120089553091ec18020204c62931088123bee0bdeb59190b67b5f47434288892e5982061219052ae2c8b24b8223d14e80ba2f20a3453a2483e8be22ffbb51e45f05e67c36147c798bc068c4818bcf6988be671af80c5c568d19b714583b5e97897ab08619b095e8c062eaec2833baebc5fa7e7cfa7e3b1f3c711e97ccd31e835ef24f28330cf9faba481ab9efc0f59bd7c7619a79fd7cf1c541697aee13481d57976058769781663931faabe480c2353c2483e41c2bc90e3ee5fc0ab71cae00457243351f80ea7525120c2a5809e2c04cf0ad5042b9fd5408cf82738fc2f14ded1916a7f6bd3a345222975984189190aab964b29708abd1fa05e2e9e1fb6fc31e1fc3934c968f6d494a2437c7f78008bde3d117b8b8492ab9ee6f723d91c07e6544aa9a0010ddb68fde3f7b95e80818935343383e5e05a1f8349e592b867d96b810650624bd080a246201583fe0eaeb86144f3eb85c484a2292d342011210486ac98992c295e3029007169e0a035382283e71cdc5d775e58e3e2f23c7a3ad23a8e91c8e0dc8f0ac4ac8d4708c00ac271e7d1c7d1b02624b7e28223d4c12a7a6bd2214d221408a6e2044f44e021891084243a3f4a8c081db6f7c2f578e4cbf2b75e67ab09e4c539b44659a4e244cd094aecd3308126873e19277ac882335f008b0b12cf048f148486810aa4920e34e2161ec04fa010c0733f60fe8e5e4bd7c58e7ea40fc88fa119e196f0f3fc8918906013633f821e3e72cc820b2f711a79e9f1b1e7180a08ba98e2411407f682e4131d24145d080a1353a1c83fb8dcffa7fa3e910acdb46f840059838ef1eaf608fe1531ee10ba00b345e2051485420850156d206146241283e5f))) (d 160 (d 124 (jU 4266769 0x2f6eb0d275a45756e3788050d771cb787f) (d 125 (jU 5282587 0x3c5df13d1d9e4f8cc7a4203d5d4c902c1c03fb41720985f09ee84) (d 127 (jU 4201237 0x45c9e03a4f68c5b590558837004893c08382bdd12a7f) (d 133 (uSp 0x376befb85fe97d2214d11b68cf840059834778f1de87e87f) (d 135 (uL0 0x13b19dfc3e744c57a9e4611a7b1c9de00426502779938cec53a466929849d9cec93a44e3399a4a9c29e6a732779fcecaea74) (d 136 (jU 4264603 0x20f5f1e0d4eb5a1e948269a4b01203c08bc6328255a3e0c4e27) (d 120 (d 138 (uMP 0xa41fb13a1f4e5ad7985c7d13a68497287d487d1a6a4295ae7e8ba27) (d 139 (d 140 (d 141 (jU 6331035 0x13cb9f0ff3cfa7c6c71ea03cc47a66c2898763d4cdbb481319f3f0f684) (d 142 (uRu 0x76f1e45f117fc722f82f33e1b0a3e3cc5e0346240c5e7b4c45e3b4f38d7c062e2b468cdb8a2c1daf4bc4bd58430cd84af46031757614) (d 143 (jU 5345950 0x5e1f17d7626c96a7ed743e9a52a5197b310c9079145d759599711791d1f41726ba7) (d 144 (jU 6427294 0x67fe5d5ec4d190d3bb5a7942744ca136605a4e487ca4222f651a8eb16569cfc8313b27) (d 145 (d 146 (uCE 0x3f6fa0ff9cb94e9e44de3f3e3c591f2c89b024c80fcb106380dbc7c7ed4a64) (d 147 (jU 5247644 0x6d9c4587e6b0a753975ac7ad5a59abd405961479611f2a54b147ab59f2972a7) (d 148 (jU 11672216 0x677089fae2675ded3c3ccdb1f3bc709f58cef6cee4cee1dcc6776cee8ced0ce8a0d6f70b036cef3f6775774) (d 149 (jU 4233888 0x1d5de1fbe78d194f393e3ce31144a9eb6002255e5a5a9e0a6938fc078f94) (d 150 (jU 9441945 0xb69ec62c79954be95396f5d8c002632c68b5b1c2d608a549ac47d8e2c3f8242006e9bc9d8cfac5d8dc) (d 151 (d 152 JR (d 154 (d 155 (uVN rZ) (d 156 (uSf (KB oU 154 0x1)) (d 157 (d 158 (uVN (KB rZ 212 0x280000d)) (d 161 (jU 5282588 0x7c0e5fab9e0f27c6639ea079a26c5127c0fa65b89e4f5204c2f8f684) (d 162 (jU 11836188 0x9d84ef849fafe7458ac9e611a798e9de00426504ef32719d8a7499a4a6127673b24e9138676692a70a79a9cd3bc7f3b1a788ea74) (d 163 (jU 6427422 0x20383069fb09a32a93b9ad3ca13a26427a605a46483e52110bd946c2b1a2b4e3f20c27627) (d 164 (jU 6363934 0x5e0bacf67c574531c7a4079667266e049f8cf24d1b4713e920130c78ff5504) (d 165 (jU 12917535 0x133e39b57d674f942ec64f4859ac4c7563804445b0563a4cc2b1622417b69f2e3e53ac453307c83f5ed9f947e525eda5602b13560d58e3fac557b71584) (d 166 (d 167 (d 168 (jU 3187474 0x1c2bbdd0059a2f1028a42a104280ab69) (d 169 (jU 5315346 0x2f0b8fd7b3e1a4e5a40bc5b8cf100a19771cb787f) (d 170 (jU 12884764 0x9de277fa7ce898af53c8c234f2de7624ef002132813bcc9c67629d233494c24ece7649d2270ce6692a70a79a9cc9de3f9d8aea74) (d 171 (jU 6427423 0x38f139a7ec2722993b9ad3ca13a265094ec0b49c907a390885ecc99561395a79c2720c27627) (d 172 (uSf 0x6e337fd2fa4429a26da37c2002cc1c778f1de87e87f) (iU 0x2655a801403758d0294f835a801403758d0294fae57ac1002866eb1a0529f62b259ad16ab6400b5a1e401504781f37dbae172ba400a69bac6814a7ddaf17abe5f8803f50a974a2340e67f01002a65523a8a11a07cdf82c261a00558dd6340a53f118ac663b2192ca1003108ea288681b3be5a00578aa475142340f9bf319ace400b09bac6814a7e7b41a2801643758d0294fd269b51002ce6eb1a0529faad66bb61b28016c3758d0294f82dc378ff25f488566da37c2002cc1c778f0ef59820fe15cae2c62c75cb73e5517d29396daec60013196345ad8e16b0452a26b10fb1c583f8242006e9bc4ec63eb13b1b812026322e83ef0fd39e7e78d19279c9d8f38c4512a7ad80089579696a7829a4e1f80f1f2808136402203e27613bfcfb9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e37bdf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fe1d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b7f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fdbd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e37b1f89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fd5d3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103e8cb83a6fb4462189ee35d3a504e446534602ca3893924115b14651ab0d0ae9c3f9034b09e0c4373a2803fc5f36bcfb09b25a4fcd741f4d29528cbd9886481e450baeb2b32e22f11d0fa0b89ae4e0a3263c2683e9d84efe8fce898af53c8c234f18e4ef002132813bcc9c67629d233494c24ece7649d227067334953853cd4e64ef0fe7615d4e818937363683e40092340044ce3e1f8f8f673c1e4f8cc73d40f344d8a24f81f4cb713c9ea40985f1ed080a136382083e3e1fc5d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e6e379bf89fe23e910acdb46f840059838ef1e2bd820fe16cae3e1fbfd3dbcf93e331c7a80f311e99b0a261d8f5336ed204c67c7e1ed080c136362103efc739fa7e5e23044f26d766c5892634a93026480b5a28ca35428a1a24630fcad44821cbe26c3343f84b1dcb235f3780412ec26f34dd9190ec69b9a6e44d94c0854fb376b9bdd375ed2126472c2883e385ed75e7ed191693f9af4e8d1454514bacc20c48c8555cb2594b844af43f40bc5c9e0a3363a2603e27613bf67b9febf9d131593cc234f31c9de00426502779938cec53a111f266929849d9cec93a44e19ccd254e14f353993bc7f3b15d4e818936383a03e6e3789f89fe23e910acdb46f840059838ef1e2bd820fe16caef87d6e3dbdf27c6639ea07989f2322898ecf50fed08c82637c7e392dd080a136382103e30685f03293ee581e692430566b0c69253061ca9be1fe08247281a03ef0403afcaa53def3c980083c08b1070c032847be512082462c1903f72c11634bd4ff5f49fc38504c2c9f964523363af2e00e92f2e553f3794953f6b94f8585e5025e579492d09ee145c2ac8c048cd42445e5c7f7945791881ab36384003ee0e479a7f688c6327b9ae9d2827223242363009d4712724822a9ca328d2716ce69c7f20689c9e0c4363e2a03e4ec277d0e93f5fce84ec3b22798469e63a77801099413bcc9cd3a12734c1a7789db27489c07e59d8ced54e14f3538bf3b15d4e816936383703e3e1f9fd3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e371bf5f93fc8fa442b36d1be1001660e3bc795ec10fe1649e3e1f99d3dbcf93e331c7a80f311e9994642898763d43fb411904c67c7e1ed081fc8e5f)))))) (jU 11672346 0x13bc09dd23fafaeb97672fe98f3be244a9c4ef911f29de847d9fdc3b369de04ec8ecb4f337b069b1cef8fd3bd8c7e64)) (jU 12720923 0x1d989dfc11fd7cbae4ece5fd31d3be24454e13be423e49de823ec7f70766c9de027643b2c9e66f60d3634efd2779277b0c7e64)))))))) JU))) JV)) (uB 0x401fc97))))))) JW))))) JX) (uAO 0x10064a75288d))) (jU 5346078 0x1f9f4c4d8ad1e63e0fe796b95c3e9e183da227659a5730a38649001e1f62ba13)))))))) JY)))) Jb) (d 115 (uA1 0x88084a7df126c7226029113334620fcd7a8a1100814423275d59af2885111af424cea113934a229af29c538094) (uFO 0x18f14c9ffc58b1cb780e45bce71b63f366ed82d2b6458fa3b3678d9a30728e2816f99cada9b318c319184))))) (iU 0x1407ae4074df6f21327df89398e44e02c889ccd8c494da1afa8b0890212892333aeb66be5145148d7d0999da1138fe254d7c11027896009a0cf47b9a2c19209)))))))))) (iU 0xda4d69390dcfe7f9e48a7b2be6f9ae5c2c3c345c342b966d0b0500090a25efd4080a347301f03e8567e89c47991a519ff600a5f62722eac841366fa24e2ea4a4426149dcdb4d85feb43927d10904b29b09e14837322e03f1268acae84cc40720852e6f0fd051d27d7668226caaad26292ca88de27c5440894a22c3f48ae280a037302003e09))) (iU 0x280f5c9b49a4e9dfcf675bd9fdeefeab4e00c969c998a07a2df64ee5fc8b4da07ab43267daa4fe4fe13c2ce241b207c7e5a6579e40b41b1918c1f229c3f24ea1ea99e2469c100497046ba29c28a0474b9a7009024b367b0db587b32cc869395920b8088e0fd9648710b49b9a18c1f9209))))))))))) (iU 0x501eac9481432f0bf88e46530ba3881a68e2248e90a147688da21159b4c62ae0e534281c83ede6fcf3207010dd88b8168ba9624f221a410b0d7602b820c2372e1a83f7afd2234aa2e40b2a6ba4acaa315c7660c57753e1453e09)))) (iU 0x1407aa4512c9cc0e531c8e0adfe831e78b5249641e11c8084d5e2b257a554123c2600960a8c210ae4d29aa0aa96222d8e12500d6435e5de9364e45b06b7d5a99dd9dd749c4f10354e8342a050cee4b78c280f41082819911c1f5dffb3660e4d81468225113011a813c618ac698a307e94d41748d11361d2ee5d1745ea109392971381f041c1c8cada4d17ff9e9b59cd9e1d2ef75fabbfc0146a20eff24d147fae699bd4de48efed1febbe37de4af206c3a31fc423fe3f3bfed986cc8d84d910c49b1c1c81f9e71578ce42b1f0d2398e7a9800201240d2c68393982d079611215968306829a0d0d03390ac13c676cc7d06839fb41e4f309e684f113c90c01a9c1d41f92677f73f3efc89f1eb9eaf07ca2787de8ef9de93ac2272658613ac226961a3de859c181e98c310c9c89eae1ecc33431192167253a3403e237fa7e29f86b91c897053a38e23946b18229191c7244212201112409525f1668822509102252be2629c14c08721c82865ff7617ca942b5e89ae292e91dc85e50534040ad662bd454430afe0c9500e5bfcbb61a6e6b1e158e7c40053f106989e1023979e5b3942b03fe58f2c8202e60262d7b83dd7c485632411f93160624d4c8c80f9c8bc34f2f7a4fc9e00897e0d37ead267bb3dd7a4f14a8f49d0341521499ee4bfc61d7a0424c68604d07dafd80c7de75f5079160841af3f4f5a3119e4d7dd61ac9a8eb0327f3cb03100206d7dd64219c24e68645207c49c9403547b57ccfa7864a3e1467956ba23d573d578abaa46dc6895cb85c548a47aaea3ed9875b8448adfef35f3e0f458425af3ea36267a6bcd64f58d69a9d60c9f9eb01b200804063d6913cc443bce522ff491f9bbe001602d6505e1246322e7ec02722e6917d245a96b90cdab00881290ef00ef01de8b1383138a45f705ed566ce1cc34303583e55ffb695be2aff9e6c3e0098163087e4abfc95b255fedbe191e9557e3cabfe55f6e3d2a94915782af0abe61a043404d80abfefd5faafb661ec24343b03ee2721ca6ff9787f68e40200fca8fa169c043f33f4ea45ea805a7e80827ecff319c3babc102783deef5c2f6bc5cae69535d21be8ae2801228c85ed77457080a3362e1d03e207fff370767b7678028924c3b3c9344ecf20226dd9d933b3a7611fb2d0112d8fcf60ecf67677d922f8fcb682c54f00e8ae84c2052fe29e864020130062ee72385f37df9488d52ec0b22e29174959238cbb306b44f830cdc98600f8be6fbf2c8c6d6cc45cac14ac94889cad1ca4484884056c47908310dcb8740f9c010be6fbf17a705eecacec7cac14ac8837f923002804102202060bc3fb0ae080c437322183f7e6fbf8be9e0beee573b8fcae0b2b91437fc91c0450080888c060705f0fee15c280e537322483e2f9bdf09af9c2f07dab03e4fab0aad2a2460ffa429020a14800041787ec37220c427362303e47)))
  ⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩,⟨⟨⟨⟨UW,⟨Qo,PT⟩⟩,⟨My,⟨TS,NA⟩⟩⟩,⟨⟨Vo,⟨Vg,WK⟩⟩,⟨⟨yk,VH⟩,⟨Sj,XZ⟩⟩⟩⟩,⟨⟨⟨Tw,⟨Rk,RC⟩⟩,⟨⟨Sl,PZ⟩,⟨Oe,Rb⟩⟩⟩,⟨⟨TM,⟨St,Sx⟩⟩,⟨⟨r50,r51⟩,⟨ZM,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Yh,⟨Vh,Ux⟩⟩,⟨r57,⟨Zy,ZF⟩⟩⟩,⟨⟨Wi,⟨r61,lS⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨yU,⟨iW,kQ⟩⟩,⟨⟨oL,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨qJ,⟨Zt,lG⟩⟩,⟨⟨r77,wB⟩,⟨r79,lF⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨zO,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨AEd,AUs⟩⟩⟩,⟨⟨Adu,⟨AeV,AZq⟩⟩,⟨⟨Af7,Ajv⟩,⟨AcF,AmX⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨Ak5,⟨AcP,Am3⟩⟩,⟨AeJ,⟨AlZ,Ar8⟩⟩⟩,⟨⟨Ar9,⟨Agm,AuN⟩⟩,⟨⟨Atd,AuO⟩,⟨ArY,A4U⟩⟩⟩⟩,⟨⟨⟨A7h,⟨BDD,BDE⟩⟩,⟨⟨BDF,BFQ⟩,⟨BFR,BFS⟩⟩⟩,⟨⟨BHe,⟨BKV,BKW⟩⟩,⟨⟨BKX,BHf⟩,⟨BHg,BKY⟩⟩⟩⟩⟩,⟨⟨⟨⟨BMv,⟨BMw,BMx⟩⟩,⟨⟨BPq,BPr⟩,⟨BSw,BV4⟩⟩⟩,⟨⟨BZs,⟨BeH,Biu⟩⟩,⟨⟨Bnq,Bnr⟩,⟨Bns,BtI⟩⟩⟩⟩,⟨⟨⟨BtJ,⟨BtK,B7C⟩⟩,⟨⟨B7D,CE9⟩,⟨CFA,CFB⟩⟩⟩,⟨⟨CFD,⟨CPA,CFE⟩⟩,⟨⟨CPB,CFF⟩,⟨CPC,CPD⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CFG,⟨CPE,CPF⟩⟩,⟨CFH,⟨CFI,CPG⟩⟩⟩,⟨⟨CPH,⟨CPI,CPJ⟩⟩,⟨⟨CPK,CZ1⟩,⟨CZ2,CZ3⟩⟩⟩⟩,⟨⟨⟨CZ4,⟨CZ5,CZ6⟩⟩,⟨⟨CZ7,CZ8⟩,⟨CZ9,CaA⟩⟩⟩,⟨⟨C2a,⟨C2b,DJp⟩⟩,⟨⟨DJq,DJr⟩,⟨DJs,DJt⟩⟩⟩⟩⟩,⟨⟨⟨⟨DJu,⟨DJv,DJw⟩⟩,⟨⟨DJx,DJy⟩,⟨DJz,DJ0⟩⟩⟩,⟨⟨DJ1,⟨DJ2,DJ3⟩⟩,⟨⟨DJ4,DgV⟩,⟨DgW,DgX⟩⟩⟩⟩,⟨⟨⟨DgY,⟨DgZ,Dga⟩⟩,⟨⟨Dgb,Dgc⟩,⟨Dgd,Dge⟩⟩⟩,⟨⟨D8t,⟨D8u,D8v⟩⟩,⟨⟨D8w,CPL⟩,⟨D8x,D8y⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def K2:RArray Lh:=(b 138 (b 69 (b 34 (b 17 (efR Je6 Gzd Bij (l (q (a H8Y AO1))) (l Mdt) H77 (l Mdu) (l (o (q Gxb) Mdv)) Bbo (l (q Mdw)) (l (o Bne (q Mdx))) (l (q (a DJR Ahn))) (l (q (a jV1 A0Z))) (l (o BZf (q Ds7))) (l (o ENp CJW)) CtO (l Mdy)) (b 25 (b 21 (b 19 (b 18 Gyg Gzb) (b 20 H72 (l Je7))) (b 23 (b 22 (l (q (a (a jVU AUz) BXq))) (l Mdz)) (b 24 (l Je8) H0V))) (b 29 (b 27 (b 26 GuY (l Je9)) (b 28 (l JfA) Asy)) (b 31 (b 30 BAS (l Md1)) Md2)))) (b 51 (b 42 (b 38 (b 36 (b 35 Bkt (l (q (a jVz Bzf)))) (b 37 (l JfB) H8i)) (b 40 (b 39 Gwn DTv) (b 41 (l (q JfM)) (l (q JfN))))) (b 46 (b 44 (b 43 (l (q (a DI8 Aun))) E1i) (b 45 (l (o JYh (q (a (a (a AO1 jVz) WI) jV8)))) (l Md3))) (b 48 (b 47 BCG (l (q (a ALV jV5)))) (b 49 (l (q (a ARJ jV3))) (b 50 CUA GzT))))) (b 60 (b 55 (b 53 (b 52 (l (o BZf ENn)) (l (q (a (a (a E0d jVs) AMU) Ak4)))) (b 54 (l (q (a (a (a Guc jVV) AOQ) A5t))) (l (q (a Md4 Ak4))))) (b 57 Md5 Md6)) (b 64 (b 62 (b 61 BqB BzY) (b 63 BwE BgR)) (b 66 (b 65 Eev FUB) (b 67 (l (q (a ALV jVj))) (b 68 (l (q (a ARJ (v 0)))) (l Md7)))))))) (b 103 (b 86 (b 77 (b 73 (b 71 (b 70 (l (q (a AOu AYV))) (l (q (a AUz APW)))) (b 72 (l Md8) H73)) (b 75 (b 74 H75 H76) (b 76 (l JfC) (l (q (a BXq AOm)))))) (b 81 (b 79 (b 78 (l JfD) (l JfE)) (b 80 (l (q (a (a (a (a (a (a (a (a (m 10 jVV) (m (-7) jVX)) ARI) AMU) E1g) H8V) Bsy) (m 10 AOu)) (m 5 AOm)))) (l (q (a (a (a (a (a (a (a EN9 jVm) FVT) WI) jV6) Ctl) (m 6 AOu)) Gvn))))) (b 83 (b 82 (l (q (a (a (a (a Mdj (m (-51) jV0)) FVX) (m 161 AOu)) (m 10 AOm)))) (l (o (q (a DT1 AYV)) (q (a (a Cfb jV4) jV6))))) (b 84 (l (q (a (a (a (a (a (a H0L AM2) jV0) AL3) CtP) ASD) jVb))) (b 85 DTm JfF))))) (b 94 (b 90 (b 88 (b 87 DTu (l F5r)) (b 89 BXr JfG)) (b 92 (b 91 (l (o (q (a H3g Ae8)) (q (a Eek Aah)))) (l Gv3)) (b 93 E0Y Dfp))) (b 98 (b 96 (b 95 B3A (l Je3)) (b 97 EfF (l (o (q (a (k 25) jVm)) (q (a DTp jVX)))))) (b 100 (b 99 (l Gub) (l (o (q (a (k 19) Zx)) (q (a D8D (v 5)))))) (b 101 (l H2a) (b 102 Dfr (l H2G))))))) (b 120 (b 111 (b 107 (b 105 (b 104 JfH (l (o (q (a (k 25) Zx)) (q (a DTp (v 5)))))) (b 106 DJY (l (o (q (a (k 25) jVs)) (q (a DTp jVV)))))) (b 109 (b 108 (l (o (q (a CJR ZA)) (q (a CZb YL)))) (l (o (q (a Bbs ANR)) (q (a (v 8) AL3))))) (b 110 (l (o (q (a CJQ jVy)) (q (a CEz jVa)))) (l JXc)))) (b 115 (b 113 (b 112 Ja7 (l (o (q (a (k 39) jVw)) (q (a (k (-40)) jVd))))) (b 114 (l (o (q (a (k 13) kH)) (q (a CmT (v 7))))) CJP)) (b 117 (b 116 (l H2k) (l JaE)) (b 118 ENv (b 119 (l (o (q (a (k 21) jVk)) (q (a Ds0 jVL)))) (l (o (q (a (k 31) ARI)) (q (a EfC AL2))))))))) (b 129 (b 124 (b 122 (b 121 JXj (l Md9)) (b 123 (l Mg4) (l (o MeA MeB)))) (b 126 (b 125 JXP ENi) (b 127 (l (o (q (a (a A6s jVN) jVU)) (q (a (a (k 5) tG) jVR)))) (b 128 (l F7j) (l (o (q (a (k 29) jVk)) (q (a Dft jVL)))))))) (b 133 (b 131 (b 130 (l (o (q (a (k 28) jVe)) (q (a Eet (v 1))))) (l (o (q (a Bks jVp)) (q (a B60 jVf))))) (b 132 (l Mdp) (l MeC))) (b 135 (b 134 (l MlP) (l MlQ)) (b 136 (l F5s) (b 137 (l (o (q (a (k 37) jVk)) (q (a Eec jVL)))) (l (o (q (a (k 16) ASD)) (q (a CmU AOm)))))))))))) (b 207 (b 172 (b 155 (b 146 (b 142 (b 140 (b 139 (l (o (q (a (a CZb jVg) AOm)) (q (a (a CJR jVT) ASD)))) (l (o (q (a (k (-79)) jVP)) (q (a (k 78) (v 3)))))) (b 141 JXG (l (o (q (a BqD jVS)) (q (a (k 9) jVl)))))) (b 144 (b 143 (l H0o) (l (o JfJ JfI))) (b 145 (l (o (q (a (k 47) jVk)) (q (a (k (-48)) jVL)))) (l (o (q (a (k 46) kH)) (q (a (k (-47)) (v 7)))))))) (b 150 (b 148 (b 147 JXI (l (o (q (a (a (a CJQ (v 6)) jVl) jVO)) (q (a (a (a CEz jVQ) jVS) jVb))))) (b 149 (l (o (q (a (k 51) jVk)) (q (a (k (-52)) jVL)))) (l (o (q (a (k 152) jVm)) (q (a (k (-153)) jVX)))))) (b 152 (b 151 (l (o (q (a (k 102) jVz)) (q (a (k (-103)) jVu)))) (l (o (q (a DJE sC)) (q (a (k 26) (v 2)))))) (b 153 (l (o JfK JfL)) (b 154 (l (o (q (a (k 55) jVk)) (q (a (k (-56)) jVL)))) (l (o (q (a (k 54) jVe)) (q (a (k (-55)) (v 1)))))))))) (b 163 (b 159 (b 157 (b 156 (l (o (q (a (k 27) jVR)) (q (a E0a jVU)))) (l F5W)) (b 158 (l (o (q (a CJS jVr)) (q (a CfV jVc)))) (l (o (q (a (k (-62)) jVy)) (q (a (k 61) jVa)))))) (b 161 (b 160 (l (o (q (a (k 63) jVk)) (q (a FVF jVL)))) (l (o (q (a (k 188) jVw)) (q (a (k (-189)) jVd))))) (b 162 (l (o (q (a (k (-127)) jVP)) (q (a (k 126) (v 3))))) (l (o (q (a (k 31) jVp)) (q (a EfC jVf))))))) (b 167 (b 165 (b 164 (l (o (q (a (k 65) jVk)) (q (a (k (-66)) jVL)))) (l (o (q (a (k 65) ASO)) (q (a (k (-66)) AO1))))) (b 166 (l (o (q (a (k 98) ARI)) (q (a (k (-99)) AL2)))) (l (o (q (a (k 132) jVs)) (q (a (k (-133)) jVV)))))) (b 169 (b 168 (l (o (q (a (k 30) ASD)) (q (a D75 AOm)))) (l (o (q (a (a C12 jVg) AOm)) (q (a (a (k 23) jVT) ASD))))) (b 170 (l (o (q (a (k 69) jVk)) (q (a (k (-70)) jVL)))) (b 171 (l (o (q (a (k 68) jVe)) (q (a (k (-69)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a DtA (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 34) jVe) sC) kH) WI) jVM) jVx) jVU) jV0)))))))))) (b 189 (b 180 (b 176 (b 174 (b 173 (l Mfj) (l (o (q (a (k 73) jVk)) (q (a (k (-74)) jVL))))) (b 175 (l (o (q (a (k 72) jVe)) (q (a (k (-73)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-37)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 36) jVe) sC) kH) WI) jVM) jVx) jVU) jV0)))))) (b 178 (b 177 (l (o (q (a (k 75) jVk)) (q (a (k (-76)) jVL)))) (l (o (q (a (k 74) jVe)) (q (a (k (-75)) (v 1)))))) (b 179 (l (o (q (a (a (a (a (a (a (a (a Eec (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 37) jVe) sC) kH) WI) jVM) jVx) jVU) jV0)))) (l (o (q (a CA1 jVl)) (q (a CZc jVS))))))) (b 184 (b 182 (b 181 (l (o (q (a Eej jVb)) (q (a DgA jVO)))) (l (o (q (a (k 32) ZA)) (q (a DTb YL))))) (b 183 (l MlX) (l (o (q (a CA1 jVo)) (q (a CZc jVM)))))) (b 186 (b 185 (l F5Y) (l (o (q (a (k 17) jVr)) (q (a CtT jVc))))) (b 187 (l H1b) (b 188 (l H1n) (l (o (q (a (k 124) Zx)) (q (a (k (-125)) (v 5)))))))))) (b 198 (b 193 (b 191 (b 190 (l (o (q (a (k 92) ARI)) (q (a (k (-93)) AL2)))) (l (o (q (a (k 62) ZA)) (q (a (k (-63)) YL))))) (b 192 (l (o (q (a B27 jVl)) (q (a CfU jVS)))) (l (o (q (a (k 133) jVz)) (q (a (k (-134)) jVu)))))) (b 195 (b 194 (l (o (q (a FUV sC)) (q (a (k 33) (v 2))))) (l (o (q (a (k 25) jVr)) (q (a DTp jVc))))) (b 196 (l (o (q (a (k 145) jVs)) (q (a (k (-146)) jVV)))) (b 197 (l Met) (l (o (q (a (k 74) ZA)) (q (a (k (-75)) YL)))))))) (b 202 (b 200 (b 199 (l (o (q (a (k 78) ZA)) (q (a (k (-79)) YL)))) (l (o (q (a (k 78) jVe)) (q (a (k (-79)) (v 1)))))) (b 201 (l (o (q (a (k 39) jVR)) (q (a (k (-40)) jVU)))) (l (o MeD MeE)))) (b 204 (b 203 (l (o (q (a (a BqD jVT) AOu)) (q (a (a (k 9) jVg) AUz)))) (l (o (q (a (k 84) ZA)) (q (a (k (-85)) YL))))) (b 205 (l (o (q (a (k (-84)) jVy)) (q (a (k 83) jVa)))) (b 206 (l (o (q (a (k 41) jVb)) (q (a DtC jVO)))) (l (o (q (a (k 86) ZA)) (q (a (k (-87)) YL))))))))))) (b 241 (b 224 (b 215 (b 211 (b 209 (b 208 (l (o (q (a (k 258) jVm)) (q (a (k (-259)) jVX)))) (l (o (q (a (k (-174)) jVP)) (q (a (k 173) (v 3)))))) (b 210 (l (o (q (a (k 43) jVp)) (q (a FUQ jVf)))) (l (o (q (a (a B62 jVT) AOu)) (q (a (a B61 jVg) AUz)))))) (b 213 (b 212 (l (o (q (a (k 92) ZA)) (q (a (k (-93)) YL)))) (l (o (q (a (k 92) kH)) (q (a (k (-93)) (v 7)))))) (b 214 (l (o (q (a (k 44) ASD)) (q (a (k (-45)) AOm)))) (l (o (q (a (k 278) jVw)) (q (a (k (-279)) jVd))))))) (b 219 (b 217 (b 216 (l (o (q (a (k 94) ASO)) (q (a (k (-95)) AO1)))) (l (o (q (a (k 94) ZA)) (q (a (k (-95)) YL))))) (b 218 (l (o (q (a (k 95) jVk)) (q (a (k (-96)) jVL)))) (l (o (q (a (k 47) jVo)) (q (a (k (-48)) jVM)))))) (b 221 (b 220 (l (o (q (a C12 jVS)) (q (a (k 23) jVl)))) (l (o (q (a (k 98) ZA)) (q (a (k (-99)) YL))))) (b 222 (l (o (q (a (k 49) jVi)) (q (a E0M jVh)))) (b 223 (l Mdq) (l (o (q (a (k 102) ZA)) (q (a (k (-103)) YL))))))))) (b 232 (b 228 (b 226 (b 225 (l (o (q (a (k 102) jVe)) (q (a (k (-103)) (v 1))))) (l (o (q (a (k 51) jVR)) (q (a (k (-52)) jVU))))) (b 227 (l (o (q (a (a CZb jVT) AOu)) (q (a (a CJR jVg) AUz)))) (l (o (q (a (k 26) jVl)) (q (a DJE jVS)))))) (b 230 (b 229 (l (o (q (a (k 110) ZA)) (q (a (k (-111)) YL)))) (l (o (q (a (k 110) kH)) (q (a (k (-111)) (v 7)))))) (b 231 (l (o (q (a (k 54) jVb)) (q (a (k (-55)) jVO)))) (l (o (q (a (k 225) jVs)) (q (a (k (-226)) jVV))))))) (b 236 (b 234 (b 233 (l (o (q (a (a (a E0a (v 6)) jVl) jVO)) (q (a (a (a (k 27) jVQ) jVS) jVb)))) (l (o (q (a (k 114) ZA)) (q (a (k (-115)) YL))))) (b 235 (l (o (q (a (k (-114)) jVy)) (q (a (k 113) jVa)))) (l (o (q (a (k (-58)) sC)) (q (a (k 57) (v 2))))))) (b 238 (b 237 (l Mdr) (l (o (q (a (k 118) ZA)) (q (a (k (-119)) YL))))) (b 239 (l (o (q (a (k 354) jVm)) (q (a (k (-355)) jVX)))) (b 240 (l (o (q (a (k 59) jVp)) (q (a (k (-60)) jVf)))) (l (o (q (a (a B60 jVT) AOu)) (q (a (a Bks jVg) AUz)))))))))) (b 258 (b 249 (b 245 (b 243 (b 242 (l Mds) (l (o (q (a (k 126) ZA)) (q (a (k (-127)) YL))))) (b 244 (l (o (q (a (k 378) jVw)) (q (a (k (-379)) jVd)))) (l (o (q (a (k (-254)) jVP)) (q (a (k 253) (v 3))))))) (b 247 (b 246 (l (o (q (a (k 190) ARI)) (q (a (k (-191)) AL2)))) (l (o (q (a (k 254) jVz)) (q (a (k (-255)) jVu))))) (b 248 (l (o (q (a (k 128) ASO)) (q (a (k (-129)) AO1)))) (l (o (q (a (k 257) Zx)) (q (a (k (-258)) (v 5)))))))) (b 253 (b 251 (b 250 (l (o (q (a (k 128) ZA)) (q (a (k (-129)) YL)))) (l (o (q (a (k 62) ASD)) (q (a (k (-63)) AOm))))) (b 252 (l (o (q (a (k 64) jVo)) (q (a (k (-65)) jVM)))) (l (o (q (a (k 130) ZA)) (q (a (k (-131)) YL)))))) (b 255 (b 254 (l (o (q (a (k 130) jVe)) (q (a (k (-131)) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (k (-66)) (v 1)) (v 2)) (v 7)) (v 8)) jVo) jVW) jVR) jV4)) (q (a (a (a (a (a (a (a (a (k 65) jVe) sC) kH) WI) jVM) jVx) jVU) jV0))))) (b 256 (l (o (q (a (k 32) jVl)) (q (a DTb jVS)))) (b 257 (l (o (q (a (k 134) ZA)) (q (a (k (-135)) YL)))) (l (o (q (a (a (a (a (a (a (a GzJ (v 2)) (v 8)) (v 9)) YL) tZ) jVR) jV4)) (q (a (a (a (a (a (a (a FUa sC) WI) Yc) ZA) rI) jVU) jV0))))))))) (b 267 (b 262 (b 260 (b 259 DTk BXt) (b 261 DTc JYs)) (b 264 (b 263 (l H0p) (l (o (q (a (k 27) jVr)) (q (a E0a jVc))))) (b 265 JXg (b 266 (l (o (q (a (k 32) jVr)) (q (a DTb jVc)))) (l MeX))))) (b 271 (b 269 (b 268 (l Mf5) (l (o (q (a (k 31) jVr)) (q (a EfC jVc))))) (b 270 (l (o (q (a CJS jVn)) (q (a CfV jVZ)))) (l (o (q (a (k 34) jVr)) (q (a DtA jVc)))))) (b 273 (b 272 (l (o (q (a (a (a (a CA0 jVl) jVR) jVf) AOu)) (q (a (a (a (a jVN jVS) jVU) jVp) AUz)))) Cfd) (b 274 Dsx (b 275 (l H4Y) (l (o (q (a (a (a (a (v 9) jVq) jVr) jVZ) jV4)) (q (a (a (a (a Bzd vW) jVc) jVn) jV0)))))))))))))
private theorem Rt {c:Context} (h:known c (follow K2.get 60 false)):False:=
 Gap74.udp (d 63 (d 14 (d 7 (d 51 (uL 0x324e) (d 13 Jd (jU 9638549 0x624101ac4223e00ac3c14987820a44883c04126b1bad0f1088dae6b37))) (jU 9443862 0x7510000da750464f50dbdc5ea5ea29bf50a5099eb69b4ec7504664785c669969b699)) (uDr 0x27aa9c26c8c5baae3e8c99a186db6d2af939c26c86fb)) (d 61 Je (jU 12915222 (KB kY 193 0x413f0b2d08886a1e02a0676ed1d6a003)))) h (by decide+kernel)
private theorem SS {c:Context} (h:known c (follow (follow (follow K2.get 60 true) 63 false) 84 false)):False:=
 Gap74.udp Jf h (by decide+kernel)
private theorem SW {c:Context} (h:known c (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 false)):False:=
 Gap74.udp (d 78 (d 61 (jU 3183254 0x2c30132aa720a428414fcc4ce4264b) (jU 12587544 0xac7402c36f6b1d75633c49d53bb85469b0d3669b48545638ac52151ffdf53b9789b0a64298044ab1db563808ff)) (d 61 (jU 10752536 0x25f8ded0110e52f91a044f801db512c41e237907b0a112d1a61432b7f6d6dbb8d0223e5d0bbf) (uKq 0xbc5e65747c53d36709dd137e78560002514113d4b))) h (by decide+kernel)
private theorem Sm {c:Context} (h:known c (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 false)):False:=
 Gap74.udp (d 14 (d 13 Jd (d 51 (uL 0x324e) (uMy 0x62410199c12111e98f00563d53608291220f01049acdd6ee7248447a69735b7))) (uEx 0x27a97c608fe88c5b9b6e8c99a186db6d2afa7d608fe886fb)) h (by decide+kernel)
private theorem Sn {c:Context} (h:known c (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 false)):False:=
 Gap74.udp (jU 15077912 0x3ad792e9d00d168265d3a70250ccbd4a1606f3c3b50cfc8666ccc78728673666326cfb037981bcf81e219c99c08f4ba71d5bf) h (by decide+kernel)
private theorem Sq {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 false)):False:=
 Gap74.udp (d 4 (uQB 0x2f17995e7a7aa6a769fae0900024da7adc93) (d 10 (uEK 0x1785d315e7d1a3c28b506bd62c69500245214fac40a84) (uEJ 0xbc5e6579e9a78a59703d75d966aa01051369e9b2097081))) h (by decide+kernel)
private theorem Su {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 false)):False:=
 Gap74.udp (uBO 0xc06221692142313b27424028293d24) h (by decide+kernel)
private theorem Sz {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 false)):False:=
 Gap74.udp (d 10 (uF2 0x2f17995e7a69e2965c27659aa804944ca7a4d74825c13) (uEJ 0xbc5e6579e9a78a59709d966aa01051369e935d2097081)) h (by decide+kernel)
private theorem T2 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 false)):False:=
 Gap74.udp (jU 5247511 0x176f1db9eb4d62d7cb4b2e16ef565002144912069d7b813) h (by decide+kernel)
private theorem Rv {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 false)):False:=
 Gap74.udp (uAz 0x911708e4e) h (by decide+kernel)
private theorem S0 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 false)):False:=
 Gap74.udp (uA4 0x7857b3053428a6d4bc9c997cfa1227a3a18dd9e4b6cbf1a4a4047d1d16c92f7) h (by decide+kernel)
private theorem S3 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 false)):False:=
 Gap74.udp (uA 0xbb4c4f) h (by decide+kernel)
private def kB:=XO d (fun i=>[Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,JAc,JAd,JAe,JAa,JAb,JAf,JAg,JAh,JAi,JAj,JAk].getD i Jg) (fun i=>[(uRh),(uLX),(uFC),(uOf),(uEL),(uB),(uDq),(uO5),((fun t=>jU (t%268435456) (t>>>28))),(uVt),(uKF),(uDg),(uI7),(s 7 8 3),(uFS),(uC6),(uQX),(s 4 8 28),(uH2),(uG),(uEj),(uEF),(uJA),(uMM),(uAR),(uBe),(uK),(uZJ),(uKc),(uDM),(uLb),(uAc),(uE),(uPY),(uBy),(uAl),(uEy),(uBj),(uYg),(uD8),(uKM),(uD7),(uId),(uKO),(uAB),(uEx),(uER),(uVi),(s 6 9 16),(uEm),(uQD),(uLh),(s 8 11 4),(uZB),(s 8 9 3),(uPk),(uaC),(uQw),(s 8 10 8),(uFL),(s 8 10 6),(s 8 11 6),(uBl),(uZK),(uNt),(uDe),(uOg),(uXG),(uCo),(uCO),(uGz),(s 8 11 5),(s 8 10 4),(uPB),(uIS),(uFz),(uBD),(uMW),(uSf),(uYx)].getD i (uRh)) (uRh) 9 7 7
private theorem S5 {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 false) 85 true) 86 true) 87 true) 88 true)):False:=
 Gap74.udp (d 89 (d 90 (d 91 (uRh 0x67e0cfc190197867e43855233f134f3988083ad9d19933083360d8e90c0326300c899319f5351c1a38c4) (d 92 (d 93 (uLX 0x31c7c6e667a1fc840a2278b86466431a407ce62929910e077f6f924663d513e3cd3e8e94) (d 94 Jg (d 95 (uFC 0x9e2be27e3e535879087461e72287a5908f6872434875036bb47e47a4a2521f3268729f48f8e94) (d 44 (uOf 0x4f83c6947dc412dc6316da936c4d26c863d9ba4a73a48e024985dd2336d294738c90) (d 96 (d 97 (kB 0x1888ec6679a0ff85ac860e896b399fd80d98b523a4e68614336db36ce5ae665980b52c936de2407e6360588930f851d4451d1b318316602b340ddf51304f53785a1b99080a31aa0385e23a63dd38b922cf2e99b23a888bc2bd64d83d3ce72be38aff01904e07) (d 100 (jU 7379484 0x9740ecdc4ab48c49e23a9084493a09df14702601300790f29f2611bbe4) (d 10 (d 101 (d 102 (uVt 0x6f1c53bb47550955a3641fe085e2476800f232ee5d7c8c24b) (d 103 Jh (d 104 (uKF 0xdc1bfac43c64bd141a497b89f501073c4bb698c79c9b19fcf20f0e3c83be39325e9e2a3025d320f1e0f4638) (d 105 (uDg 0x63469a629061402042673262404820) (d 106 (uI7 0x708a0b74337b915196e821725bcf18cd0e2d389b04046333f32190d66ccb78ed279b7) (d 107 (jU 5347869 0x1b8e146f2bee3c9bbd38f4725786247983f22b95d12c993a72e0d0a3e4) (d 108 (jU 10557980 0x5ff8f9ec375deb9c42787ae4fb93d741385fe9f383d70f5a1eac41b5fe4f9840f9a5fe8315ebc3eecf5c5ff1c4) (d 109 (d 7 (s 7 8 3 0x81e387) (d 110 (d 111 (uFS 0x17bcd39f2d225a2f439224d29160349f9648ea59fa123d0) (d 112 (uC6 0x587f0bff2f450973fa49fa27c9919c649daf1e959c923246011e04cfd313e7db813) (d 113 Ji (d 114 (uB 0x42118dc) (d 115 Jj (d 116 Jk (d 117 Jl (d 118 (uQX (KB iZ 272 0xefe0d)) (d 119 (s 4 8 28 0x60808f36d12824212114503062601132131025613132605b2810436d) (d 120 (uB 0x405b899) (d 121 (jU 7346844 0x2f2fe0fa165ccd9e8c99e4094f1480c5aa4e8d94e90a2eaed4a90d40c0658c93e0169dbc64) (d 122 (uH2 0xfb1b1fbbf73c66a34fca94fa699c9a1c807f3c9c9ce93269f73848739e8729020f10d26929f8e76e213) (d 123 (d 124 (d 125 (d 126 (d 127 (uG 0x100411cca6b3) (d 128 Jm (d 129 Jn (d 130 Jo (d 131 (d 132 Jp (d 133 Jq (kB 0x10c43910449142006f0cc020cf45a0f7734756747a79c2f5f4f3748e70a38a241712073fc14651ac08e5c3cdd3d1dd311dd0188687c4e11d18469007826c070bd1c47920489244992a942549625c9ee09eeb9eb47cb748be25f26b53b9c49dc9eb24ed3d813b475c93b4625c8da4181626a9aa77472772e14335322d08e982649a26c9c2749e2453e5014246a88a3290a5298a72a0400ed1980419ea92a8ab225585695c5790ab02c4b2205665a1dfefcef8ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd49bea5028e6c605511c7edd642af36a1391c322425114569a1048908243564c4c96145f8a3d401b59bc1406c704711cfa3c1f975ca57bba92791d44511215d36028424555cba4d4b885f4470335cde0a236382208e79741e37bbae657bbb72791e9189212bb10a451aae5d8b884bf11c0386d2e6f0509b1c110473a97c70ebb92bf88e48af223c48f25e90127e187e4d5b267d12004c2711da111c2030cd8e88e239c45c3f59cf11e319fb6879b49177f4fcdf12ca3e6127787c9917c9c215211ec7b28423e62045b893f11df4844789020c6c806211d98c499b9e7b57b6473c8fa63d95a2dc24594b39dc2d96d4c4dc47521bc1446c684111d640cbc193374257ea0432cc5848d2328a86e9a4020879d35b4c4fa042e71a645c93d402a05540542c869a691d7337aa102806c6c6811dc3152d1e9b23cde9f58cb1a9e5b93903564e69b2c9d3863264c94c9a191f0a6f3c83ca9b2b9391d93379e502806c605e11fc1f2f5ca57bbb92791d44511219d76028424559cba5d53898f888e06739bc1446c744411cda6932985c2fdbe684d2ab528d02091d349b1080a12083fa38715074a0a69288e9288e901466c7c4611e0027cc72cc0a31cba592a9f0c031e7fbf0e8fe4c2a3526418c0a53f568485f8c04ba5d0d012c30a064413b05028261190e4c8320525b9449a4922cee277e7f948e5d6cf3a47392f3327724ee41002c49dcf29ce988993b89d39d34e24e04f1b3a33aaf21e66f2679d09d37bca0c8579047b005abc8262888248424280524c40b25a1014e391a8c45a5f))) (uK 0x807c44585650)))))) JAI) JAJ) (d 125 (d 126 (d 127 (uAR 0x80c80318b3) (d 128 Jm (d 129 Jn (kB 0x41106807c44585650030d74210a4310e44112450801bc3300833d18469007826c070bd1c47920489244992a9425497083cab67c323cdf68a5d4ad710255c618ab6026acb68ab2986a9b02c048a02932895c8ead0091ca20a07ba60992689b2709d278914f9405091aa228ca429ca81003b46601067aa4aa2ac895615a5715e42ac0b12c8815996877fc7ca239df33ab628f29abbf214349e53ee64f5d732372313b0b9f558ab55214cd4b1df53a940a39b18154477edd60e02af36a1391c322425114569a1048908243564c4c96145f891d006d66f0501b1c120473ea20f163d732bdfd493c8f48c6915d36042c8d572d9352e22fc4700ed7378284d8e084239e4783efeb94af77524f23a88a2242ba6c050848aab9749a9710be88e066b9bc1446c704411cea29e0470f03abfb0895f23c3a04e4a11388846e4a72805899e12371a0442b33b199cad82789018eda104463a2b88e71161f59ce23c467eb439b122dfa7cde2528f302770f4791c84901e8303a5008f370456a4f88ef4808f740729b20168479ea4f4dc26776af5a91d148e150e40090e7764864fb5821c21a10b8455a81c05ad2a03824154391c866f2a40901b1a178473e0fcbd79caf77b993e47d31c541667aee14481d6797605876a78166433311d01ee791e40611b1f13c47369a4ca613c2fedf5a19b2b5b4b1b03054766c9b894513040fec740434ac1d960b344b11d52c47640621b1f138478009f31cb3028c72e964aaf83f3d7f7c4b8fd31552cc6590c414653dbd2388141de51269248ac7f18ffcf92568e937b3fae5f305d9bde4b0f20080922587924ade3e6370dee27af8b0c8890decda6263dbd71f5c6f72bdc3050305de0a67dec2c337e0a83e1ce41dc6f3fe8d4a71a446b3691be09b3071de3cbf604970519b140c44728f3b957a3ad3cbaf4e79293ca30c98e263fe2894570a4b0e6d391da723b40f4df1c8d5422d14894425f)))) JAI) JAJ)) (kB 0xfc4c9fc83083819d53a962801c7fa10b42c4fad8663638f78edc7ac9ac5ad4e2d1cb869c68d6ab286cc99ba35cb05012980f04756aa54a0d)))))))))))))) (uE 0x80437c6447))) (uFC 0x9e49f9d7e7e8f0f210e8c3ce450f4b23e687243487503bbbfb7c927d587cc9a1e7d89e52730))))))))) JAP) (kB 0xcc338de388e6328c74b715313915b03108b4b71072b716715b6d932d45b2163e8ef65b64860d296dd19ccb536458c18d461029006705c11e24862424df14204d48990a444ccd188c6bd450669108c9d7566bca214446bd0933aa44e4d36686bd2714e625028e06786011c7879e5153f975f25b54c720a13a298e534498d3c3aec35bf11289614e28879df4b7c96fd2d3894d704c789a34e24c7adc2dd4b506847c6ee64fe1da7cbd917aa4f90508d149f2d2249f7503cdb74571c12796e1ff9b7990b80d907aa4fc69124f249f3cc89c49cc5d06545f1befe54f5d7c96d498e414274498e5340c6fbb0cb7e11364f0e4dde8c6e110d9df45be45bf4b4e2535c098f1348dde04c7adc2dd4b5031068787311c44cc5bbdfa33ce149dabd910597646c22a73c4eb9f012d0953982dd9379f93ad134c9d693a0c547eca5844b765d884eb44f1279a7506b43d720d)))) (kB 0xcc338de370c6129fd489c38a96c4195b1662b5b61942342b40c0973e8dec6d8cf6d1989815a9b1bc24e68604d11ce2398e83a8f03e9826c1f865028787fd5a7f4effffd501e3c49c9f22b62f105b958bc5dfe2b176a2492887858b89ae4962e422e12d3ad124688634432a2491f20eeb4968d0b1795a7d562e0b4f0787f54491f9187c8d4f9081ed34444e88eb58e174cfc3ff3ad9947c7273226b52f3b082a532e5d3a9d8b8b6fa1eb80711c5f7060921e120473f90639168277e1f86361f892d455b3a43b2cef1080498d8473a3dd1fe9c0f3ad3a66c01d88c0e9de1856d840a42316154477f871ecf926f7364891f48e71471d98d194691cd620e076711a4ad8e8fd46078ca11f40611b1e1344719e6cfd9ced3ea633a47b71072b716715b6d935b12d25b2163b4ef65b648604c45296dc8eb62ce5b2471841595f4210c3281431d94c4e48c422d2dc41cadc59c56db64d6c4b496c858fa3bd96d921834a5b746735b4d916306351840a4019b164475aa1cb41c8b1ccc68178629061402042673260424820080a756a85d2c1bb5eed964708f903cb091a7c69720216b5025f7e03e04e9bc3555ce454a604fc3ba9f24cf247fc422fc6117c4909ccd76f88a4f918420632cd7c6bb3fe909be86bb7894a7a97b43ce9bd4caf6e20e56e2ce2b6db26b625a4b642c7d1decb6c90c0988a52dba339ada6c91c6104d51c4728fedf38d3238bbc4196f18e2dc48a7736e2249b91621016bbeeddc8a01c018211778a366e9dc8e510544fc2a2e2f4ef32ad2313cb99882741fda1720991f2615a91c816a6e0a1f98554e56911a688fa467c214247e8ef1ea0d2d23a660d4206297ee73be911a689b48df0840b3071de3cff48e99832b854938bcbfc3af9954fd0993f311f8a6074584ca781f2127f29c14cc2473f911f23f247a0384d4e89423af40bfab9e0ba7d22545ad0498623007faa74350e0a335221588e37)))))) (d 94 (uAB 0x812355584266213d) (d 93 (uEx 0x9c6537938ea784e69391579929a03ea75e5c259a5fa36dc93) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 (uER 0x13df77598f7268e528e93706d2550aaa400f54f6ac0932a5d1bea21b893) (d 10 (d 101 (d 110 (d 113 Ji (d 115 Jj (d 116 Jk (d 117 Jl (d 126 (d 44 (uVi 0x5f1dcd067847fcd1565246450ad1c906184e551a7270b4f94719142945054b4) (d 127 JAL (d 131 (d 114 (d 181 (jU 5315354 0x1b1efc9f72921a5e8f37b5d1e705ca4b92d2ea1bd1c10104bc8eb9bc4) (d 133 (s 6 9 16 0x57a4918868d30a20c14010104c7281059840) (d 134 (jU 4266772 0x10137595d6917bd30842c52c81bc1c0415e47c97) (d 135 Js (d 180 JAV (d 124 (jU 5315356 0xfefcf77ae4b482f2f4793de3960b94d648e5122ba6704c00988791f1bc4) (d 137 (d 138 (uEm 0x2008057021490) (d 182 (jU 4264723 0x6bb5d1bcad72570209ac827954400fd65eb238c43) (jU 7508763 0x395fab2aae1db83d1c4f5e4b5dc3fa56a21c547b642ba02588a2b476211cadddb84c27a4b))) (d 182 (jU 10724122 0x33acf9a5bfbb1818eed11310a2226464110c89cb082f04b0a204c8118e6c9a27160160244f844e22089b8a27d) (d 183 (jU 5317527 0x2e0fc3f2f33164fcb42c6261c25869840e016c2f2418089400) (d 184 (uQD 0x370dd1fc47d22359b48df0840b3071de3c3fd07ec1097) (d 141 (d 142 Jv (d 143 (uLh 0x8046da6d322304d04a3108cc0c6122290061311009020) (d 185 (jU 4266769 0x1f4fbd3d6595d6915a5a3c12644013d14c7897) (d 147 (d 186 JAW (d 187 (d 152 (jU 7512855 0x6787d852c83e6c2994eac1011818996c96250a2228f04d6c4a12896f11ef215bd) (jU 10720031 0x41f33a1ddbcbef1994f3f2fead2052d2642683c3ffa53e16258df0fc9b0ffe4a788c14fbfa1647be0b2ae7fa2e0b84c583c58)) (d 156 (s 8 11 4 0x43d21482910) (d 157 JAX (d 123 (d 188 (jU 10722073 0x9a7bb3ffbe4b334cadce9e41025b3d3dba78b01c49be4b5ce7274e33890349857be2b02f8afd3f67174e97) (d 189 (uZB 0x1e0b1f9fc74afd9fba1e934d240d191e96015c71cb046fc5fc6f) (d 190 (jU 11803551 0x413856f11d37e77213d9a8827579c828738c19a08cda888a138412ff1412a024d0617a426484c889088104c20990624df9048442b904c) (d 158 (d 7 (s 8 9 3 0x47f2d07) (d 162 (uPk 0x26f7bf8ce8713c60281b11c4330) (d 191 (jU 4236050 0xf73e32bf93f3a7f24314b5441c159ec1947) (d 168 (d 192 (jU 12886812 0x9a5ff3eb3cce8f1b1e6646fd16fc43e22df9dbccae32f382de11e8ade24c0f55e6ae317985e625719098826216fe2de22f18ab8e04c4) (d 193 (d 194 (jU 6431641 0x2783bcbf07d7e79afa296f979245635e6fc24d204129bc3e52028c8cbe6d444) (d 171 (d 172 (jU 3154834 0x30317cb5aa4469b2248d8210448591ff6112f) (d 195 (jU 8561559 0x305bd9f37fa6a5267c400418e7cd9e8e031426367899c99e593ccd303979f867899ca6d) (d 196 (jU 7480089 0xdf08739d3f0f74593f4fa73384dc444de366f09b93880966b037db789a09c3436d) (d 197 (uaC 0x1b86fdef3468b406e47e25e4e12f9b0e85c161231f210bca6130e8b40c466782dac4) (d 176 (uQw 0x675399fde527e8657b79001ccdbdadce4d5b16e4be96eaa4c030ed8af75b791d6e8a830188fb0) (d 178 (d 179 (jU 3154835 0x10133c36aa4469b4408c821048858357a112f) (d 198 (jU 6398872 0x2e4befcdf663e345405d17970af92e343c05c49a84b0b0d150222697d44) (d 199 (jU 2108302 0x81a7f5899d1302801862204600) (d 200 (jU 7445405 0x1dc1381323fa0f619c5c8f2f5c47df125c05dbf8e9c9906170c0fdf204d47cb6e443bb0) (d 201 JAY (d 202 (d 203 (jU 6364057 0x307e07eaedca4868bd0f2bd97a5ca45c8b45d465c4f4901045e23971bc4) (d 204 (d 205 (jU 8528791 0x5d8104345bd9f07c564fed521040cd0a2ba660e0232651227994598e679d0945482cc0) (d 206 (jU 5348245 0x2e2fcfdb3e69505e5eb85f5cd1e65004f62c69504886fa4) (d 207 (jU 4201367 0x2177f920c65a336d62852494aa51bc9115050ad88ea4790) (d 208 (d 209 (jU 3183502 0x385de19c870262409c668318837) (kB 0xd24006a96ac2130d381eefb4cd4354d635cd8364da36c400df236043eedc374de37ce0384e21001ca5ab3ad381ac7b8ce4394e639ce810054ba0e204ca489022f7ba4ea61a2bce53d2f479bdaf170b92d2e4b4ba81bcb2b82c072de11d70bf88680288e0d08423bad0031a81c569220e07bceec3b4ee3bcf04007996ac2130d381eefbc4f23ccf440603ce16635e8982148a109060493111f02a0a018120985c23bd4f63dcf83e4fa3ecfc3f4fe3856ff5592c27f3064018520483223bfd00386e17e67d98f8d1501745e5c2be4b8d0f017126a12c2c34540889a5f51018690604011d0131e1b552234da204641082442c1abd084bc0c0904c2c11c40c4fd626744c0a006188811800080b0382211f70df2be68d1681ba2f270af9b0e85c161463e421794c261d168188c45efe0b6b10188906c4911c70d0dfa74e2411128103011488118000c2b0402611cbe0be27f9c7db8b62723fe251db331c0e798900420c6a9c2c09e6cee9375801888e5c4511c51a98f3c2b7ae37b5e2e1734973497481be8ae28034b78475c1f90281014670644111f20cd31db99326e5207900054cc0f681e7603fa69920739c903a9a43015e98f60a68cd60784740e25c28e70605811c4020ff3233e944f050c001094e400ab40c2b03c2711c8f8bfc0f3783c2233a7324057ce90103f932b1912687f3903248223245a426173a9c29ca8f88f86529bc3241115d1f02406e706611f81607ef37cc088a006a28d081c7210614090000c2b04c2d11c42c9f920c65a336d62852494aa50de488a8202cad847511e4010070603911cdc37e2fcd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b101c8906c4b11f07a6eb5778aeb48adeb2421641a2fde23c25c1046e402c11ca03dfbc6c4d7a226503a162c918f22b40c08e3c2711c858ef2418cb466dac50a492954a1bc9115050ad847511e40100705c3711cc0fc378682890624259212e60a141060870a040a240106009a10144906c3b11f4dc1a6db7cdd07ef6f2e46a1da9b840402e974c1268d1805db25cb319874c20c884c45db1b906e425dbc69b14da57fc576f42d28e686b11ec2fc1776ae54942d2faf5b4b05e547ca5ab2404f717151b05024245e2dc9018870684411d8019e1ff914a219c2001a5d0099f191cc69b533420ab0342f11e0065a0342901486084481475d03c7ecdc2110a810300948811800080ae3c2311c6e1bff7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471c603f0b57dea5890563c5848102c203577a248104ae402c11cd81bebc11f2c90967120437c2082842409e72cb884bc1448e4c3311e0767d626744c0a006188811800080ae382111c6e1bfe3cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d705a8f5cef0cda592589021a34308481072d66fc1048e482f11c67833e9e513f4315ede4007336f6b739356c5b92fa5baa9300c3b615eeb6f267cb7454180c23ec020a6e685611c6e1bfd7cd1a2d01b91f8979384be6c3a1705848c7c842f2984c3a2d031199e0b6b104471d4124fb3bc36aa455220464c8a212041ad467c0c08e482c11f3819f2f944fe8756f1000e636f35b8e46ad45b897c96e551300616daae5b7c2dc8a418068d8020a8e645311f06f1e7248834bd71bdaf170b9a4b9a4ba41be8ae28034b788eb8de101466e643f11dbab032059d7d728e4b4208ad1ac6dc6b0564f2cf736e22d36a161361dda10647282008ed8cb1db2bf88fa4468b652a37c2102cc1c778f0ff423a12e0a337281b88e81c1f66e108854081804a4408c00040571e1188e607f03f57b71448322f21e2bccba971445c459172865e512008117c17d080c247322188e5f)) (jU 3154833 0x406e79c2ccd7a260881a02e84892463c0ad))))) (jU 5315482 0xc36cf394f4bd1e6f6bc5c2e4b4b92d2ea0de595c160396f11d717f10d0))) (uEm 0x201330b5675a7))))))) JAd)))))) JAe)) (jU 11838231 0xd610b517fadacf2b1cf66851637f34d0840c2d08da0a680b081680a543541ad47800d2c4d0a1a0740304039))) (jU 7510804 0x29d6edf675357dc7fb8c48a3116f1fa0d7c20442b311b5db8dcbf582097))))) (jU 10722076 0x19cffce8b9939d9fd7e903c810276607932281e0303b25f9207240d2075006f7e20c1f81939ab03c8e81cbf9c4c9b30))))) JAc))))) (uZK 0x3f2fbe0f49fa3fdeea5147c9f34189e881a0ac117cc5748511022380))))) (jU 4268820 0x7d5ef6bd69fad3f48b190aa10380b609ab0418481400)))))))))))) JAc) JAc))) (d 257 (d 44 (jU 5317661 0x1b17ef87fc63d0044c9870a44c909608b0a29300042241304003468445d04) JAa) JAb)))))) (uNt 0x3e2ffe71eba67c93d4e4cb23972dc666f92cca3f267a69ce7f1a7)) JAP) (uDe 0x14131081898240e0d88c0609898262610f4c2c03004c6b88639048614)))))))))) (kB 0x1785d1906619c6f1c46e3d4ca0519fc67e3302ff13790a0e453799a24ded60ee64dccd226e931cc77ddbb91939aa9be4d326f3b8e70cea65028e06705c11d6a731d075404761e07d37f7eea3c6f2f03446ec528d9369c9c7e95dc46d2e91b9d13dd374fd2d38df9bc27098dc9c50f46e5849c94d0b0239f9f82f1c17c3c0f0fe771983ea88a222d29d3b008941a0aa72749d582d3a688238182349c23e80c238422908e6c1c8b414799d6f83faaa2637af72dad1e40069147dc715a69ec8e31ca3a9608813d476b4049ad447cdb68e1bd6a049cdcd0b823be677b6eb2fcda90f4322425114669a105890c203664c4c86144707228e42d006e6238e0280dd009c23d8ef433dce115f53470d49268884bd051820180e090542393e1ccfb0c8d572d90916ce46ccb746316200d8967d16b7381c12dd9cb7327645bb788913a02dc4c80e17d8e2ba709fc3fa6654622f768822da33c5b09346cd4d06c3309b18a1120cfb6cca614c49ca283238a9b411db236611e2a049ce0f8d0238b0ed78bc5f98f8567a2f8ba7c325c6b959c81c8ace498e13d446b0265f21383013f6a8cf64f32a2316a32fc867e98d64990615ed479100c49c1a1c0470a8441a095eb2572c5360d28081423fcbf5630aea2e10ddad9a86f51fe6811198ff243651fd10da33514d1fca3fa47f0af551cd96c817f421b63fc23a3fca47ce4f9d96cc0b19c1d1d0472d8fa37fedc7eadf3f94bf74fad2ec82cef2ebd19bb35d8dcc1a2cd11225fa3f37c13062129d11c473296bf83e5c5f9dc644727c8f43d288a212369d3b008941a089969c9d27565a6890fa0669c23e80c238422808e53e8be728e3c0a3f5bc4196f18e2dc48a32edb8dd26e6484405aed97c8c9f01c018491378a366e8cb8477c8127383a2f08e2c3b5b45e581e1e94451112b2042110474b812304e5411c0c70413d30010470703c11e755d4c33d3fc59fab71072b716715b2673d935b12d25b2163e8ef65b648604c45296dd1d6d3651c6105287e96f3c11ec928fadc412dc6316ca33a4db1349b218f66e96a48e0241316177476d29473904885c023d)) (d 94 Jg (d 93 (kB 0x1940a33f8cf826f0bf94de93790a0e453799a24dd4d2ac1dcc9b99a44dd26398efbb77232735537c726f3b8e70cea649988bb27ad4fa37ef974fa2cdc5e8dc2f01a46d22a8d88ab4c2727d5762350bc8d8749cba9753ead31be6cc29858da346cb090129c174472e192162087ee75cd5bc3f7972570204d6409e551001fac5eb11c2582089c986423b63fb6c78bce0a22b1f4127208472e1e712e062924a6488288dcc06a239c8b423229e19f83d8e727e198d1908f0cf900214d4c8c9c333fa02925d866886490c857492d24960c603193318c86794e63098c886acdcb8d623c0903410fd605d27be96485640222c22614504000ff5dae20c10f04124130c847aed134910e02a474b82144049221703a3f7c96c2d7fcd811c387a390a08888123764ec0110810888e1d8f0f1599c49d400cecde2046f957e398ea92d633a33f460c882306738e01328a7d1d0c0238b01282181e1da9f23847129f6730659b60453ede2cc5e1b) (d 100 JAT (d 102 JAQ (d 103 JAU (d 111 JAR (d 44 (uIS 0x168f1e12899f0e0c8491c192bb3c057532431e008c14b367b1b6a43fb2cd0d4e0e15d92d13c020808e57cb2871) (d 125 (d 113 Ji (d 110 (d 101 (d 115 Jj (d 116 Jk (d 117 (uFz 0xbc2eefb6572d225a7c6788450cbb8ea72dc97) (d 108 (uBD 0x4fc399fb1646d5cb721916e731b596f4638b52d258fa36b79c4010c496f40180a5bccced45bd1c04) (d 126 (d 127 JAL (d 131 (kB 0x3920a87a0305681fc49efa592159e24282241058807fab7c412f04124110bc475a20a4396c5c11a3eaf7b5ebcccb41c91632154207016c1356083011290ae7f4711e5c9265df137c1e33c1d0799d23e469214e882246766a7a35c4ed55d2282981a6bf4520fd07f2189bcba24651193e8091a2464f0a39b1d1a0475d1764e20c5f950b15ef97ddafb19e7e8f1d75a4e5444ecdd9b1f022443250b5707071b2b5765f897cbc4f0621b1e1384760a0b15be5bd9d0be2cc8a42204c92dc20e2b75690d6c40642f1f633d21110f48e449191ad88c83a4045122a42908e645d11d84559d2ac311072c0b2395668419411ec8483b04082910045ef84992690ddb7a7d9f88fa4469a48308c7cb1a2830809fc79c18bf50a4e1425c1c66e583e11daa6b1ae87a02f9cf5e665a0e4d09ea991c2071c26ac1060225208248281708edd3009ac5e86c1635d2a2420a2891a21bb045a04408b091042c39b27d811608b0bb04189894220a043d8d0a423991684786859bf520f7e0fb0cf3f478ebad274a966ecd8f8112219285ab83838d95abb2fc4be5e13c1886e744e11e1c39c7520f7e0fb0cf2f3b8eb7d230fecda9b1b11172112250b5507051b2b5765f041ff9784f0621b9d14447f77f7c175bcbccc5a0d4f0d0a44919c2071c10f830112905123950d4476cb347bbebcfecb15d6a962b38b4013e32be081371c1308f0a478bfa1a409544901eefc2cc9430bbdf78ccc7ce83d6b19d3fda513a891004bbbba2652ba8d2ba1748308c05c75c939d707e9d1772cd2e8dd2ba35c2794f09e127373e3508e785d6eb9decb15d6a962b38b4013e32be081371e1408ef933a0667f5fca198e06c75456306884306e73809904ca7e3a3011cb0250860ac70794fa388e453e3318359837810b5a53e370b3939c1a84737a9f79bf87fe3488d66d237c2102cc1c778f17ec10970b597b0d80192bc33696497240868d0c2160e5b4619f04123930b84767fadd37bdf16c6796f9952594ec4148ecc7466d104cb115d11d0cf22914d0cbed04a9634121fcb21db6788e9251282425b496c4f0a41b9e1c0476f85e9ef770fe8e548454b588fc084f091ad00323ae2e2fc8c10970721b940f4473d7f7f3ebcccb41c91632154207016c1356083011290ae7ff0dc7af1ec90722c709e89d67080628e10f83011290aa7f60a77dc2cc978744c00841084892463d0ad03023910a847f8def99ebcccb41c91632154207016c13560830112904123950c8474e853d1dbb7fc47d2234d12948cf96345061068ef1e1feb61425c329bdaa87a4290522005b4ec9260378bef97e3ff1a446b3691be1081660e3bc797ec112e164ee373f0f9f2f97998b41c90b190aa103805b04d706022520a2462a1a08ed9689be9f4f4f71fd1ca908a96b11f8109e1235a006475c5cbf23044b8390d8a07823bc1fbf5e665a0e48b190aa10380b609ab04180894820914a860238f4a65bd0fc47d2234d12948cf96345061068ef1e1feb61425c309bc7ddf753d799968352ac61a148a210380b607fac20c044a41048c583611cdfefdd0fe1ff8d22359b48df0840b3071de3c5fb0425c2d65cfe87af61efc87db13b3f412af272b8541e2b3b85c462203984e4372786d2a2914a41888e684a11d9a5f) (d 271 (jU 5350426 0x1f8bf63e20f7eb8887848792810089f0a4e12044222620ab7e18530212d) JAk))) (d 271 JAj JAk)))))) (d 10 JAP (d 271 JAj (jU 10755098 0xecf53edc19efd1d990506f17665351d9aa7290e7b06414b4d25db71b752d38947754d3ec6b70b752d25b1)))) JAf)) JAS))))))))) h (by decide+kernel)
private theorem SE {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow (follow (follow K2.get 60 true) 63 false) 84 true) 62 true) 78 true) 61 true) 51 true) 4 true) 13 true) 14 true)):False:=
 Gap74.udp Jd h (by decide+kernel)
private theorem SF {c:Context} (h:known c (follow (follow K2.get 60 true) 63 true)):False:=
 Gap74.udp (d 84 Jf (d 78 (d 61 Je (d 86 (uJe 0x5f548952381645cd22e92b247197662d6817b7) (d 271 (jU 11801625 0x5d3dc6beedd389ce8387649ce5f02794374e5d3aba75d3c5d20b96483f289505562ac905d41705d39c1b5d33581bab1) (d 272 (d 273 (jU 3183628 0x71ee775c2310372077a9104f) (d 88 (uA 0xbb4c4f) (d 14 (jU 3187722 0x7c7f863710415fb2612e) (d 274 (d 96 (jU 6398996 0x17ec7efe5111509712e802cb465c11583851a34b0b2bb8ee) (d 275 (jU 12917786 0x27df75c3f119c93ee401066493ee01909f467d49981f333948cb139467d036192f03f7cd10b042c2171c8c7230bbc1bd2f077) JAl)) (jU 15047709 0x131bc4c6f2e4d6dcaff942fe931b907e0f4c0178a63710bd0e495d5165e0e4c59fa948da9915826365f0b15ffccbc13fe78fcf2392a4c6c0e402636caff877))))) (jU 11834397 0x93f27fee369f927d04846949f48203e4e13fe2929ff595dd0af5893962249a818332992981f4ff127c0f4889389f893a2f837299))))) (d 275 (jU 6427671 0x5fbfd7ce97b66c0798b0e03cd193360c1db830c902093c787073) (d 94 Jg (d 61 (s 4 14 20 0xa12bfa10101462fea15612f8a341468a34246888d2499cbe22f84591166bfa70334591) (d 272 (d 14 (uDc 0x8a62226740344122421f4f682e) JAl) (jU 4232210 0xfb1de13bc5d27207d614135a796481fac3fa984b))))))) h (by decide+kernel)
theorem SdY {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX:ℤ}
 (r0:AC6 NP KW)
 (r1:sX NP KW)
 (r2:0<=Nb)
 (r3:Avo Nb NP Ri)
 (r4:Af3 Nb NP Ri)
 (r5:WB Nk KW)
 (r6:A7c Nk Ri NP)
 (r7:A0T Nk KW Ri NP)
 (r8:0<=OV)
 (r9:AWr OV Ri KW x8)
 (NG:bZx OV Ri KW x8)
 (NZ:AC6 OV MU)
 (OI:sX OV MU)
 (OZ:AxD MD PK)
 (Pc:AyO MD PK)
 (Nu:ABR x8 LH)
 (Qg:AFD MD VE LS)
 (OP:AGY x5 LU)
 (LQ:AGY x4 Kp)
 (Oc:AGY x7 KN)
 (Ot:BC2 x2 x3 La)
 (O6:BC2 MD VE Ku)
 (PM:Cz7 MD VE Ku)
 (Oo:ABR Kp KV)
 (Pr:AGY LU KL)
 (PN:ABR LU KL)
 (VR:AGY KN MI)
 (UW:ABR KN MI)
 (Qo:0<=x8)
 (PT:0<=NJ)
 (My:Ar3 x8 NJ O9 TG)
 (TS:AUk x8 NJ O9 TG)
 (NA:AFD Ri O9 MD)
 (Vo:ABe Ri O9 MD)
 (Vg:0<=NP)
 (WK:sX NP Ri)
 (yk:AN7 KW Ms)
 (VH:WB Lr Nb)
 (Sj:APf TG)
 (XZ:0<=VX)
 (Tw:ARH O9 x9 x0)
 (Rk:AXK O9 x9 x0)
 (RC:AFD x1 x9 Mq)
 (Sl:ABe x1 x9 Mq)
 (PZ:BD7 Ri NP KW x8 x2)
 (Oe:ASh O9 MD x8 x2 MU x1)
 (Rb:0<=MD)
 (TM:iX TG PK)
 (St:WB TG PK)
 (Sx:0<=RG)
 (r50:0<=x3+Ms)
 (r51:ATp MD VE)
 (ZM:Ckd x5 Ms x8 x2)
 (r53:DHS x5 Ms x8 x2)
 (Yh:Ahc x6 O9 MD Lr x8 x2)
 (Vh:AmT x6 O9 MD Lr x8 x2)
 (Ux:Acp x4 O9 MD x3 x8 x2)
 (r57:Af4 x4 O9 MD x3 x8 x2)
 (Zy:Abo x7 O9 MD VE x8 x2)
 (ZF:BLT x7 O9 MD VE x8 x2)
 (Wi:Aa4 x6 x5)
 (r61:ATp x5 x6)
 (lS:ALU x4 x7 x6)
 (r63:ALU x6 x4 x7)
 (r64:iX MD Mq)
 (r65:WB MD Mq)
 (r66:iX TG x0)
 (yU:WB TG x0)
 (iW:Bbf Lr RG O9)
 (kQ:iX VE VX)
 (oL:WB VE VX)
 (r71:ABe MD VE LS)
 (r72:sX x5 LU)
 (r73:sX x4 Kp)
 (qJ:sX x7 KN)
 (Zt:BT9 x2 x3 La)
 (lG:B6D Ku TU)
 (r77:Avo Kp KV MJ)
 (wB:Fy7 KL MJ Kp MI)
 (r79:0<=10*Ms+(-7)*Lr+(-1)*RG+2*x8+9*x9+(-7)*O9+4*LH+10*VE+5*TU)
 (lF:0<=3*Ms+(-1)*Lr+(-3)*RG+(-1)*x8+2*x9+6*LH+6*VE+3*TU)
 (r81:0<=23*Ms+(-17)*Lr+14*x8+90*x9+(-51)*O9+14*LH+161*VE+10*TU)
 (zO:(0<=-1+Mq+(-1)*VX\/0<=4*Mq+(-1)*O9+2*x9))
 (r83:0<=-1+(-1)*Ms+Lr+(-2)*x9+O9+(-2)*LH+(-2)*VE+(-1)*TU+(-1)*MJ)
 (r84:oW MI)
 (r85:Ar2 KN MI)
 (r86:oW Ku)
 (r87:Aag LU)
 (r88:oW LH)
 (r89:BNr NP KW)
 (r90:(0<=-2+(-1)*Kp+2*KV\/0<=1+Kp+(-2)*KV))
 (r91:Aag KL)
 (r92:Ar2 x8 LH)
 (r93:AOl LS)
 (r94:oW x9)
 (r95:BgE KW)
 (r96:AOl KV)
 (r97:DHM Lr)
 (r98:BAI KN)
 (r99:Dq2 x5)
 (AEd:AOl MI)
 (AUs:vL MU)
 (Adu:Azm La)
 (AeV:A3c KN)
 (AZq:DHM x5)
 (Af7:vL x8)
 (Ajv:DHM Ms)
 (AcF:Ckb KW)
 (AmX:BNr x8 LH)
 (Ak5:FPM Nk)
 (AcP:D56 x2)
 (Am3:BAI La)
 (AeJ:Fyz Nb)
 (AlZ:CD8 x7)
 (Ar8:vL LH)
 (Ar9:Azm LS)
 (Agm:Azm MI)
 (AuN:AOl Ku)
 (Atd:CSo LU)
 (AuO:Ecl RG)
 (ArY:BnK KL)
 (A4U:GlO x5)
 (A7h:BnK MD)
 (BDD:Fyb MD VE Ku)
 (BDE:Ar2 LU KL)
 (BDF:AOl LH)
 (BFQ:(0<=-6+(-1)*LS+MD\/0<=5+LS+(-1)*MD))
 (BFR:Aag Ku)
 (BFS:Dq3 LU)
 (BHe:ELp x1)
 (BKV:CAH Mq)
 (BKW:(0<=-8+(-1)*LS+MD\/0<=7+LS+(-1)*MD))
 (BKX:Exy LU)
 (BHf:Exy Ri)
 (BHg:CSn MJ)
 (BKY:BgE LS)
 (BMv:FPL LU)
 (BMw:Crr TU)
 (BMx:(0<=-13+(-1)*Ku+TU\/0<=12+Ku+(-1)*TU))
 (BPq:(0<=-79+(-1)*x3\/0<=78+x3))
 (BPr:Dq2 KN)
 (BSw:(0<=-10+MI\/0<=9+(-1)*MI))
 (BV4:BnK LS)
 (BZs:BnK MI)
 (BeH:(0<=47+(-1)*LU\/0<=-48+LU))
 (Biu:FPU x7)
 (Bnq:CSu MJ)
 (Bnr:(0<=-12+x6+(-1)*MI+MJ\/0<=11+(-1)*x6+MI+(-1)*MJ))
 (Bns:FzA LU)
 (BtI:(0<=152+(-1)*Lr\/0<=-153+Lr))
 (BtJ:FzE NP)
 (BtK:HpK x2)
 (B7C:Ckb MI)
 (B7D:(0<=55+(-1)*LU\/0<=-56+LU))
 (CE9:(0<=54+(-1)*x1\/0<=-55+x1))
 (CFA:Gk8 MD)
 (CFB:Byz Ku)
 (CFD:CSu La)
 (CPA:(0<=-62+(-1)*Nk\/0<=61+Nk))
 (CFE:GlL LU)
 (CPB:(0<=188+(-1)*Nb\/0<=-189+Nb))
 (CFF:(0<=-127+(-1)*x3\/0<=126+x3))
 (CPC:Ecl Mq)
 (CPD:HpH LU)
 (CFG:HpH Ri)
 (CPE:(0<=98+(-1)*RG\/0<=-99+RG))
 (CPF:(0<=132+(-1)*Ms\/0<=-133+Ms))
 (CFH:Dq5 TU)
 (CFI:(0<=-24+(-1)*Ku+TU\/0<=23+Ku+(-1)*TU))
 (CPG:Gk9 LU)
 (CPH:(0<=68+(-1)*x1\/0<=-69+x1))
 (CPI:(0<=-35+x1+x2+x7+x8+(-1)*KN+MU+(-1)*MD+(-1)*O9\/0<=34+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+KN+(-1)*MU+MD+O9))
 (CPJ:CH7 LS)
 (CPK:(0<=73+(-1)*LU\/0<=-74+LU))
 (CZ1:(0<=72+(-1)*x1\/0<=-73+x1))
 (CZ2:(0<=-37+x1+x2+x7+x8+(-1)*KN+MU+(-1)*MD+(-1)*O9\/0<=36+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+KN+(-1)*MU+MD+O9))
 (CZ3:(0<=75+(-1)*LU\/0<=-76+LU))
 (CZ4:(0<=74+(-1)*x1\/0<=-75+x1))
 (CZ5:(0<=-38+x1+x2+x7+x8+(-1)*KN+MU+(-1)*MD+(-1)*O9\/0<=37+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+KN+(-1)*MU+MD+O9))
 (CZ6:CNs MI)
 (CZ7:Gkq KL MJ)
 (CZ8:D53 KW)
 (CZ9:CD8 La)
 (CaA:CNs KN)
 (C2a:Bvq LS)
 (C2b:CH7 La)
 (DJp:A3c Ku)
 (DJq:CD8 LS)
 (DJr:(0<=124+(-1)*x5\/0<=-125+x5))
 (DJs:FzM RG)
 (DJt:HpI KW)
 (DJu:CSn MI)
 (DJv:(0<=133+(-1)*NP\/0<=-134+NP))
 (DJw:(0<=-34+(-1)*x2\/0<=33+x2))
 (DJx:DHM La)
 (DJy:(0<=145+(-1)*Ms\/0<=-146+Ms))
 (DJz:CH7 MI)
 (DJ0:(0<=74+(-1)*KW\/0<=-75+KW))
 (DJ1:(0<=78+(-1)*KW\/0<=-79+KW))
 (DJ2:(0<=78+(-1)*x1\/0<=-79+x1))
 (DJ3:Fyz MD)
 (DJ4:Fya MD VE Ku)
 (DgV:(0<=-10+Ku+VE\/0<=9+(-1)*Ku+(-1)*VE))
 (DgW:HpG KW)
 (DgX:(0<=-84+(-1)*Nk\/0<=83+Nk))
 (DgY:D5z MJ)
 (DgZ:FzI KW)
 (Dga:(0<=258+(-1)*Lr\/0<=-259+Lr))
 (Dgb:(0<=-174+(-1)*x3\/0<=173+x3))
 (Dgc:FPR Mq)
 (Dgd:(0<=-11+Ku+VE\/0<=10+(-1)*Ku+(-1)*VE))
 (Dge:FzM KW)
 (D8t:FzM x7)
 (D8u:GlO TU)
 (D8v:(0<=278+(-1)*Nb\/0<=-279+Nb))
 (D8w:(0<=94+(-1)*Ri\/0<=-95+Ri))
 (CPL:(0<=94+(-1)*KW\/0<=-95+KW))
 (D8x:(0<=95+(-1)*LU\/0<=-96+LU))
 (D8y:(0<=47+(-1)*KN\/0<=-48+KN))
 (FWD:(0<=-24+MI\/0<=23+(-1)*MI))
 (FWE:(0<=98+(-1)*KW\/0<=-99+KW))
 (FWF:FPV KL)
 (Gzx:CSp MI)
 (Gzy:FzE KW)
 (Gzz:FzE x1)
 (Gz0:FzA MD)
 (Gz1:(0<=-13+Ku+VE\/0<=12+(-1)*Ku+(-1)*VE))
 (Gz2:D52 MI)
 (Gz3:(0<=110+(-1)*KW\/0<=-111+KW))
 (Gz4:(0<=110+(-1)*x7\/0<=-111+x7))
 (Gz5:(0<=54+(-1)*MJ\/0<=-55+MJ))
 (Gz6:(0<=225+(-1)*Ms\/0<=-226+Ms))
 (Gz7:(0<=-28+x6+(-1)*MI+MJ\/0<=27+(-1)*x6+MI+(-1)*MJ))
 (Gz8:(0<=114+(-1)*KW\/0<=-115+KW))
 (Gz9:(0<=-114+(-1)*Nk\/0<=113+Nk))
 (G0A:(0<=-58+(-1)*x2\/0<=57+x2))
 (G0B:ELp MI)
 (G0C:(0<=118+(-1)*KW\/0<=-119+KW))
 (G0D:(0<=354+(-1)*Lr\/0<=-355+Lr))
 (G0E:(0<=59+(-1)*Mq\/0<=-60+Mq))
 (G0F:(0<=-15+Ku+VE\/0<=14+(-1)*Ku+(-1)*VE))
 (G0G:Dq5 MI)
 (G0H:(0<=126+(-1)*KW\/0<=-127+KW))
 (G0I:(0<=378+(-1)*Nb\/0<=-379+Nb))
 (G0J:(0<=-254+(-1)*x3\/0<=253+x3))
 (G0K:(0<=190+(-1)*RG\/0<=-191+RG))
 (G0L:(0<=254+(-1)*NP\/0<=-255+NP))
 (G0M:(0<=128+(-1)*Ri\/0<=-129+Ri))
 (G0N:(0<=257+(-1)*x5\/0<=-258+x5))
 (G0O:(0<=128+(-1)*KW\/0<=-129+KW))
 (G0P:HpI TU)
 (G0Q:Gk0 KN)
 (G0R:(0<=130+(-1)*KW\/0<=-131+KW))
 (G0S:(0<=130+(-1)*x1\/0<=-131+x1))
 (G0T:(0<=-66+x1+x2+x7+x8+(-1)*KN+MU+(-1)*MD+(-1)*O9\/0<=65+(-1)*x1+(-1)*x2+(-1)*x7+(-1)*x8+KN+(-1)*MU+MD+O9))
 (G0U:D53 MI)
 (G0V:(0<=134+(-1)*KW\/0<=-135+KW))
 (G0W:(0<=-2+x0+x2+x8+x9+KW+(-1)*LH+(-1)*MD+(-1)*O9\/0<=1+(-1)*x0+(-1)*x2+(-1)*x8+(-1)*x9+(-1)*KW+LH+MD+O9))
 (Jfn:oW KV)
 (Jfo:vL LS)
 (Jfp:AOl La)
 (Jfq:BXh MI)
 (Jfr:CSn LS)
 (Jfs:Gk8 La)
 (Jft:Dq2 LS)
 (Jfu:D53 La)
 (Jfv:C8m KV)
 (Jfw:D5z KL)
 (Jfx:Ecl La)
 (Jfy:CSu KV)
 (Jfz:ELq La)
 (Jf0:I6P LS MI MD Mq VE)
 (Jf1:oW La)
 (Jf2:vL KV)
 (Jf3:BA7 La)
 (Jf4:(0<=x9+(-1)*Kp+(-1)*La+KV+(-1)*O9\/0<=-1+(-1)*x9+Kp+La+(-1)*KV+O9))
 :False:=by
 have r:present (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX) K2:=⟨⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨NG,NZ⟩⟩,⟨⟨OI,OZ⟩,⟨Pc,⟨Nu,Qg⟩⟩⟩⟩⟩,⟨⟨⟨⟨OP,LQ⟩,⟨Oc,Ot⟩⟩,⟨⟨O6,PM⟩,⟨Oo,Pr⟩⟩⟩,⟨⟨⟨PN,VR⟩,⟨UW,Qo⟩⟩,⟨⟨PT,My⟩,⟨TS,⟨NA,Vo⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Vg,WK⟩,⟨yk,VH⟩⟩,⟨⟨Sj,XZ⟩,⟨Tw,Rk⟩⟩⟩,⟨⟨⟨RC,Sl⟩,⟨PZ,Oe⟩⟩,⟨⟨Rb,TM⟩,⟨St,⟨Sx,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,ZM⟩,⟨r53,Yh⟩⟩,⟨⟨Vh,Ux⟩,⟨r57,⟨Zy,ZF⟩⟩⟩⟩,⟨⟨⟨Wi,r61⟩,⟨lS,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨yU,iW⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨kQ,oL⟩,⟨r71,r72⟩⟩,⟨⟨r73,qJ⟩,⟨Zt,lG⟩⟩⟩,⟨⟨⟨r77,wB⟩,⟨r79,lF⟩⟩,⟨⟨r81,zO⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,r93⟩⟩⟩,⟨⟨⟨r94,r95⟩,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨AEd,⟨AUs,Adu⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨AeV,AZq⟩,⟨Af7,Ajv⟩⟩,⟨⟨AcF,AmX⟩,⟨Ak5,AcP⟩⟩⟩,⟨⟨⟨Am3,AeJ⟩,⟨AlZ,Ar8⟩⟩,⟨⟨Ar9,Agm⟩,⟨AuN,⟨Atd,AuO⟩⟩⟩⟩⟩,⟨⟨⟨⟨ArY,A4U⟩,⟨A7h,BDD⟩⟩,⟨⟨BDE,BDF⟩,⟨BFQ,⟨BFR,BFS⟩⟩⟩⟩,⟨⟨⟨BHe,BKV⟩,⟨BKW,BKX⟩⟩,⟨⟨BHf,BHg⟩,⟨BKY,⟨BMv,BMw⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨BMx,BPq⟩,⟨BPr,BSw⟩⟩,⟨⟨BV4,BZs⟩,⟨BeH,Biu⟩⟩⟩,⟨⟨⟨Bnq,Bnr⟩,⟨Bns,BtI⟩⟩,⟨⟨BtJ,BtK⟩,⟨B7C,⟨B7D,CE9⟩⟩⟩⟩⟩,⟨⟨⟨⟨CFA,CFB⟩,⟨CFD,CPA⟩⟩,⟨⟨CFE,CPB⟩,⟨CFF,CPC⟩⟩⟩,⟨⟨⟨CPD,CFG⟩,⟨CPE,CPF⟩⟩,⟨⟨CFH,CFI⟩,⟨CPG,⟨CPH,CPI⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CPJ,CPK⟩,⟨CZ1,CZ2⟩⟩,⟨⟨CZ3,CZ4⟩,⟨CZ5,CZ6⟩⟩⟩,⟨⟨⟨CZ7,CZ8⟩,⟨CZ9,CaA⟩⟩,⟨⟨C2a,C2b⟩,⟨DJp,⟨DJq,DJr⟩⟩⟩⟩⟩,⟨⟨⟨⟨DJs,DJt⟩,⟨DJu,DJv⟩⟩,⟨⟨DJw,DJx⟩,⟨DJy,⟨DJz,DJ0⟩⟩⟩⟩,⟨⟨⟨DJ1,DJ2⟩,⟨DJ3,DJ4⟩⟩,⟨⟨DgV,DgW⟩,⟨DgX,⟨DgY,DgZ⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨Dga,Dgb⟩,⟨Dgc,Dgd⟩⟩,⟨⟨Dge,D8t⟩,⟨D8u,D8v⟩⟩⟩,⟨⟨⟨D8w,CPL⟩,⟨D8x,D8y⟩⟩,⟨⟨FWD,FWE⟩,⟨FWF,⟨Gzx,Gzy⟩⟩⟩⟩⟩,⟨⟨⟨⟨Gzz,Gz0⟩,⟨Gz1,Gz2⟩⟩,⟨⟨Gz3,Gz4⟩,⟨Gz5,Gz6⟩⟩⟩,⟨⟨⟨Gz7,Gz8⟩,⟨Gz9,G0A⟩⟩,⟨⟨G0B,G0C⟩,⟨G0D,⟨G0E,G0F⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨G0G,G0H⟩,⟨G0I,G0J⟩⟩,⟨⟨G0K,G0L⟩,⟨G0M,G0N⟩⟩⟩,⟨⟨⟨G0O,G0P⟩,⟨G0Q,G0R⟩⟩,⟨⟨G0S,G0T⟩,⟨G0U,⟨G0V,G0W⟩⟩⟩⟩⟩,⟨⟨⟨⟨Jfn,Jfo⟩,⟨Jfp,Jfq⟩⟩,⟨⟨Jfr,Jfs⟩,⟨Jft,⟨Jfu,Jfv⟩⟩⟩⟩,⟨⟨⟨Jfw,Jfx⟩,⟨Jfy,Jfz⟩⟩,⟨⟨Jf0,Jf1⟩,⟨Jf2,⟨Jf3,Jf4⟩⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 60 Rt (bk 63 (bk 84 SS (bk 62 SW (bk 78 Sm (bk 61 Sn (bk 51 Sq (bk 4 Su (bk 13 Sz (bk 14 (bk 85 T2 (bk 86 Rv (bk 87 S0 (bk 88 S3 S5)))) SE)))))))) SF)) (load r)
private def bKD:=XO d (fun i=>[JAm,JAn,JAo,JAp,JAq,JAr,JAs,JAt,JAu,JAv].getD i JAm) (fun i=>[(uL),(uXG),(s 3 13 30),(uOu),(uZm),(uC0),(uC6),(s 3 9 30),((fun t=>jU (t%268435456) (t>>>28))),(uRl),(uCk),(uIi),(uPB),(uCZ),(uNw),(uCz),(uAR),(s 4 11 27),(uHM),(uBq),(uAt),(uVF),(uEk),(uGn),(uVD),(uPs),(uKD),(uBc),(uMM),(uSq),(uDg),(uJA),(uTe),(uLh),(uAY),(uM6),(uak),(uGP),(uZh),(uZC),(uQK),(uB),(uAO),(uK),(uAZ),(uRH),(uIc),(uLB),(uJn),(uE7),(uC1),(uS9),(uaa),(uBl),(uBT),(uUw),(uSS),(uTN),(uCl),(uG6),(uV8),(uGF),(uA7),(uJm),(s 5 10 15),(uGZ),(uEm),(uQa),(uBx),(uJT),(uMq),(uGE),(uGN),(uAz),(uVc),(uVC),(uGz),(uMP),(uDe),(uJ2),(uPj),(uAk),(uFl),(uGy),(s 3 9 33),(uDd),(uOC),(s 3 9 28),(uBi)].getD i (uL)) (uL) 8 4 7
theorem SdZ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX:ℤ}
 (r0:AC6 NP KW)
 (r1:sX NP KW)
 (r2:0<=Nb)
 (r3:Af3 Nb NP Ri)
 (r4:WB Nk KW)
 (r5:A7c Nk Ri NP)
 (r6:A0T Nk KW Ri NP)
 (r7:0<=OV)
 (r8:AWr OV Ri KW x8)
 (r9:bZx OV Ri KW x8)
 (NG:AC6 OV MU)
 (NZ:AyO MD PK)
 (OI:AGY x8 LH)
 (OZ:ABR x8 LH)
 (Pc:AFD MD VE LS)
 (Nu:ARU MD VE LS)
 (Qg:AGY x5 LU)
 (OP:ABR x5 LU)
 (LQ:AGY x4 Kp)
 (Oc:ABR x4 Kp)
 (Ot:AGY x7 KN)
 (O6:ABR x7 KN)
 (PM:BC2 x2 x3 La)
 (Oo:Cz7 MD VE Ku)
 (Pr:ABR Kp KV)
 (PN:ABR LU KL)
 (VR:AGY KN MI)
 (UW:ABR KN MI)
 (Qo:0<=x8)
 (PT:0<=1+NJ)
 (My:Ar3 x8 NJ O9 TG)
 (TS:AUk x8 NJ O9 TG)
 (NA:AFD Ri O9 MD)
 (Vo:ABe Ri O9 MD)
 (Vg:0<=NP)
 (WK:sX NP Ri)
 (yk:BC4 KW Ms)
 (VH:BHT Lr Nb)
 (Sj:0<=TG)
 (XZ:APf TG)
 (Tw:0<=VX)
 (Rk:ARH O9 x9 x0)
 (RC:AXK O9 x9 x0)
 (Sl:ABe x1 x9 Mq)
 (PZ:Bdh Ri NP KW x8 x2)
 (Oe:ARU Nk x8 x2)
 (Rb:ASh O9 MD x8 x2 MU x1)
 (TM:0<=MD)
 (St:iX TG PK)
 (Sx:WB TG PK)
 (r50:0<=3+x3+Ms)
 (r51:ATp MD VE)
 (ZM:Ap2 x5 Ms x8 x2)
 (r53:AyP x5 Ms x8 x2)
 (Yh:Ahc x6 O9 MD Lr x8 x2)
 (Vh:AmT x6 O9 MD Lr x8 x2)
 (Ux:Acp x4 O9 MD x3 x8 x2)
 (r57:Af4 x4 O9 MD x3 x8 x2)
 (Zy:Abo x7 O9 MD VE x8 x2)
 (ZF:BLT x7 O9 MD VE x8 x2)
 (Wi:ALU x6 x4 x7)
 (r61:iX MD Mq)
 (lS:iX TG x0)
 (r63:WB TG x0)
 (r64:Bbf Lr RG O9)
 (r65:iX VE VX)
 (r66:WB VE VX)
 (yU:FPS Ms RG x8 x9 O9 LH)
 (iW:ABe MD VE LS)
 (kQ:sX x5 LU)
 (oL:sX x4 Kp)
 (r71:sX x7 KN)
 (r72:BT9 x2 x3 La)
 (r73:B6D Ku TU)
 (qJ:Avo Kp KV MJ)
 (Zt:Fy7 KL MJ Kp MI)
 (lG:0<=39+10*Ms+(-7)*Lr+(-1)*RG+2*x8+9*x9+(-7)*O9+4*LH+10*VE+5*TU)
 (r77:0<=13+3*Ms+(-1)*Lr+(-3)*RG+(-1)*x8+2*x9+6*LH+6*VE+3*TU)
 (wB:0<=52+13*Ms+(-20)*RG+2*x8+12*x9+8*LH+16*VE+8*TU)
 (r79:0<=36+9*Ms+(-6)*Lr+(-2)*RG+5*x8+25*x9+(-14)*O9+4*LH+27*VE+3*TU+4*MJ)
 (lF:0<=-6+(-1)*Ms+Lr+(-2)*x9+O9+(-2)*LH+(-2)*VE+(-1)*TU+(-1)*MJ)
 (r81:vL LS)
 (zO:oW LH)
 (r83:Ar2 x8 LH)
 (r84:Ar2 Kp KV)
 (r85:oW KV)
 (r86:vL x0)
 (r87:Ar2 KN MI)
 (r88:vL KL)
 (r89:Ar2 OV MU)
 (r90:oW Kp)
 (r91:vL MU)
 (r92:Aag KW)
 (r93:Aag LU)
 (r94:AOl KN)
 (r95:vL MI)
 (r96:AOl LS)
 (r97:Aag La)
 (r98:vL Ku)
 (r99:Fya MD VE Ku)
 (AEd:BNr NP KW)
 (AUs:vL x4)
 (Adu:Ecu x2)
 (AeV:Byz MJ)
 (AZq:Ecl x5)
 (Af7:BgE MD)
 (Ajv:vL LH)
 (AcF:(0<=52+(-1)*Lr\/0<=-53+Lr))
 (AmX:D53 Ms)
 (Ak5:CH7 x1)
 (AcP:Bvq Mq)
 (Am3:(0<=56+(-1)*Nb\/0<=-57+Nb))
 (AeJ:vL x6)
 (AlZ:Bvq KN)
 (Ar8:Dq5 RG)
 (Ar9:(0<=-42+(-1)*x3\/0<=41+x3))
 (Agm:HpJ Nk)
 (AuN:A3c LS)
 (Atd:BgE La)
 (AuO:DR5 Ri)
 (ArY:Bkc TU)
 (A4U:Bkc KL)
 (A7h:A3c MI)
 (BDD:Azm Ku)
 (BDE:BgE LS)
 (BDF:CH7 KN)
 (BFQ:HpX x2)
 (BFR:Bvq LS)
 (BFS:Dq2 KN)
 (BHe:C8m Mq)
 (BKV:(0<=-11+(-1)*LS+MD\/0<=10+LS+(-1)*MD))
 (BKW:CSo KN)
 (BKX:CSu MD)
 (BHf:(0<=-12+(-1)*LS+MD\/0<=11+LS+(-1)*MD))
 (BHg:DR5 KN)
 (BKY:(0<=72+(-1)*RG\/0<=-73+RG))
 (BMv:FzK x7)
 (BMw:(0<=-25+x7+(-1)*KN\/0<=24+(-1)*x7+KN))
 (BMx:CSp TU)
 (BPq:DHM KN)
 (BPr:(0<=-26+(-1)*x2\/0<=25+x2))
 (BSw:(0<=-13+MI\/0<=12+(-1)*MI))
 (BV4:(0<=-28+(-1)*x2\/0<=27+x2))
 (BZs:(0<=-5+x2+x8+(-1)*La+Ms+(-1)*NP+(-1)*Nk+OV\/0<=4+(-1)*x2+(-1)*x8+La+(-1)*Ms+NP+Nk+(-1)*OV))
 (BeH:(0<=57+(-1)*LU\/0<=-58+LU))
 (Biu:(0<=115+(-1)*NP\/0<=-116+NP))
 (Bnq:(0<=114+(-1)*Ms\/0<=-115+Ms))
 (Bnr:FzL KW)
 (Bns:ELp MJ)
 (BtI:(0<=59+(-1)*x1\/0<=-60+x1))
 (BtJ:(0<=120+(-1)*x5\/0<=-121+x5))
 (BtK:(0<=60+(-1)*x7\/0<=-61+x7))
 (B7C:BVU LS MI)
 (B7D:BNr LU KL)
 (CE9:BNr Kp KV)
 (CFA:AOl LU)
 (CFB:BnK KW)
 (CFD:A3c KN)
 (CPA:Aag MI)
 (CFE:A3c La)
 (CPB:AOl Ku)
 (CFF:CH7 LU)
 (CPC:CSp LU)
 (CPD:AOl MU)
 (CFG:(0<=-53+(-1)*x3\/0<=52+x3))
 (CPE:FzA x5)
 (CPF:BXh LS)
 (CFH:DHM LU)
 (CFI:Exy LU)
 (CPG:CAH La)
 (CPH:AOl OV)
 (CPI:C8m MJ)
 (CPJ:D5z LU)
 (CPK:(0<=45+(-1)*LU\/0<=-46+LU))
 (CZ1:(0<=99+(-1)*x5\/0<=-100+x5))
 (CZ2:(0<=106+(-1)*Ms\/0<=-107+Ms))
 (CZ3:Byz Ku)
 (CZ4:(0<=-120+(-1)*x3\/0<=119+x3))
 (CZ5:FzL x1)
 (CZ6:(0<=59+(-1)*x7\/0<=-60+x7))
 (CZ7:CSn LS)
 (CZ8:Dq5 KL)
 (CZ9:Fyb MD VE Ku)
 (CaA:(0<=-2+(-2)*x2+(-1)*x5+(-1)*x8+LU+(-1)*KN+MD\/0<=1+2*x2+x5+x8+(-1)*LU+KN+(-1)*MD))
 :False:=by
 exact Gap74.uci (jYZ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX)
  (b 92 (b 46 (b 23 (efX Je6 Gzd Bij (l Mdt) H77 (l Mdu) (l (o (q Gxb) Mdv)) Bbo (l (q Mdw)) (l (o Bne (q Mdx))) (l (q (a DJR Ahn))) (l (o ENp CJW)) Dsu CtO (l Mdy) (l (q (a (a C10 AOu) AOn))) Gyg GyG Gzb (l (q (a DtE AVs))) H72 (l (q (a B63 ASu))) (l Je7)) (b 34 (b 28 (b 25 (b 24 (l Mdz) (l Je8)) (b 26 GuY (b 27 (l Je9) (l JfA)))) (b 31 (b 29 Asy (b 30 (l (q C18)) (l Md1))) Md2)) (b 40 (b 37 (b 35 Bkt (b 36 (l (q (a jVz Bzf))) (l JfO))) (b 38 (l JfP) (b 39 CA6 Gwn))) (b 43 (b 41 DTv (b 42 (l (q JfM)) (l (q JfN)))) (b 44 E1i (b 45 (l (o JYh (q (a (a (a DgC jVz) WI) jV8)))) (l (q JfQ)))))))) (b 69 (b 57 (b 51 (b 48 (b 47 (l Md3) BCG) (b 49 (l (q (a ALV jV5))) (b 50 (l (q (a ARJ jV3))) (l JfR)))) (b 54 (b 52 (l (o BZf ENn)) (b 53 FVv FVw)) (b 55 (l (q (a Md4 Ak4))) Md5))) (b 63 (b 60 Md6 (b 61 BgR (b 62 Eev (l (q (a ALV jVj)))))) (b 66 (b 64 (l (q (a ARJ (v 0)))) (b 65 (l Md7) (l (q (a AOu AYV))))) (b 67 (l (q (a AUz APW))) (b 68 (l (q (a (a (a (a (a (a (k 50) FUC) (m (-20) AL2)) AMU) B25) Big) ANR))) (l Md8)))))) (b 80 (b 74 (b 71 (b 70 H73 H75) (b 72 H76 (b 73 (l JfC) (l (q (a BXq AOm)))))) (b 77 (b 75 (l JfD) (b 76 (l JfE) (l (q (a (a (a (a (a (a (a (a (a (k 39) (m 10 jVV)) (m (-7) jVX)) ARI) AMU) E1g) H8V) Bsy) (m 10 AOu)) (m 5 AOm)))))) (b 78 (l (q (a (a (a (a (a (a (a (a (k 13) EN9) jVm) FVT) WI) jV6) Ctl) (m 6 AOu)) Gvn))) (b 79 (l (q (a (a (a (a (a (a (a (k 52) (m 13 jVV)) (m (-20) AL2)) AMU) F6U) Dfl) (m 16 AOu)) (m 8 AOm)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 36) (m 9 jVV)) (m (-6) jVX)) Bs3) (m 5 (v 8))) (m 25 (v 9))) (m (-14) jV0)) Bsy) (m 27 AOu)) Gvn) CO2))))))) (b 86 (b 83 (b 81 (l (q (a (a (a (a (a (a (a (a A6s jVs) jVX) AM2) jV0) AL3) CtP) ASD) jVb))) (b 82 BXt BXr)) (b 84 E0Y (b 85 (l (o (q (a jVq Ae8)) (q (a C97 Aah)))) DTk))) (b 89 (b 87 CT5 (b 88 JfF Dfo)) (b 90 (l (o (q (a jV1 A0Z)) (q (a D77 Ahn)))) (b 91 BgT Dfr))))))) (b 138 (b 115 (b 103 (b 97 (b 94 (b 93 E0r (l F5r)) (b 95 C2C (b 96 DtK Dfp))) (b 100 (b 98 DtB (b 99 D73 (l (o MeD MeE)))) (b 101 JfG (b 102 (l JX0) (l (o (q (a A11 sC)) (q (a (k 7) (v 2))))))))) (b 109 (b 106 (b 104 JW9 (b 105 (l (o (q (a (k 31) Zx)) (q (a EfC (v 5))))) (l H0n))) (b 107 CJP (b 108 (l (o (q (a (k 52) jVm)) (q (a (k (-53)) jVX)))) (l (o (q (a (k 32) jVs)) (q (a DTb jVV))))))) (b 112 (b 110 (l (o (q (a (k 17) jVe)) (q (a CtT (v 1))))) (b 111 (l (o (q (a (k 9) jVp)) (q (a BqD jVf)))) (l (o (q (a (k 56) jVw)) (q (a (k (-57)) jVd)))))) (b 113 (l F5T) (b 114 JZw (l (o (q (a (k 30) ARI)) (q (a D75 AL2))))))))) (b 126 (b 120 (b 117 (b 116 (l (o (q (a DtC jVP)) (q (a (k 41) (v 3))))) (l (o (q (a C98 jVy)) (q (a (k 20) jVa))))) (b 118 (l Gus) (b 119 (l MlV) (l (o (q (a (k 23) ASO)) (q (a C12 AO1))))))) (b 123 (b 121 (l (o (q (a CEz ASD)) (q (a CJQ AOm)))) (b 122 (l H1s) (l H3A))) (b 124 (l Mhk) (b 125 (l F5s) (l (o (q (a (k 17) jVo)) (q (a CtT jVM)))))))) (b 132 (b 129 (b 127 (l (o (q (a CZc sC)) (q (a CA1 (v 2))))) (b 128 (l F5Y) JXG)) (b 130 (l (o (q (a (k 20) jVp)) (q (a C98 jVf)))) (b 131 (l (o (q (a (a B62 jVN) jVU)) (q (a (a B61 tG) jVR)))) JXH))) (b 135 (b 133 (l (o (q (a CJS jVR)) (q (a CfV jVU)))) (b 134 (l (o (q (a (a CJQ jVN) jVU)) (q (a (a CEz tG) jVR)))) (l Meb))) (b 136 (l (o (q (a (k 72) ARI)) (q (a (k (-73)) AL2)))) (b 137 (l Mfh) (l (o (q (a (a CtU (v 7)) jVo)) (q (a (a CJT kH) jVM)))))))))) (b 161 (b 149 (b 143 (b 140 (b 139 (l (o (q (a CJT ASD)) (q (a CtU AOm)))) (l Med)) (b 141 (l (o (q (a DTp sC)) (q (a (k 25) (v 2))))) (b 142 (l (o JfL JfK)) (l (o (q (a E0a sC)) (q (a (k 27) (v 2)))))))) (b 146 (b 144 (l (o (q (a (a (a (a (a (a Guv (v 8)) jVr) jVV) jVz) jVy) jVt)) (q (a (a (a (a (a (a Guu WI) jVc) jVs) jVu) jVa) jV1)))) (b 145 (l (o (q (a (k 57) jVk)) (q (a (k (-58)) jVL)))) (l (o (q (a (k 115) jVz)) (q (a (k (-116)) jVu)))))) (b 147 (l (o (q (a (k 114) jVs)) (q (a (k (-115)) jVV)))) (b 148 (l (o (q (a (k 58) ZA)) (q (a (k (-59)) YL)))) (l (o (q (a (k 28) jVb)) (q (a Eet jVO)))))))) (b 155 (b 152 (b 150 (l (o (q (a (k 59) jVe)) (q (a (k (-60)) (v 1))))) (b 151 (l (o (q (a (k 120) Zx)) (q (a (k (-121)) (v 5))))) (l (o (q (a (k 60) kH)) (q (a (k (-61)) (v 7))))))) (b 153 (l (o (q (a CA0 jVl)) (q (a jVN jVS)))) (b 154 (l (o (q (a CmV Ab8)) (q (a jVL Ab6)))) (l Mdm)))) (b 158 (b 156 DAB (b 157 (l (o (q (a B61 ZA)) (q (a B62 YL)))) JfH)) (b 159 (l H3I) (b 160 (l H6P) ENv))))) (b 172 (b 166 (b 163 (b 162 (l Me0) Je5) (b 164 (l H0h) (b 165 (l (o (q (a (k (-53)) jVP)) (q (a (k 52) (v 3))))) (l (o (q (a (k 51) Zx)) (q (a (k (-52)) (v 5)))))))) (b 169 (b 167 (l JXd) (b 168 (l MlY) (l MeC))) (b 170 JW8 (b 171 (l (o (q Ee9) (q GzP))) (l MeZ))))) (b 178 (b 175 (b 173 (l (o (q (a (k 41) jVk)) (q (a DtC jVL)))) (b 174 (l (o (q (a (k 45) jVk)) (q (a (k (-46)) jVL)))) (l (o (q (a (k 99) Zx)) (q (a (k (-100)) (v 5))))))) (b 176 (l (o (q (a (k 106) jVs)) (q (a (k (-107)) jVV)))) (b 177 (l F5W) (l (o (q (a (k (-120)) jVP)) (q (a (k 119) (v 3)))))))) (b 181 (b 179 (l (o (q (a (k 58) jVe)) (q (a (k (-59)) (v 1))))) (b 180 (l (o (q (a (k 59) kH)) (q (a (k (-60)) (v 7))))) (l H0p))) (b 182 (l (o (q (a (k 30) jVi)) (q (a D75 jVh)))) (b 183 (l (o MeA MeB)) (l (o (q (a (a (a (a (a E1e Zx) WI) jVL) jVo) jVU)) (q (a (a (a (a (a Efm (v 5)) (v 8)) jVk) jVM) jVR))))))))))))
  (d 11 (d 51 (uL 0x33cb) (d 60 (d 75 (bKD 0xa25201818a62c2a154701c0207040104114094c86d00c9c5685a131c8e2d0411cce01109a04a8b3439d0e22207f5e98370fcf427ccad0e3ccc23a5f4799d2e56e9333cd0fa22447f857251faba1e2086e7c2e375fc4d3e1f08fe3c83aab79369a75690bd428f40923cfa49f768d21d85e20dc4f1696366a6fd58a77a12443aa2362fc6888020889d8da29a7ae22221e04e6a05081b005e0020083c2f80bac67c20da027139466901ca43e0374069409d227089c6f80bac87c1b61c2a03e3f02d808600219d84f463b36e00104a82b233b816483b27772a0b700d0211004605042867613d20ecd6ce11008884442223102eabc3ff16e00a73e34a69e693c028b60fc9d483e1138d49fb60a4f114220a3a23a73e34a89e7feae2062901e28211) (d 81 JAm (d 82 JAn (d 6 (d 3 (jU 8555031 0x15e8f8be0924f14de8f043b07d1fa389e9f60d1e208e45a434924f14e28fac87) (jU 10752415 0x7be70710380a7f59f12eabd57014dc150eba9cd1429e6a674ae0d57111a6e9800582b07acff14dd4f707f7106c4dc9c1)) (d 3 (uRl 0x237922e1338163c81d21f604badb816674c09814809d014e95b708d59e18e3e683e17c240e790fa7023d22df9a2b2278cd1) (d 83 (d 86 (uCk 0x114fe67c5d9eb29d75e23324ea789ce4e6eaf3d8a49c70224f3d934f7934d9) (d 44 (jU 9634205 0x48466840c4be1af0b99de51f3db2e171763d93a693d742b229da28185c3709ded1f9d9a5fdd244551) (d 87 (uIi 0x4f4dccfaccf4ca75d788d6ea753d29e5375791630a44b16104cc9a7be4999) (d 88 (uPB 0x57e4fda41a0e1891e1ef87667fca773fc6ba3b3fe3fc9f92b082f8b91fb3904598b1c83904ff92be53bcfe691eb8b3) (d 89 (d 85 JAo (d 90 (jU 5247637 0x2e9ef1db8f59758b5e3d6dcabd59446852a44818bdf18f) (d 9 (d 91 (d 92 (uCZ 0x32c7d8e1c11c0ce63714a97c0c1a49149113c86d02f858890923239199dd126c39c0e090842a1) (d 84 (d 93 (uNw 0xf874ed8e1a638a27b3d638a4967e49c4f18a07c7cf4cd4824480) (d 94 (uCz 0x1d83e16da5b8934a4faefe4e4fc955a5f845f1a8d008f49e726fb) (d 95 JAp (d 96 (jU 7379484 0xcf19ecfd9f89489d0592734676229fc0981f612e0e1f889f9a4e8f21f2277e91) (d 97 (jU 5280284 0x5c8f71d939814175e91d114a7a95c1e8f8998f930f45f939) (d 98 (uAR 0x805482208e) (d 99 (d 100 (jU 4198941 0x1c77c5f22574dd74d7b9830d3863101119b1951c449778cef094f) (d 101 (d 102 (d 103 (s 4 11 27 0x680813cc46518ad00a3982f05330a34c298899f053668c4388113a2784388719909acd9013) (d 104 (uHM 0x1f033d9fefc6043b32d1e60772c78ba9ff1ee47010e409e177c190c4cb6e1e88b3dc43eee3) (d 105 (uBq 0x40c98319fd3e87363c28a718cf1ae9fe80a878d26629368790e847530e4937b6bb60f) (bKD 0x1a933693e93e5a63c24d4a92f3009498953111a64856634f9d3b3469960a025321f08ed66c369b8de703ead778fae7d04de27cf2c5d788be678e27c3d797095cc3f0c3c8da5870bbb89c8e61df27fcc499e7e99ffa11967d1e99f679ce5d6fa2853ca6dce5df14d8e9aa62295bc8a541a27d1767e3ceed40f1696f7420144294a32c95961694202112834b3ba9d8ee783c9e8f67c3e9f8f07cbd2c8480857f0e7c886021112f52c17008245241588efe8040a0900fe86a8b29c062bf068442840184984ca380c55e190e884490079a500753e29168d202ef4d80ea7c706e37d1d830ff9af9c5a3162f9f040bb07d38931d5033225f2e488e7c1f88c3d51e3c702df8942e9b0431c206147140c88f20914924d28954b25d3087f4ef0fcaf65f8a96c84f22213cbd10f7d257c4c05f69353e15e8af35401845f17ccc470804470929b1a15447fdbe5aa43e5e55db6a35c23208304fc3d30680953f3f07ebf5b87edc2f748aae9c78b5aef783e63ae3d9ba6e68570a47ea4a93c473e9710d373f83defdee759ce94ede3da4e55ce577bc1cce7f1f94e0f723d9f31ce3c3e4fb1e14f3f61212f987d3e9385be1fa9c7e415f6f81dbe6ff073380c475393583faf870762120870784ffcbe5b312d2744bc5eed71f4c1c6c81d57135d5d2c5e38d270f4b87234e4c358c513d1c3c64657233cecf5741804c785111e007861e216965288b20c8b520a125e028182347cfc0ffff14be483e3f41cfdf27d1f17c4f5bc61183c1e279082fb20e9073085e0d8b49707a3e8be473c7f64c13468c5d45fe1fe9384b7b87e80e3ffc2f74f71f703f07b10f32e7212301e2ec5ec4fc17481d501c933840721205ce3606651943887887dc477b11ffcbfca64c2d06c8c7c11e30278b04793fa39d89918d3c9f0203e607c9c26c395018cc9b034142f05e8860c346342208ef0f83cd6e92febb633a98068a2085bac082361e1388f008f314410762188d30144e050f846088182681b1009016a1e3be27fcf28da71fde3fe96721d6729cb317a5c7b7e33323c648f794acdea972f19a429a66f1bc7391b33b9a1e2ca0ef0bebe7aa590901097e2c2ba625d10c042225af4581701698fe1fd72ea878bf91e9fb6ca4c84327f0c8e1117e40230c514310c475c0a1d08c110304d02b4510090149ffe1fbf2ea878bf91e9fb6ca4c84327f0c8e1117e4022ac514310c47540a1d08c110304d02b4510090149fe3c1fa796aa1f2f2aedb51ae1190419c7a60d0129cf8040a49c88445ccd024f08848268680f1ee3c1f8f96aa1f2f2aedb51ae1190419c7a60d0129ce7c7ffd8fa04de27cf2d745ea382eb3c513e1ed3149731259a410791b3b21e0c3253e2208e3f03effa500e7a3e0424af971672e94201429016d44050171dff2d89aa879379736d47802a10204f8fe0d0119cf0146614a0cd2809c8e2a47b01900d9bf00998a410e8844d31713088240824e6e8090121af60faab127c1f8821e06149c7a1024060a2461e1308ef0781d73e63c5619c0704e3b8c0d19fe14dd20471d8f27484084504d7cc08145201188e785e07aa590901097e2c2ba625d10c042225af4581701618e7ca19ab70be7d3de47b7e6789518667a61097e38be7d26c11df95b93e7965cbdc5f9b72792e2578e3d18552af46d1a713c61e85e802098a2822188ea8e2088182681b100901116e3e747cfbefe04f27cf2cbaf72cb451bed3cae2ad34aea28f46ddd1e1b95e9c2c1a0329b10cb85e0329a0d93f28628740a3be0e445201788e7145f3d823bf2b727cf2cb97b8f6dc9e4b896e3d18552af46d1a713c61c94e5f)))) (uLB 0xe0a57f3c2553263c38f4f57d99b3812699a30fc79f63d06274444453e39bb40f)) (jU 5345821 0x5de7d77d04de4f9e5975e22f1f5ae8d7395c25732e3f8861e8dafe4f9))) (d 152 (jU 7478173 0x3be2772274624e5c53eeb851f1914f4815e47c75c2794073a02f25e67dba49bbcf0f443) (jU 7379739 0x67f9cfd9f89489d0592734676229fc0981f612e0e1f889f9a4e23c87c8997e91))))))))) (uJn 0x1faf7e2f9ebc9f9f2e5cbcf7f0fd75e8cfcb27f179abc022734e9f1fe4cfe39126c9d1))) (uB 0x5410089)) (d 152 (d 84 (d 101 (d 96 (bKD 0xb81fbfdccaa7c54da54a747c1180040a30c084475b3510dbd786c956b0d41124941d478c7a3c11d0a354ea3b5640af13e43565dc0573ea423c84dd16c3100e210951c1a3954f574321acc80c4354a8eb484244114ae2b20e035322608f321fe77dbed14c6e15410fdf488e87f922f824a8588655b16ccb922790511b1b0f847644d26c7fddf1fa298dc2a821fbe911d0ff245f04950b10cab62d997244f20a236341e88e7e27464f8420d85e1f8d0f84ec7cc2fe19f0f48cc39e30ca9c472e2be60c237302088f3fbe7eba2a02184f82381909c0be0d84f3a180b91c1018297c27d387c20e4462c2088e79e7ebd0c9d421a7c8e3249c5f13649e7a1c06e4b901c165f14fab8e0e4142c1f88f044348663234eb846089c8b1f2f056d817984c4ca4c382f646d65c84999721eb1e11) (d 97 (uS9 0x3cebc7bcf69482228e06731b85412ab019bc523503b7b416103f80c06677449bdf7) (d 98 (uAR 0x805482208e) (d 112 (d 156 (uak 0x1b33fe5c257f2fecbc06328f0732792f923e39c448e906313f63a13218343a14791e67f15cc2d1) (d 157 (jU 6361884 0xee37e73e77ac279cbf179f652fe0566dccf0bb0d1d47a3dc4688f383e43c) (d 91 (uaa 0x21fe71f9f5b2b4b1b127d77ab191279304435d1b17782396073801791794fbb45343df463) (d 158 (uBl 0x2006051b) (d 106 (d 159 (uBT 0x4030aa72c23896402118c8a4e) (d 103 (jU 4234008 0x17bb8478a9e24990a6ad04a5222407e15887e10cd80ad297) (d 102 (d 160 (uUw 0x1eefb7e392f2e53b48f9c0704139d07e) (d 117 (d 161 (jU 7476127 0x387f899788cfdf04fcf972607a7de4cd72466212461ff29e11a407c1122247846e0fd8b05c8a9) (jU 7480095 0x2f02f7878bf5d054496f8b0a9142a1272272b128c9cc00aa50d8142c32942304f820d94dc0dd583a1)) (d 118 (jU 5282461 0xb88dfe971cd23014157518845033c5703904c118ce83455c31) (d 122 (uSS 0x11b5f7c53f8902126968648b16212c446108536015cee3) (d 120 (bKD 0x3ca88c8a34f83f4fb7ff7f97647c94a48c9937a4ea4cdc893908fe449c48c99dc470dee4e20f8adb4f09f6449c8a2efd206d0f4e6fde7e98ab72f1ea44d28fe9381786c4a569c2561e4d42e87236ec1c44a684311e943812fefff9e7e54f3cfd934635c9fbc999f048032bb1e0c619d87c3f75e136ed384f6093224bae2c04bb7fffd9ef2527bfd2e622d288d8623f6228fc096481506a45a7f361a12ccffc104452e2588ed3f02fa6477c8eb9a9468b55d5142c80cf45714605249439d4464f875860a336382108ef89e5f77bfe2ef4239b9046e3137990c086a2b039948e27d44862a2c0c9b0ca91238acee2bb072227b9edeef7f83fc3de84f33498ccde64f531258396c24471da846624f1310181065f1991c527b15c0626b9e0d) (bKD 0xa31f2bb65c12eb9a9468b55d51e2c6834a1fd15c512752873a88c9f0ea458828cd8e88423d31ed507d3faa500824ac0bf4c46264701d13c0a110a10061261328e03157aa7d6d33e0af529c2f104b53a786271cd62353098813b8f07a426711be1c66282809ce08823b22b50c8f5b8bf84f1fc38b4137ebebe95317e979afa8048768f1afb991850820121b0a9f95944187d5ae45a3480bbd3603a9f5e8e5807e0a0e7fbe7cf4e3c5aa75c4996342255a3c5382251a102030711d8ee8c3b4dc85d0a5d4882380d85ec120934a2c4539dfc7c577dc66bafb41f4219bf46807a2490da3b0c2e0920a3262a1c08f64b35a2d53266d8cdb8b84b48fe79f8945a1448305096719412c514190060c611823f059b2aa01448c6c4111d5381f9afff9490f6d23ec0723e022036021236ae5a8051a3130c44720026a502ad1b0361770d1bf3dcc45cce0a0e00e04552030ab8d08847100432fd1f062ca2a0c47209290e8a07a0f47fe71e7ffda9df3fd713e7962e9ee59627c7cddca708bc3c90407a72364f975e2f8ddcbb41864a804f11dfdfdda65e3febc27e7cb9307a7de4cd72466212463fe53c23481f04488333c46e1fb161722a41c84c7c5311d75fcf25cbce9f986162c6588e0884041f6fe109152081f70385382b080a20dc8b294a72182581df8b7fbf6f231f784f9e51c5d5ee594789e1f2b957075a0f2771c084e0fe1361f370de2a91b41c64c7c5211c5abcf6475fe7e8e0d23fb995cc5c95c81783ddb9a5c96093d91783020293d726e61724b0c9515a1eed73122c7ad462c697e8b056242406c847111c7f377f57929dbc7fcba71e28f55d71628e80f15f8ab81d38ca4e1c06239f4623f4dc1bdc23641c66c7c5311f08b93efe8f2a866a01ef003cc8884078082a85a0144ac442f11c767d391df8fecad2c6c5d57ab15172213c4ac578b180b2445e3ced14ccfc3c84a0c1886c744a11ea9e3ce7c49c7877d958a549d94a609950714fd4c8522d62876b091de8932080353a2088ec8ab08d2efa7e3a3be189f1aaad570895c91640675cae1724ea2e388e4f9f0ea458828cd8d88c23d605f3f0f3ebfee89ede8e2e6a51a24f5dd5327947e4a8bb8a34c9e1184f75108b94366e0dd12a23644f7ff04b9fefdcf2a866a01ef003cc8884078082a85a0144ac442f11dd3ccbbba746fcfdab13b365c5d3d654ba2271565396605a4135e787d89a8ff8f42a03c1884a784d11fe0f787c6b3a18e98e8b8fcb784678ccf281ed10c1451cf44770c1446c6c3b11d7a3c65ed1fc4810a6ad062911203f0ac43f084602b3a5c1026c603511e7efa3fae54bfc17dd5495145409f3ba5193270833a8bb823200a7016362a6a846d75d004441c86c7c5111e310170a6c097dcfd5c74fbfaf23e584d96538bb799253c0b15b2dc22a0791618306232785cb85c5d1a41864c784c11c6b37efe5c7fae13e796483d3dcb2d1404fca708b4111304032711b0fd142f49741864c744811d2a98c882380a21e9c2f1aedf0ffea97227b7a3d8aa2993a27564a64f147e24a360a2a64f08c27a390da9b837424a3a2273dff1dde77d799a0ef44f3349abcd3d4c52c1cb612238ed423314f1310181061f9c526715c0624bce53)))))) (uJT 0x3c3e7ce5ea71fc0a56670254e5660b33a2e53f3)))) (jU 6429470 0x75bef9ddf95ed2c6c5d57ab1465c6c212d04ac578b123a5f3b45331b1f0f2122171)))))) (jU 4236055 0x5e7f3d152f38c90c275b946718249e1b81de185e7206be))))) (jU 4234010 0x5f2e54b9cd2313dba89c9d44f946e0ea708c5ee8358fe91)) (jU 3185563 0x2e17b0a624086b6831902788362430042ec9350fc81)) (jU 9640862 0x83e077d13131d3a263925107760ca07f8c40f360d139f8323f84a5291242a4a8491e3883f7c1f265191))))) (bKD 0x2e978be5504adcc0541aef4ef0b93ce98e69e481e0f988d8638238251a99e8788e96988288dce87623cc083feef8be89898e9d131c92883bb06503fc62079b0689cfc191fc2529489215254248f1c4477c99464424c6c785a11df9efbe2ff14e8c5397171f3ae147c645c905c23c8f8d71e2868b7dba49b715d0c1886e6c4811d07883ebe2f992463a744c724a20eec1940ff1881e6c1a273f0647f094a5224854bd0923c71477c994644549fdd6517de42bfaf27e7cb972f40c387ebaf4686514340179abc7949c78f8ff26e8cd49344e888cc3b0988d4e4258a30481c1b1580c17020102c22410880e16055ce271c4314e4290e2779e4f9a540753b1dcb47a5b87f33b31fd78c242529d1c5cfc1fe71e166e2e268ccb0332811d91cdcac7c23b51a0fd801886e704e11cf99d643ab05fd7145eb5572c50c224f04948cfb2c611c1046e583411df2007defccaf2e6c0b01e00e0409e88d4204e0014408542e11cbc2477dcde3d72eb8bad9d2ebd9e186d5ca561ece38617c722ec3c369bc462ff3b91d7a715eed6c2c5c1fab0b2bf8b87838d829269a1838180be59d91dd4cc4399fe17d169a3f2b32f1ad1ae1190419cba60ce802597c7f573e575718be6ea55d38f165c8b9a3bd317db93e1b9a05c61e1cf819264f11d88eec1f9cc4b95e6c752d95c0993efaf89fd11d6915b9608507a8215f14304608430410005c8e11d50c1046c743d11cfc2fe7f49d682bc1092ba8b8972e42e942014290165ea009c001868c583a11dd9f4c7ef91eaa29a3162d57246f0459011d73417241710503381870f11c88ed8e88c1466c7c4b11cd7c17e48fb95180c44749111c951dc467b8a9960a6339980cf542116279c62e7147caa8c4891ce36f34f4c51f2908a968fc8bc0408d680191c7275b919223993c348fc9347707e7461bcc9e727ebbfd949fc1d185b97f08d87c46d1b71f93487a6f5c3c1c448744511edd345c69c64e3fa0a70b83bc0e6af2bf358b4e0e298d63592a5a01eca72992634832552aaf6bf95996af498a11b96fb5c91d044d00b588ae0ab81a7cc481bb673c069b904267056847204082792c4369ccc81a422e4d158aeb0640851cdce8c4239773d5f3b7278f0fc231d4072455509da788a0bc1c79c87106409e9d0ba44ae418380d8b89023ba35)))))) (bKD 0xb72f17cc0986f13921f3da44f64527a6db4692e93d1cc5aaaa5528507926bec58e8beac148300dcd08a23f1eebe2740d14e9453911b133662074646c90442be8b30943f41417ec524ec3b8310dcd08e23b71bdf243e7b489ec8a4f4db68d25d27a398b5554aa50a0f24d7d8b1dbeac148300d0d88c239bec7ae880d0b84c8a33108ac4679040b4522b220869a3909390483330a24d7c0a047362288efc7e01565cd95324c1091a083334a44208247221388e0b))))))) (bKD 0x1440cb05c07ee19a2721b283c0403c08d41b13108a87b711f2f9b1a00a4828713c804423913930500fc6411c80502a839050a2a9a2cc34088394dcd89223a91587f83c1c8b706961e3ec6189eae19eb9abc65838961ede5cce8620c437301d88effc1ce369f991c1e3d938e3f1fd8d3051aec4f74e93e093df49f07ef11464a38e38fdbf09fea3c212637342b08e2820b))) (bKD 0x195458522d8f012062f18ecf174e06fae22b6a6a712bc479336ae787028c8c287ce077c4161712992830090e08e23b577e3f5f8cb8bd7e974bd4bcd3ea7e97897c704a7dfce68415512c86f63aa0804480ea78312c41a1186822152b0122e150a88ab1b2938586201884472382450c48a68e150421fd7e508834230a8140232988122e15214854f32938446480510022103928448a67a150922207f29e0182d1b99f5a9e19f5e23558bc4ea7a4bc5ac19b0ad5e798f3187040f9e1af8a99933221d6f84859080c30282844b4645028a24424087994848221555e0c4b168ee33d58cf2629eaf08cab0bc2729d4ac55606360acaf666618381013d9a27d161a188310d0f89c238ad08834230a8140232988122d810290a42a7904092106c88c96480c860e4a112299e84c2489553ca2c2584b17e2f4e2bddad858f9da3a98a3e3646222a28280c0bd2fcea5f9986b4f94f4cbf3497d2a88b8f28a121af11eb310474ca690d2a60fa10908aa2f8a70a9ca48efd01d0954bc3848592c3192d084a2220a7992e460e51e21))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,⟨r6,r7⟩⟩,⟨r8,⟨r9,NG⟩⟩⟩⟩,⟨⟨⟨NZ,⟨OI,OZ⟩⟩,⟨Pc,⟨Nu,Qg⟩⟩⟩,⟨⟨OP,⟨LQ,Oc⟩⟩,⟨Ot,⟨O6,PM⟩⟩⟩⟩⟩,⟨⟨⟨⟨Oo,Pr⟩,⟨PN,⟨VR,UW⟩⟩⟩,⟨⟨Qo,⟨PT,My⟩⟩,⟨TS,⟨NA,Vo⟩⟩⟩⟩,⟨⟨⟨Vg,⟨WK,yk⟩⟩,⟨VH,⟨Sj,XZ⟩⟩⟩,⟨⟨Tw,⟨Rk,RC⟩⟩,⟨Sl,⟨PZ,Oe⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Rb,TM⟩,⟨St,⟨Sx,r50⟩⟩⟩,⟨⟨r51,⟨ZM,r53⟩⟩,⟨Yh,⟨Vh,Ux⟩⟩⟩⟩,⟨⟨⟨r57,⟨Zy,ZF⟩⟩,⟨Wi,⟨r61,lS⟩⟩⟩,⟨⟨r63,⟨r64,r65⟩⟩,⟨r66,⟨yU,iW⟩⟩⟩⟩⟩,⟨⟨⟨⟨kQ,oL⟩,⟨r71,⟨r72,r73⟩⟩⟩,⟨⟨qJ,⟨Zt,lG⟩⟩,⟨r77,⟨wB,r79⟩⟩⟩⟩,⟨⟨⟨lF,⟨r81,zO⟩⟩,⟨r83,⟨r84,r85⟩⟩⟩,⟨⟨r86,⟨r87,r88⟩⟩,⟨r89,⟨r90,r91⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r92,r93⟩,⟨r94,⟨r95,r96⟩⟩⟩,⟨⟨r97,⟨r98,r99⟩⟩,⟨AEd,⟨AUs,Adu⟩⟩⟩⟩,⟨⟨⟨AeV,⟨AZq,Af7⟩⟩,⟨Ajv,⟨AcF,AmX⟩⟩⟩,⟨⟨Ak5,⟨AcP,Am3⟩⟩,⟨AeJ,⟨AlZ,Ar8⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ar9,Agm⟩,⟨AuN,⟨Atd,AuO⟩⟩⟩,⟨⟨ArY,⟨A4U,A7h⟩⟩,⟨BDD,⟨BDE,BDF⟩⟩⟩⟩,⟨⟨⟨BFQ,⟨BFR,BFS⟩⟩,⟨BHe,⟨BKV,BKW⟩⟩⟩,⟨⟨BKX,⟨BHf,BHg⟩⟩,⟨BKY,⟨BMv,BMw⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨BMx,BPq⟩,⟨BPr,⟨BSw,BV4⟩⟩⟩,⟨⟨BZs,⟨BeH,Biu⟩⟩,⟨Bnq,⟨Bnr,Bns⟩⟩⟩⟩,⟨⟨⟨BtI,⟨BtJ,BtK⟩⟩,⟨B7C,⟨B7D,CE9⟩⟩⟩,⟨⟨CFA,⟨CFB,CFD⟩⟩,⟨CPA,⟨CFE,CPB⟩⟩⟩⟩⟩,⟨⟨⟨⟨CFF,CPC⟩,⟨CPD,⟨CFG,CPE⟩⟩⟩,⟨⟨CPF,⟨CFH,CFI⟩⟩,⟨CPG,⟨CPH,CPI⟩⟩⟩⟩,⟨⟨⟨CPJ,⟨CPK,CZ1⟩⟩,⟨CZ2,⟨CZ3,CZ4⟩⟩⟩,⟨⟨CZ5,⟨CZ6,CZ7⟩⟩,⟨CZ8,⟨CZ9,CaA⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def bKE:=XO d (fun i=>[JAw,JAx,JAy,JAz,JA0,JA1,JA2].getD i JAw) (fun i=>[(uTp),(uDW),(uQc),(uCQ),(uQd),((fun t=>jU (t%268435456) (t>>>28))),(uIf),(uNt),(uHi),(uFo),(uC6),(uM0),(s 4 13 27),(uFg),(uIt),(uLC),(uFG),(uAR),(uAz),(uXB),(ubA),(uCD),(uUC),(uMy),(uan),(uA5),(uDL),(uM4),(uFb),(uDD),(uOk),(uFl),(uBr),(uJd),(uER),(uSW),(uOF),(uJ2),(uA4),(uDd),(uLe),(uI),(uHI),(uET),(uV1),(uEe),(uRi),(uAC),(uXX),(uPU),(uNP),(uHr),(uDw),(s 4 10 27),(uFt),(uXx),(uB5),(uG6),(uOQ),(uA7),(uA0),(uLj),(uCN),(uBB),(uAT),(uYZ),(uYw),(uG3),(uao),(uV4),(uF0),(uEQ),(uMs),(uIb),(uU9),(uJs),(uEt),(uVK),(uDU),(uOz),(uB),(uLh),(uHz),(uBn),(uHe),(uB1),(uDC),(uBC),(uAg),(uGh),(uAh),(uBE),(uXv),(uUw),(uEI),(uKc),(uRE),(uDZ),(uX8)].getD i (uTp)) (uTp) 8 3 7
theorem Sda {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd:ℤ}
 (r0:AFD x8 Nb KW)
 (r1:ARU x8 Nb KW)
 (r2:AC6 Nb LH)
 (r3:sX Nb LH)
 (r4:0<=Nk)
 (r5:AWr Nk TG LH x8)
 (r6:bZx Nk TG LH x8)
 (r7:AC6 Nk MJ)
 (r8:sX Nk MJ)
 (r9:BI3 OV Nb)
 (NG:BRA OV Nb x8 Ms)
 (NZ:BGO OV Nb x8 Ms)
 (OI:Bdk PK x8)
 (OZ:iX PK OV)
 (Pc:BGR PK x8 OV)
 (Nu:AyO Mq O9)
 (Qg:AGY x8 LS)
 (OP:ABR x8 LS)
 (LQ:AFD Mq Xa LU)
 (Oc:AGY x5 Kp)
 (Ot:AGY x4 KN)
 (O6:AGY x7 La)
 (PM:ABR x7 La)
 (Oo:BC2 x2 x3 Ku)
 (Pr:BC2 Mq Xa KV)
 (PN:Cz7 Mq Xa KV)
 (VR:ABR KN KL)
 (UW:AGY Kp MI)
 (Qo:ABR Kp MI)
 (PT:AGY La MU)
 (My:ABR La MU)
 (TS:0<=x8)
 (NA:0<=1+Ms)
 (Vo:Ar3 x8 Ms RG VX)
 (Vg:AUk x8 Ms RG VX)
 (WK:AFD TG RG Mq)
 (yk:ABe TG RG Mq)
 (VH:0<=Nb)
 (Sj:sX Nb TG)
 (XZ:BC4 LH Lr)
 (Tw:0<=VX)
 (Rk:APf VX)
 (RC:0<=Xd)
 (Sl:ARH RG x9 x0)
 (PZ:AXK RG x9 x0)
 (Oe:AFD x1 x9 NJ)
 (Rb:ABe x1 x9 NJ)
 (TM:Bdh TG Nb LH x8 x2)
 (St:ASh RG Mq x8 x2 MJ x1)
 (Sx:WB Ri PK)
 (r50:AV8 Ri x3)
 (r51:0<=Mq)
 (ZM:iX VX O9)
 (r53:WB VX O9)
 (Yh:0<=TU)
 (Vh:D50 Nb Lr)
 (Ux:0<=3+x3+Lr)
 (r57:ATp Mq Xa)
 (Zy:Ap2 x5 Lr x8 x2)
 (ZF:AyP x5 Lr x8 x2)
 (Wi:Ahc x6 RG Mq NP x8 x2)
 (r61:AmT x6 RG Mq NP x8 x2)
 (lS:Acp x4 RG Mq x3 x8 x2)
 (r63:Af4 x4 RG Mq x3 x8 x2)
 (r64:Abo x7 RG Mq Xa x8 x2)
 (r65:BLT x7 RG Mq Xa x8 x2)
 (r66:Aa4 x6 x5)
 (yU:ATp x5 x6)
 (iW:ALU x4 x7 x6)
 (kQ:ALU x6 x4 x7)
 (oL:iX Mq NJ)
 (r71:WB Mq NJ)
 (r72:iX VX x0)
 (r73:WB VX x0)
 (qJ:Bbf NP TU RG)
 (Zt:CYJ TU NP RG)
 (lG:iX Xa Xd)
 (r77:WB Xa Xd)
 (wB:FPT Lr TU x8 x9 RG LS)
 (r79:ABe Mq Xa LU)
 (lF:sX x5 Kp)
 (r81:sX x4 KN)
 (zO:sX x7 La)
 (r83:BT9 x2 x3 Ku)
 (r84:B6D KV VE)
 (r85:Avo KN KL MD)
 (r86:Fy7 MI MD KN MU)
 (r87:0<=33+10*Lr+(-7)*NP+(-1)*TU+2*x8+9*x9+(-7)*RG+4*LS+10*Xa+5*VE)
 (r88:0<=12+3*Lr+(-1)*NP+(-3)*TU+(-1)*x8+2*x9+6*LS+6*Xa+3*VE)
 (r89:0<=44+13*Lr+(-20)*TU+2*x8+12*x9+8*LS+16*Xa+8*VE)
 (r90:0<=27+9*Lr+(-6)*NP+(-2)*TU+5*x8+25*x9+(-14)*RG+4*LS+27*Xa+3*VE+4*MD)
 (r91:0<=66+23*Lr+(-17)*NP+14*x8+90*x9+(-51)*RG+14*LS+161*Xa+10*VE)
 (r92:0<=-5+(-1)*Lr+NP+(-2)*x9+RG+(-2)*LS+(-2)*Xa+(-1)*VE+(-1)*MD)
 (r93:oW LS)
 (r94:oW KV)
 (r95:oW LU)
 (r96:BA7 KV)
 (r97:vL KW)
 (r98:vL La)
 (r99:vL Ku)
 (AEd:BiC KL)
 (AUs:oW MU)
 (Adu:BA7 La)
 (AeV:CSw MI)
 (AZq:AOl Ku)
 (Af7:DHQ KL)
 (Ajv:BA7 MU)
 (AcF:Ar2 La MU)
 (AmX:Dq6 MI)
 (Ak5:(0<=10+(-1)*x2+x3+2*x9+LS+(-1)*KN+2*Ku+2*KV+KL+2*Mq+3*Lr+RG+(-4)*TU+(-1)*TG+Xa\/0<=-11+x2+(-1)*x3+(-2)*x9+(-1)*LS+KN+(-2)*Ku+(-2)*KV+(-1)*KL+(-2)*Mq+(-3)*Lr+(-1)*RG+4*TU+TG+(-1)*Xa))
 (AcP:oW KL)
 (Am3:Aag Kp)
 (AeJ:BNr KN KL)
 (AlZ:Fya Mq Xa KV)
 (Ar8:vL x0)
 (Ar9:Aag La)
 (Agm:Aag Ku)
 (AuN:AOl MU)
 (Atd:BAI MI)
 (AuO:vL KV)
 (ArY:Aag LU)
 (A4U:vL MJ)
 (A7h:Bkc LH)
 (BDD:FPM KW)
 (BDE:vL LS)
 (BDF:Bkc TG)
 (BFQ:Bkc Kp)
 (BFR:Fyb Mq Xa KV)
 (BFS:oW RG)
 (BHe:D56 x2)
 (BKV:Azm LU)
 (BKW:CSp x5)
 (BKX:Ckb LH)
 (BHf:BAI Ku)
 (BHg:(0<=-16+(-1)*KW\/0<=15+KW))
 (BKY:AOl KV)
 (BMv:HpW x5)
 (BMw:(0<=-38+(-1)*x3\/0<=37+x3))
 (BMx:CNs x1)
 (BPq:BgE MD)
 (BPr:BXh Ku)
 (BSw:CSo x7)
 (BV4:BnK MI)
 (BZs:GlO x5)
 (BeH:FPR Lr)
 (Biu:Gk9 NP)
 (Bnq:Bkc Mq)
 (Bnr:A3c MU)
 (Bns:BNr Nb LH)
 (BtI:D52 LH)
 (BtJ:CD8 NJ)
 (BtK:I6P LU MU Mq NJ Xa)
 :False:=by
 exact Gap74.uci (jYb x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri TU TG VE VX Xa Xd)
  (PjV (l (q (a (a (v 8) jVw) ALP))) (l (q (a (a COt jVd) ANQ))) (l (q (a DTo AL3))) (l (q (a jVw ANR))) Bkr (l (q (a (a (a jVa ARJ) rI) (v 8)))) (l (o CUC (q (a (a (a jVy ALV) tZ) WI)))) (l (q (a C1w Agh))) (l (q (a jVy Asx))) (l (q (a H8v DtI))) (l (q (a (a (a GzP BN6) WI) jVV))) (l (o (q (a F7L DT0)) (q (a (a (a (a (k 2) jV1) A9U) (v 8)) jVs)))) (l (q (a Gy1 WI))) (l (q (a jV3 jV1))) (l (o (q (a (a (k 3) jV5) (v 8))) (q (a jV5 jVt)))) (l (o FT1 BwD)) Ee4 ENt (l (q (a (a jVf Ae9) AVG))) (l (q (a (v 5) AWd))) (l (q (a (v 4) AVF))) (l (q (a (v 7) AYs))) (l (q (a B63 AW4))) (l JXV) (l (q (a (a jVf Ae9) CT8))) (l (q (a (a GyF ATs) CA3))) GzZ (l (q H0W)) H0X (l (q (a jVc Ahn))) (l JfS) Asy (l (q CmY)) (l (q (a (a (a (v 8) jVV) Bs3) AYV))) (l (q (a (a (a WI jVs) Bs4) APW))) (l (q (a (a ALV ARI) Aun))) (l (q (a F5Z Avu))) Bij (l (q (a jVw BXs))) (l (q (a EfP jVX))) DTv (l (q F7E)) EN8 (l (q (a (a AL2 AM2) jVj))) (l (q (a (a ARI jV6) (v 0)))) (l (q (a DI8 BI8))) (l (q (a C1x BMm))) (l (o (q (a (a ALV jVw) tZ)) (q (a (a (a (a jV2 ALV) jVw) WI) jV8)))) (l (q (a (a (a (a (a ARI jVp) (v 8)) (v 2)) jVO) (v 1)))) (l (q F7H)) (l (q (a Ds3 AkV))) BGX (l (q (a APW jV4))) (l (q (a AYV jV0))) CZe (l (o Bs2 JXt)) (l (q (a DgH jVX))) (l (o BUJ D79)) (l (q (a (a (a Aie jVm) AMU) Ak4))) (l (q (a (a (a AdO jVX) AOQ) A5t))) (l (q (a (a (a (a (a Adp ARI) Aun) jVu) AMU) Ak4))) (l (q (a (a (a (a (a Adr AL2) Avu) jVz) AOQ) A5t))) (l (q (a (a (a (a (a (v 4) ARI) Aun) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY AL2) Avu) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) ARI) jVp) Ae9) (v 8)) (v 2)))) (l (q (a (a (a (a (a kH AL2) jVf) ATs) WI) sC))) BqB BzY BwE BgR (l (q (a jVf jV9))) (l (q (a jVp jVv))) (l (q (a APW jVj))) (l (q (a AYV (v 0)))) (l (q (a (a jVz B28) ARI))) (l (o DTs (q (a (a jVu CtX) AL2)))) (l (q (a ATs ArT))) (l (q (a Ae9 AT8))) (l (q (a (a (a (a (a (a (k 48) (m 15 jVX)) H0J) AMU) B25) Bs4) AOn))) (l (q (a (a jVp ATs) AR1))) (l (q (a Zx AVs))) (l (q (a jVY ASu))) (l (q (a kH AW4))) (l JXb) (l (q (a CT8 AOu))) (l (q (a Gzc jVU))) (l (o (q (a (a Aid jVU) jVM)) (q (a (a Ahn jVU) jVM)))) (l (q (a (a (a (a (a (a (a (a (a (k 33) (m 10 jVX)) (m (-7) jVu)) ASD) AMU) E1g) (m (-7) AL2)) B26) (m 10 ATs)) (m 5 AOu)))) (l (q (a (a (a (a (a (a (a (a CJR E1X) jVz) (m (-3) AOm)) WI) jV6) E0e) (m 6 ATs)) F7T))) (l (q (a (a (a (a (a (a (a (k 44) (m 13 jVX)) H0J) AMU) F6U) Cfc) (m 16 ATs)) (m 8 AOu)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 27) (m 9 jVX)) H5s) CtX) (m 5 (v 8))) (m 25 (v 9))) (m (-14) AL2)) B26) (m 27 ATs)) F7T) Cte))) (l (q (a (a (a (a (a (a (a (a (k 66) (m 23 jVX)) (m (-17) jVu)) (m 14 (v 8))) (m 90 (v 9))) (m (-51) AL2)) (m 14 tG)) (m 161 ATs)) (m 10 AOu)))) (l (q (a (a (a (a (a (a (a (a AwY jVm) jVu) AM2) AL2) API) Dfm) AUz) jVR))) BqF DTk BXv (l (o (q (a AT9 jVn)) (q C2L))) CZa CA4 D73 (l H0r) ENj (l H4Y) (l (o (q (a Am1 jVl)) (q (a (k 3) jVS)))) ENv (l Mcf) (l Mdn) (l (o (q (a jVr A0Z)) (q (a C2A Ahn)))) (l (o (q (a A6s jVl)) (q (a (k 5) jVS)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a B61 sC) (v 3)) jV6) tG) jVo) AeG) Ae8) jVh) Avu) E1X) AL2) FUm) ARJ) ATs)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a B62 (v 2)) jVP) AM2) jVN) jVM) AY7) Aah) jVi) Aun) D8I) ARI) (m 4 AOm)) ALV) Ae9)))) Dfn E0R (l (o (q (a CmW Ab8)) (q Gzc))) (l (o (q (a (a DJN ATs) CA3)) (q (a (a F6X Ae9) CT8)))) CT5 DtB (l F7j) (l H0h) (l Mgl) Dsx (l F5r) Eer (l (o (q (a CEz tZ)) (q (a CJQ rI)))) (l Gu1) BXt (l (o (q (a CEz ARJ)) (q (a CJQ ALV)))) JXm (l (o (q (a (a H1E ATs) CA3)) (q (a (a (a ATt jVf) Ae9) CT8)))) (l (o (q E0w) (q AL2))) (l JXc) (l H1h) (l Mfd) (l MdI) (l JXf) (l (o (q (a CfU ZA)) (q (a B27 YL)))) EfF (l (o (q (a (k 36) Zx)) (q (a (k (-37)) (v 5))))) (l (o (q (a Eec jVP)) (q (a (k 37) (v 3))))) (l (o (q (a CA1 jVe)) (q (a CZc (v 1))))) (l H0n) (l H2Z) (l Mdo) (l (o JfJ JfI)) (l Md9) (l (o (q (a (k 43) jVm)) (q (a FUQ jVX)))) (l (o (q (a (k 69) jVz)) (q (a (k (-70)) jVu)))) (l (o (q (a CEz jVp)) (q (a CJQ jVf)))) JXD (l (o (q (a E01 ANR)) (q (a jVd AL3)))) (l (o (q (a (k 26) tZ)) (q (a DJE rI)))) (l (o (q (a (k 13) jV9)) (q (a CmT jVv)))) (l (o (q (a (a (a (a CT6 jVx) jVp) jVv) ATs)) (q (a (a (a (a jVk jVW) jVf) jV9) Ae9)))))
  (d 66 (bKE 0x221748a0f31858f5fb46690f271a275387905562124a99b10925751496743c8c1538c1182f1a274d8973623cfc2904864550bd0cc21f34f174327fd7bc65961d6ce2fdbc5e4bfaf4b938b636cd2c99f3787c2f7bc6198b7b3e4124bf5e08af112046647d2642e49e3e0ea79e2ce01639e47240a777520257217259915b6944788a5b9d5f68f2aab05a2ed45e46d8649b65d9e9e82f3b6ec85657b09f34f17419feaf78c5961d6cebe57abe97a2e4e2d8db34593f89e1785ef78c198b7bf804629e2d5e58f076c19b23d08d82769e3c429672a679c2e9291ce5f0a4798c098523649b36478844f878e52422964b20492ebe40244218920288f602b10cb93e8d90f0084ac3a0aa1c9e9a62ab21a4203a870a406149eab1aaae4812092bc3ce869aafe10024362905e7c47af09f001ca7a73348e9d4e54ca54d25109e51e499c204044ba7cf343395e71e218dec26a371bab506ed06c6e4e55a5c150b1a27e573484225b63ba5aeed00601a170f42f6236bbb377c77d61c63e303d8f5d8fee068f4adfe8ea8a4d8a445dafe499bfe7fba781d73a979fefc4c17df6783c41e4e7051d3c083051b1c1079f8e2479266782246a62243ec54e0384163c7123d471c5fc4e21d8cc81f0ff4f93ecb8ef103ddc989a793637a1e13549294a255d23ea3abcf47413d3f1007f653f9f1f3e2fb2e3bc44f0ae4c79c5c9b1bd454d0f45094a255d47d77f0f2ee9bc784f5f88c3bb31394eeb85e6d89a832261c82ac482f2294747826c3a1805b471d1ff2666c26c1947fc1c068684b0bd9c4f93e9ec7c6fb709f001ca7a729f37a753953269f24fe51e4988481c25ff32795e22d2230ded0691393dfae576d9360d131c854f122b4e2a8d71f1343c30167a38d1fe4d4b1389c0d47f838090d89817b5140050473025838809d90648a00eb03998a012c00338c0a7148c05031190dd13909ce5001406768503080a73c5819dacda4ecef72f7507251b94250263d7b060f6265a1293933089926a5945db967d3a7bc5c4a1e65bf12c5f1f5f3c20f107941c1474f020c146c7041e7e3891e4999e0891a98890fb1538061058f1c48f3fc5bc711484f6c4f13c9f8dc385f4c139ea49d124f17a70754932790788fd47a4c4406047fc93d5e24c88a2bb6847ce3c8f5cc878422318d2384447024f7d52d71388d09848133d2e34b7d1df2361d72388d4bfc200486c540bcfaf9e107883ca0e0a3bb832051b6c1079f8e251b1e0891a98890fb153806105b71248f24d316f1c45013c7c1f8f07a5904324364b6c12111d94800c13fc547455f8c2f11c7c3cc1e3f26d08c68f6d593ce13e9cda4d108173a8d2af4a4310ff1e92e316c43150ce719553424894947b69544010094fc418efc7195fc20c6854400bce4928514ba0f2197831dcc9066a969015c408553980a50f25765408925794d041dd291d29a517e230637a68e168252a2705e2fb47955582d176a2f236c728db69d965e82f3f7e1486f16843cba5e163c3b619b479323613b9c790ab3aa63f38ba949ce8f230a9cc1305c8da4cdb6279f851c90b09617a18bf7a3d2baada66ae2e16ae8a6c22a8e65d0102242425fa2e9eafc3509cfa59ea2eb4eb1856940f468f2600214e59a7d783c2907c2865e17ea3a3273174e20d1e8e239148f20d855b48cdc4c41c9cd1ecc5f86c0bd1ec5007c4257ad11e11e08f11f44dcd3ad08e90915cdcbc416efb49ff790787c07ae8e4bc6670d589353a4cae866673a278f2a6730e5732d454470670d59cf473ccf2e5763fe5abf11c0749425d) (d 93 JAw (d 94 (bKE 0x17c80488431240511e728f5545730214f433083c8a4182632265443142412242176166462221256a6e200a93f0e05a930d0b29860919009e8500405218c884d72a804869402c51f130d0b29860919009e85004052188884972a804869802c51e930d0b29860919009e85004052194884972a8075402a4fca1e6d300189d9c9f04f94bc2be95357ca673a22e4b18fd91e8918ceaf0491688f947c96d201c73d87a493e259f91e0932084862e25e1c370593f797c9f93fbc9e7a7c797fa39a7693820213f97395fd1364f5e6ae5a08a2587ee4434de4fe793f127ebbe43b3ef8c9cd27c16ce9e29318ff71f2498a3cd83c97c526424012023f947f2935198ab7cf60fa932dd8a4c04842438f847d82d26884790bf6f7f30dbc6de89f44993e4db6db890dd17071f663ad87135ec6c0c8b88c7963cb87edbcf5eeec470970fcc7063c6445e4bf6fe7dbf1b7e5821df21d9f7c76e6dbe13678f1b98a7fb4f936c49e6273b990d806c13f19f8dccfdb7e7b97d6d96a86e603664f827d82d2687c720bc18774bc73707281c888cf728869d8a2729c8b204a7f03b7e2227f2124861ca4e367bded860a06882fbc814cb0108793c8a0005cf2c2f022487f86c1b23e8a2779d23c948026e5b64ddd4de637018b9b626020a39e401f02cbc0c90e1174430038ac0b17ce17d9f37daf4be2f2fd3725d2f380f69dbd4008fe9d0643b415f9ebda0f4042f88687de4717b3cded74bc5cbe9b25a5c860767b7d00008fd34121bb7cf5d861f00202f8300d0e09017fd9e0f107939c147770640a36d820f3f1c4a363c1123531121f62a701c20b6e2491e4990e38bf89a438f673f27e9cc2fb65f0bf0ca7d3f9faf9b238f3ff25f0c0c4fe5e222269c9f1cba8fc19d890838702c7afa89fc830bed97c2fc337f3f5f36471e7f0660c0c4fe5f048718d93c4fa72e63806464ea2259fe0cfb39fe4fc2fdb2fc2fe1cdfe6b24f95a4c7e61f3f593c10081399cd65d533a727c4fd3cfd608440f4c3647068f168f77d9cff19e17ed97e17f0e6ff35927cad263f30f9fac9e080409cce6b2f199d393e27e9e5db35821103d3099b160efef2a5ba6f4e9611e61dc599b3127dc34f1021372d2249a7d1dde80ee11d0728a181082f18ee1ecf279ec49b1a676a9cbe2f85f2fc2efadc6a69a0942912dce5dec53adde8f10ce72879852c9906780083914b82f485005082842805070b0f4c96416216b9101830bc9601f9bec06d491f3923c923d817c8b5e36cc3662d749233d2470dc2e952a654f854fd241a9d54e0bd12424a9634a95f491e7afed79211582a54bf86a890d0e217a28787d2c8287e4b14b248447652003053d47455f8c2835fecf07883c9ce0a3c51828d0e283cfc7121c5b06ccf0448d4c4487d8a9c070828e41a3d471c5fc4d33cc7a4b8c5b10c54339c6544c13424894947b69544010094fc418efc7195fc3c31ca3d) (d 75 (jU 7475858 0x29c570d5113250a51999c45bc551830a0c0b92a303780f) (d 101 (uHI 0x1ff9be16047234985c7e3f18359e3f23a3da82010145a2d13fb988daa8f) (d 98 (uET 0x1fdef8b0472684e0bc9f9f986b789fa747ea101028e8ea939362b8f) (d 69 (d 14 (jU 10721814 0x6df04cc14723d318734f1e08cf3b6706684d4a014546225968ad5c639d9b11477) (d 67 (uV1 0x987e78b67c844ee324e12656310c09561148362f3231ddc4d21e447) (d 86 (uEe 0x67a785ac27e490088ef269bed671408f1200825e0764e8f85f40a26445133bf021d9488f) (d 11 (d 55 (uRi 0x66b759e14fc18592664d64a4e8d313f3848fb491a91ff456e36a928cac1593096126439549ae8f21ff026b6b1565f) (d 57 (uA4 0x68f879b07b46028b690d79fb932aae4f330d1e676c808ae649eb96e7b2fa2222f) (d 99 (uAC 0x804e2d21212224253d35) (d 110 (jU 12882586 0xe9fc3af827780d40124ef7ca67609ae6c043e61367649ae6103d24ecbc4d34134573b24ef2e4ef1ee9f3ca3f5f49a49a2f) (d 47 (uXX 0x7074fc778faef133c38302499c1a577db44a452bba4c708bcf67b76c9ce09c243f590fe61e5dc70247538a70fc38f) (d 111 (jU 13996574 0x37faf50fd3ccfc4b3c45fc0764d17f73398be5bf9b3963f79a52662f9526261a37e1fb768d9328c0a3173968ce59396517f6d43a8be933a28c8a32f) (d 104 (bKE 0xd6703885056bc6d62e9ec8e1985900226b25140b142c172219b18fa23f8b08b1437256864432c46ec4d8959272c0ae4c51c3104a68630bdc908f9cce8c47d7981f816e035c794bfbcce011c52f9f0d704663c8a9d55354be5bcc2ff8fbc8f6c6a80d51725874daaceab923324664a5fe7a5f4459f0d521aa5e1ec243c4405e3ec29953edeffbd1f9e8651faa637c4797e32ca07c7c9755fd1e5bb8ea54d19b03627b678c7ed96de8f91f28fe78f14e54d1b2365e14824423885fb2beb7f39d397c1b28214b46ca7402df1f10b47913b6c991396c7c0ab658162eb49db22dead2b5ddf459165e2c32ed978b5f3c43cdf86cb8295012d9748862d41b2dfc10cb8f507a41b8d96e845f07fbbdb1d01d17cb93759eb9cb9cbaf365dbf43a43a5e3631e09) (d 114 (d 115 (uHr 0x4781f9f7f5c7c75e3c53eafaec3e53c31ebd2041175c57e8b9e3c7a712f4d6145f) (d 116 (uDw 0x13c3b05e9f8237451a268e462d284d23611d60010bd63d51a3d022d88205f) (d 6 (bKE 0x1acea763b9e0f25c5008601e877a3d88c365fb6d7decf37b5ece5706b6c96972181d5c00047cce7e6934de9eb93d80804734a201806a744f0bdf1a87a95f767376bab2b06470b234b436719196959f9898dd3d6cd0e0a035301e85efa7e3fa090097649646a55864161a148263401844482182049709309482b9fea8110f1399e0511f0081679f06786daa73f1ebe3e2ea5f5c1c8bcb978e15cc4c744bd11a9a78f27b819b3a82a88b3bc1219dbe5b6f7ebef679bdaf672bc6c96972181d5c00047ccebf7a7ae4f602015c301fcdf0e8838a312ecafb67999eaf8be727afbc2e49ee317c4c009e6efa74ae684178652be97d9bf094eb68ad012acc98a508021f15afad3e5385533c48f87c7fb3397c7ef53bd5e2f13add5fc339991c55c3c5e4710083e3f3b9ac6eaf279ca6422117c4d97e29168c46a391e9048a4926944bb2bed9edf1a9e2f9c9ebef0b927b8c5f1300279bbe9d2b9a105e194af2a964bb37da79edf1a9e2f9c9ebef0b927b8cac009e2791be9d2b9a105e19c9e8b845e3d65b8fc353ce658ce218a6ab8a24d8a689912a1b6e0886e6b99835ace4f4c993bc4425c8fc183f970d580352edfc1ab166f2e099234b83322d0810a3442de815244be1e47e2f0bff9e34f9e35c713eaeb32d2279c35d001315cff1c5f4f5420be1bc6e2e129cb47dff27de88ce793d652820ef11e0a2361e1505fc2dfcd938c173e70bab2b25b1b305412543674949318afad3ca8f1e0a035301f05ef0f573eff4f99c27ac1f84c003d3ec479c8e205e0a226261785e365be7a39bd8539f4e2f8f095f54db8ba4883e3c9f8a3e9bc559a9bc9b43423a8eeca4bd7d3dc5da9a5e2a45ea7853cfd6d485e9f5f847b1c51e6f18c6952cd5e18e830bcbf0cc942fd0f03c2b1ac69410c94479539fc6a791e84812a3044e238bf5f1f6fe1d4fd78f16abe9e3e53c31ebd2041175c57e8bdec5e9972850be2043e3c175193457d6691443c09900c428659e10c2e5af8b5f7e7a3ee9e8ae21f80313f9f7ee5f3cbbabd3d56be5abbf34f9ef0c76c5f8626700704b5e3dd5cfcf4cf4fcfa77cf9da8e08e05e169253c3a85e787333cf1ba8e5b007872b3b31dd105e1041e383ff7daed353dc3ebf1f8bd53f4be0ce962f1238f90c88f10080b8dc6629f5ff93de5324120be2740f02204761240511f0684299a7dd97dcf7338dcd64a78b33f8588c9643347a3fc1a1f1f9876b727ac9a77a1084ffc28f81e5a7780067f4020f8c1448e241c0bc8190c80a826904885929144177dd0181100500822948f204147bea2052a4a9290e604020d020abcf02a9a8d0404bbe8e77c3fc3fa73f1ebe3e2eb7ebcd1c99389b8f5f46064f1bfd61e3e3e4f716f6c4c9616366253ae5f83f05e0ff1fc80bc5d17e49a78f1347051213fc20204e49cfdc7c8f6ce0a3642427212c24b9e23f22f81fefee671b97d663fb392c46647e00003e030f93c65723cbc96a0201bc1ec2238e8ef11df4a56207ef118137c01497624dfb1d58ca4dc59e303319923811473c664a54201ad588efa061376f7483a486643037f97c43f223ebeeb71b89afa77d05fc17c9af0b1badd3c1e11ceae277e8a7217c85f2d7e5c487a595cbc5e4f87c9e42e36e54d86b8181a0381b0ac0b0051b8261302201140802900b062090250956c19c2090362235e57) (bKE 0x401d4ee7913e3f9fd7df67cdf6beaf2be3725d2f2c395c0047e57de85c5f4f5f4103e1c9988157cb97b75b655eb68af2d2cc58c22867c714575f29c26a9cfedcfb797af3ef13e713f7116df82f0f9c05dd0010b9cbefe683c9f190417c3ea7d4f2771e36af1db911daff18fc70a2a194f000078f8d8fdd2d4a64cb94080dc1c8cc43a5d158080a55864161b158264110858041182059786211d02da3ea0b)))) (bKE 0xe6743a9dd0487031f1bfa78357abe01a2be50f35ccf0395655c5571acea734d1502a506cafd57e21f2b9cb1544a915f2af8ae62a61f18973a793f729cbf83a60291f13a666a1d38bc90392a26023306670af0c01819c739776ce2bcd4e8a30861b30ce2cc199851cd8f0c817c018f6f79ce4fad5f6802968b23797cc70b10037916701b7d6672fe328b0e219a3c40c1cc75bee8bfe16802968b23788f5918e162006f22ce0337d623b6639897f194587125c24c6c5c4b0bf3f44dfe9f0553e16044f80bd089f337819e11391d193eec57b289c593047ce6cfc180060a41fe61c5191464489f4f89c97920c0830461c587030cc76bfdc518970ecfcf7e0ecc052de2ecccd47670a7a90e54892432d85b34978b01602de4b78fed896f2bcd43b29f91622c76c2db051cd8e0c617bc9714021807a1df0bf5cfffd71c4f4fc6f05a44f386ba002647ec717e688aec20be19def003d6f29ae9fadeb3525887b3816a088207eef7adf2df56f54ca42c501060ebd6811020821718e4e57a758c13c7168044ed2c8602c67795d2c580587a76deb2b8dae573693ac9b4709312981302f64c49d4fde02627ef3272f733d993da7b95d84d87c71d11898b80b85f2645e92e65e45e45e7de4ef756342e42e2f172e781168218920288f80428bc8f75733e3eaffc012147f1645f2f50849c4927c47038e07c2008afa2633afec593e4f9084217c4fb7e5c7be3f39bd37cbeaf2fe0291112fe668190425ed0d11ef25acdb242354161c27c38072df4763dd6193ef95f21c438be2f5ae32bc745e4d1fa3d1fad0d8289a1b4d1822c546bf2b8a85012a34c9853c7bdb4839380403fd8df67b351d390d595871e81405e146253a3605ecf8a23a3b3fc11a9ffe16f007a5bc59e2b7267acece3625b25b898c0be7d1f8300185afa18c58e33b19d8dbc9eb750c1060be32d9ecfcb3f7ff833e012d459f2c8e63f284fe49b926d663984c733e300c4fcbf2cc4cfa67c40e19f4c230be29d8e488f860bf269d4f6bc363802f4d8e339c4ac3dff978958786c62e5d53ba22c045838eccd38cb74c7632dc65b8ab0fc9ce2305e9b1929f245848b0be1eb353a3f05ec783dc7d3e6791fc048a23f9c80c68e8432c91e7a445871c0f88045fa4c44fa3fa3f43e5f22110be2857e77eb9feb6c6e0127b98ca4f1c26eb2938d9547986924cc061a47c26e930984ee4e324fcda6d188c5e28d6e29))))))))) (uX8 0x99b9f12f9a98c2c84e3e6b3499706c7a7e4c344b9b809e5d7060db5670038099868c346e099acbb6eb9709aa3d51c09c127027))))) (d 67 (jU 8589846 0x39e5a1468e4f11ca71c223f32cacd328c768910ac564b158be28ea6eb0f) (uI 0x9c416d55)))))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,⟨r7,r8⟩⟩⟩⟩,⟨⟨⟨r9,NG⟩,⟨NZ,⟨OI,OZ⟩⟩⟩,⟨⟨Pc,Nu⟩,⟨Qg,⟨OP,LQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Oc,Ot⟩,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,⟨VR,UW⟩⟩⟩⟩,⟨⟨⟨Qo,PT⟩,⟨My,⟨TS,NA⟩⟩⟩,⟨⟨Vo,Vg⟩,⟨WK,⟨yk,VH⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Sj,XZ⟩,⟨Tw,Rk⟩⟩,⟨⟨RC,Sl⟩,⟨PZ,⟨Oe,Rb⟩⟩⟩⟩,⟨⟨⟨TM,St⟩,⟨Sx,⟨r50,r51⟩⟩⟩,⟨⟨ZM,r53⟩,⟨Yh,⟨Vh,Ux⟩⟩⟩⟩⟩,⟨⟨⟨⟨r57,Zy⟩,⟨ZF,Wi⟩⟩,⟨⟨r61,lS⟩,⟨r63,⟨r64,r65⟩⟩⟩⟩,⟨⟨⟨r66,yU⟩,⟨iW,⟨kQ,oL⟩⟩⟩,⟨⟨r71,r72⟩,⟨r73,⟨qJ,Zt⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨lG,r77⟩,⟨wB,r79⟩⟩,⟨⟨lF,r81⟩,⟨zO,⟨r83,r84⟩⟩⟩⟩,⟨⟨⟨r85,r86⟩,⟨r87,⟨r88,r89⟩⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩⟩,⟨⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,AEd⟩,⟨AUs,⟨Adu,AeV⟩⟩⟩⟩,⟨⟨⟨AZq,Af7⟩,⟨Ajv,⟨AcF,AmX⟩⟩⟩,⟨⟨Ak5,AcP⟩,⟨Am3,⟨AeJ,AlZ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Ar8,Ar9⟩,⟨Agm,AuN⟩⟩,⟨⟨Atd,AuO⟩,⟨ArY,⟨A4U,A7h⟩⟩⟩⟩,⟨⟨⟨BDD,BDE⟩,⟨BDF,⟨BFQ,BFR⟩⟩⟩,⟨⟨BFS,BHe⟩,⟨BKV,⟨BKW,BKX⟩⟩⟩⟩⟩,⟨⟨⟨⟨BHf,BHg⟩,⟨BKY,BMv⟩⟩,⟨⟨BMw,BMx⟩,⟨BPq,⟨BPr,BSw⟩⟩⟩⟩,⟨⟨⟨BV4,BZs⟩,⟨BeH,⟨Biu,Bnq⟩⟩⟩,⟨⟨Bnr,Bns⟩,⟨BtI,⟨BtJ,BtK⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private theorem D3R {a0 a1:ℤ}:AOl (((a0-a1)/4)):=by omega
private theorem EaU {a0 a1:ℤ}:Aag (((a0-a1)/4)):=by omega
private theorem Eud {a0 a1:ℤ}:BAI (((a0-a1)/4)):=by omega
private theorem K8 {a0 a1 a2:ℤ} (h:(((a0-a1)-((a0-a1)%4))<=a2)):B6D (((a0-a1)/4)) a2:=by omega
private theorem K9 {a0 a1:ℤ} (h:((-((a0/2)%2))<=a1)):Avo (((a0)/2)) ((((((a0)/2)))/2)) a1:=by omega
private theorem Kj {a0 a1 a2 a3:ℤ} (h:((((a0/2)-((a0/2)%2))<=(a1+(a2/2)))\/(((a3/2)-((a3/2)%2))<=(a1+(a2/2))))):Fy7 ((((((a0)/2)))/2)) a1 (((a2)/2)) ((((((a3)/2)))/2)):=by omega
private theorem L5 {a0 a1:ℤ}:Fya a0 a1 (((a0-a1)/4)):=by omega
private theorem L6 {a0 a1:ℤ}:Fyb a0 a1 (((a0-a1)/4)):=by omega
private theorem GeL {a0 a1:ℤ}:BA7 (((a0-a1)/4)):=by omega
private theorem GeM {a0 a1:ℤ}:A3c (((a0-a1)/4)):=by omega
private theorem GeN {a0:ℤ}:CSp (((a0)/2)):=by omega
private theorem LL {a0:ℤ}:AOl ((((((a0)/2)))/2)):=by omega
private theorem LP {a0:ℤ}:Azm ((((((a0)/2)))/2)):=by omega
private theorem LR {a0:ℤ}:BNr (((a0)/2)) ((((((a0)/2)))/2)):=by omega
private theorem HgM {a0:ℤ}:FPU a0:=by omega
private theorem GeQ {a0:ℤ}:CNs (((1+a0)/2)):=by omega
private theorem HgN {a0:ℤ}:FzA a0:=by omega
private theorem HgO {a0:ℤ}:FPV a0:=by omega
private theorem HgP {a0:ℤ}:FzI a0:=by omega
private theorem HgR {a0 a1:ℤ}:CH7 (((a0-a1)/4)):=by omega
private theorem HgS {a0:ℤ}:FzK a0:=by omega
private theorem HgT {a0:ℤ}:(0<=72+(-1)*a0\/0<=-73+a0):=by omega
private theorem HgU {a0:ℤ}:FzE a0:=by omega
private theorem HgW {a0:ℤ}:FzL a0:=by omega
private theorem HgX {a0 a1:ℤ}:CD8 (((a0-a1)/4)):=by omega
private theorem HgY {a0:ℤ}:FzM a0:=by omega
private theorem HgZ {a0:ℤ}:(0<=99+(-1)*a0\/0<=-100+a0):=by omega
private theorem Hgb {a0 a1 a2 a3:ℤ} (h:CAC 1 a0 a1 a2 a3):(0<=-1+a3+(-1)*a2\/0<=4*a3+(-1)*a0+2*a1):=by omega
private theorem Hgc {a0:ℤ}:BgE (((1+a0)/2)):=by omega
private theorem MN {a0 a1 a2 a3 a4 a5 a6:ℤ} (h:(((((((((((3*a0)-a1)-(3*a2))+(2*a3))+(2*a4))-(3*(a3%2)))+(13*0))-0)+(6*a5))+(3*a6))>=0)):0<=3*a0+(-1)*a1+(-3)*a2+(-1)*a3+2*a4+6*(((a3)/2))+6*a5+3*a6:=by omega
private theorem MP {a0 a1 a2 a3 a4 a5 a6:ℤ} (h:(((((((((((23*a0)-(17*a1))+(21*a2))+(90*a3))-(51*a4))-(7*(a2%2)))+(138*0))-(72*0))+(161*a5))+(10*a6))>=0)):0<=23*a0+(-17)*a1+14*a2+90*a3+(-51)*a4+14*(((a2)/2))+161*a5+10*a6:=by omega
private theorem MT {a0:ℤ}:BA7 ((((((a0)/2)))/2)):=by omega
private theorem MZ {a0:ℤ}:BiC ((((((a0)/2)))/2)):=by omega
private theorem Mc {a0:ℤ}:CSw ((((((a0)/2)))/2)):=by omega
private theorem Md {a0:ℤ}:DHQ ((((((a0)/2)))/2)):=by omega
private theorem Mo {a0:ℤ}:BAI ((((((a0)/2)))/2)):=by omega
private theorem Mp {a0:ℤ}:Aag ((((((a0)/2)))/2)):=by omega
private theorem Mr {a0:ℤ}:CSo (((a0)/2)):=by omega
private theorem Mx {a0:ℤ}:(0<=54+(-1)*a0\/0<=-55+a0):=by omega
private theorem N0 {a0:ℤ}:Dq5 ((((((a0)/2)))/2)):=by omega
private theorem N1 {a0:ℤ}:BnK ((((((a0)/2)))/2)):=by omega
private theorem N2 {a0:ℤ}:(0<=59+(-1)*a0\/0<=-60+a0):=by omega
theorem RoO {zF zH zQ zR zT zU zX zY NN za zb zd ze YM zg Ki zh zi zk zl zm zo NQ zs NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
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
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (NA:(zs>=0))
 (Vo:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (VH:BiE zT zk zi)
 (Sl:AYp zg KQ)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (lS:(((zg-KQ)%2)=0))
 (r64:((zX%2)=0))
 (r66:((zU%2)=0))
 (yU:((NN%2)=0))
 (iW:(((zR-zT)%4)=0))
 (kQ:(((zg-KQ)-((zg-KQ)%4))<=zv))
 (lG:((-((zU/2)%2))<=YM))
 (r77:((((zX/2)-((zX/2)%2))<=(YM+(zU/2)))\/(((NN/2)-((NN/2)%2))<=(YM+(zU/2)))))
 (r79:((((((((((((10*zk)-(7*zl))-zs)+(4*za))+(9*zd))-(7*zo))-(2*(za%2)))+(39*zi))-(6*zb))+(10*KQ))+(5*zv))>=0))
 (zO:(((((((((((3*zk)-zl)-(3*zs))+(2*za))+(2*zd))-(3*(za%2)))+(13*zi))-zb)+(6*KQ))+(3*zv))>=0))
 (r83:((((((((((13*zk)-(20*zs))+(6*za))+(12*zd))-(4*(za%2)))+(52*zi))-(8*zb))+(16*KQ))+(8*zv))>=0))
 (r98:((((((((((((((9*zk)-(6*zl))-(2*zs))+(7*za))+(25*zd))-(14*zo))-(2*(za%2)))+(36*zi))-(9*zb))+(27*KQ))+(16*zH))+(3*zv))+(4*YM))>=0))
 (r99:(((((((((((23*zk)-(17*zl))+(21*za))+(90*zd))-(51*zo))-(7*(za%2)))+(138*zi))-(72*zb))+(161*KQ))+(10*zv))>=0))
 (AEd:BZJ ze za zh zo KQ zg)
 (AUs:CAC ze zo zd LO Ki)
 :0<=(((((((((((0+(1*zk))+((-1)*zl))+(1*za))+(2*zd))+((-1)*zo))+((-1)*(za%2)))+(5*zi))+((-1)*zb))+(2*KQ))+(1*zv))+(1*YM)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let oR:ℤ:=((1+zm)/2)
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact SdW (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGD) (LS:=AGb) (LU:=ADj) (Kp:=AGE) (KN:=AL0) (La:=AJZ) (Ku:=AIu) (KV:=ASM) (KL:=ANv) (MI:=AQL) (MU:=YM) (MJ:=zg) (MD:=Ki) (Mq:=zh) (NJ:=zk) (Ms:=zl) (Lr:=zm) (NP:=sZ) (Nb:=oE) (Nk:=zo) (OV:=zs) (PK:=NC) (O9:=zv) (RG:=zy) (Ri:=KQ) (TU:=LO)
   Ar6
   om5
   BBK
   A8l
   A1H
   As2
   Aqk
   Aak
   Aal
   BUO
   om2
   om0
   BGb
   om2
   om2
   om2
   C7Y
   DFx
   CHW
   DFx
   CHW
   DFx
   CHW
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (BeB O6)
   (Aam PM)
   Qo
   NA
   (BHb VH)
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (A3n St)
   (ArX Sx)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (BUP lS)
   (BEJ r64)
   (BEJ r66)
   (BEJ yU)
   (K8 kQ)
   (K9 lG)
   (Kj r77)
   (OB r79)
   (MN zO)
   (OB r98)
   (MP r99)
   (FK6 AEd)
   (IwF AEd)
   (OB no)
   AbB
   D3Q
   D3Q
   DcB
   B9Z
   L5
   D3B
   (OA)
   om6
   DFs
   FtQ
   D3Q
   MT
   om6
   MZ
   DcB
   Mc
   Ivm
   Md
   L6
   Iwl
   (OA)
   C7Z
   LL
   Dbz
   Mo
   FK3
   Mp
   D3R
   B5T
   DcB
   GeQ
   (OA)
   (OA)
   Hez
   (OA)
   (OA)
   (OA)
   D3F
   (OA)
   FKz
   EZ5
   GeN
   HgO
   FK5
   (OA)
   GdX
   (OA)
   (OA)
   (OA)
   He2
   (OA)
   (OA)
   LP
   (OA)
   (OA)
   EaU
   (OA)
   (OA)
   (OA)
   EJK
   Mo
   EJJ
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact SdX (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGD) (LS:=AGb) (LU:=ADj) (Kp:=AGE) (KN:=AL0) (La:=AK3) (Ku:=AJZ) (KV:=AIu) (KL:=ASM) (MI:=ANv) (MU:=AQL) (MJ:=YM) (MD:=zg) (Mq:=Ki) (NJ:=zh) (Ms:=zk) (Lr:=zl) (NP:=zm) (Nb:=XL) (Nk:=oE) (OV:=ALA) (PK:=zo) (O9:=zs) (RG:=NC) (Ri:=zv) (TU:=zy) (TG:=KQ) (VE:=LO)
   Ar6
   om5
   AyY
   A0a
   Agk
   As2
   Aqk
   Aak
   Aal
   A16
   Azp
   om2
   om0
   BGb
   om2
   om2
   om2
   BKT
   C7Y
   CHW
   DFx
   CHW
   DFx
   CHW
   r5
   (AqB r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (Aam PM)
   Qo
   (Bu9 My)
   (Bj3 My)
   NA
   (BHb VH)
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BCJ St)
   (A3n St)
   (ArX Sx)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (BUP lS)
   (BEJ r64)
   (BEJ r66)
   (BEJ yU)
   (BV2 iW)
   (K8 kQ)
   (K9 lG)
   (Kj r77)
   (MN zO)
   (OB r98)
   (MP r99)
   (OB no)
   Cye
   D3Q
   DcB
   DcB
   D3B
   om6
   DFs
   BOF
   Dbz
   MZ
   GeL
   DcB
   IyD
   Mc
   D3R
   Md
   MT
   D3Q
   (OA)
   (OA)
   LR
   D3H
   (OA)
   CDL
   B5T
   FtQ
   BMr
   C7Z
   Dbz
   L5
   FK4
   Eud
   (OA)
   (OA)
   (OA)
   om8
   om8
   B9Z
   BOF
   (OA)
   LP
   FsU
   CXN
   Cqd
   Iwf
   LP
   HfT
   (OA)
   GdY
   Gc7
   (OA)
   (OA)
   EuB
   GeN
   EZ5
   EaU
   L6
   (OA)
   HgP
   HgW
   FsU
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Iwi
   (OA)
   (OA)
   Iwj
   (OA)
   (OA)
   Mr
   (OA)
   Iwm
   AbB
   (OA)
   (OA)
   Hfn
   (OA)
   (OA)
   (OA)
   (OA)
   GdZ
   (OA)
   (OA)
   Hfh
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
   HgM
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Mx
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   N0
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
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact SdY (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGD) (LS:=AGb) (LU:=ADj) (Kp:=AGE) (KN:=AL0) (La:=AK3) (Ku:=AJZ) (KV:=AIu) (KL:=ASM) (MI:=ANv) (MU:=AQL) (MJ:=YM) (MD:=zg) (Mq:=Ki) (NJ:=zh) (Ms:=zk) (Lr:=zl) (NP:=zm) (Nb:=XL) (Nk:=sZ) (OV:=oE) (PK:=ALA) (O9:=zo) (RG:=zs) (Ri:=NC) (TU:=zv) (TG:=zy) (VE:=KQ) (VX:=LO)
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
   Aal
   BUO
   A16
   Azp
   om0
   BGb
   om2
   om2
   om2
   BKT
   BKT
   C7Y
   CHW
   DFx
   CHW
   DFx
   CHW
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
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (Aam PM)
   Qo
   (Bu9 My)
   (Bj3 My)
   NA
   (BHb VH)
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (ArX Sx)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (AZ5 Wi)
   (BUP lS)
   (BEJ r64)
   (BEJ r66)
   (BEJ yU)
   (BV2 iW)
   (K8 kQ)
   (K9 lG)
   (Kj r77)
   (OB r79)
   (MN zO)
   (MP r99)
   (Hgb AUs)
   (OB no)
   DcB
   D3Q
   D3B
   EJE
   om6
   B5T
   (OA)
   Mp
   BMr
   C7Z
   om8
   Hgc
   LL
   Gcz
   (OA)
   Iwi
   LL
   B9Z
   (OA)
   FK4
   Gcz
   AbB
   Gcz
   (OA)
   (OA)
   (OA)
   FsK
   Eud
   (OA)
   Gc8
   BOF
   EJK
   LP
   D3R
   Mr
   Gc1
   N1
   Hfg
   EZ6
   L6
   D3Q
   CXN
   (OA)
   EaU
   (OA)
   Iwp
   FsU
   (OA)
   (OA)
   He1
   Gc9
   Hfm
   (OA)
   FsQ
   (OA)
   (OA)
   (OA)
   (OA)
   Hfj
   N1
   (OA)
   HgM
   FKz
   (OA)
   (OA)
   (OA)
   HgU
   (OA)
   (OA)
   (OA)
   Mx
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Gc1
   (OA)
   (OA)
   (OA)
   (OA)
   Hfh
   (OA)
   (OA)
   (OA)
   (OA)
   Ivv
   (OA)
   HgT
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   HgX
   (OA)
   Iwn
   HgR
   GeM
   Hfn
   (OA)
   HgY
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
   L5
   (OA)
   (OA)
   (OA)
   GdX
   (OA)
   (OA)
   (OA)
   GdY
   (OA)
   (OA)
   HgY
   Hfg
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
   HgU
   HgN
   (OA)
   (OA)
   (OA)
   (OA)
   Mx
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   N2
   (OA)
   N0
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
   DcB
   Cye
   D3R
   (OA)
   GdZ
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   D3B
   FtQ
   GeL
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact SdZ (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGD) (LS:=AGb) (LU:=ADj) (Kp:=AGE) (KN:=AL0) (La:=AK3) (Ku:=AJZ) (KV:=AIu) (KL:=ASM) (MI:=ANv) (MU:=AQL) (MJ:=YM) (MD:=zg) (Mq:=Ki) (NJ:=zh) (Ms:=zk) (Lr:=zl) (NP:=zm) (Nb:=XL) (Nk:=sZ) (OV:=oE) (PK:=ALA) (O9:=zo) (RG:=zs) (Ri:=NC) (TU:=zv) (TG:=zy) (VE:=KQ) (VX:=LO)
   Ar6
   om5
   AyY
   Agk
   BBK
   A8l
   A1H
   As2
   Aqk
   Aak
   Aal
   Azp
   om2
   om0
   BGb
   Ahr
   om2
   om0
   om2
   om0
   om2
   om0
   BKT
   C7Y
   CHW
   CHW
   DFx
   CHW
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
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om1 Oc)
   (Bhm Ot)
   (BvC O6)
   (Aam PM)
   Qo
   (Bu9 My)
   (Bj3 My)
   (BpF VH)
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (ArX Sx)
   (AYv Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (AYv Wi)
   (AZ5 Wi)
   (FsH r61)
   (BUP lS)
   (BEJ r64)
   (BEJ r66)
   (BEJ yU)
   (BV2 iW)
   (K8 kQ)
   (K9 lG)
   (Kj r77)
   (OB r79)
   (OB zO)
   (OB r83)
   (OB r98)
   (OB no)
   Cye
   om6
   BMr
   D3Q
   DcB
   AbB
   D3Q
   FtQ
   FsP
   om6
   B9Z
   D3H
   EJE
   CXN
   FtQ
   C7Z
   EaU
   Dbz
   L5
   B5T
   AbB
   Iwh
   D3G
   Gc1
   FsR
   BOF
   (OA)
   Gcy
   Gcx
   D3F
   (OA)
   AbB
   (OA)
   Hfh
   Ivr
   (OA)
   EJJ
   (OA)
   Iwo
   EZ5
   (OA)
   (OA)
   (OA)
   Hfm
   (OA)
   (OA)
   Iwn
   (OA)
   GdN
   (OA)
   Mr
   FKz
   (OA)
   (OA)
   HgT
   HgS
   (OA)
   EuB
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Iwp
   N2
   (OA)
   (OA)
   (OA)
   LR
   LR
   CXN
   He0
   FK4
   Mp
   GeM
   D3R
   (OA)
   GeN
   Fsc
   (OA)
   HgN
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   GdN
   (OA)
   (OA)
   HgZ
   (OA)
   (OA)
   (OA)
   HgW
   N2
   GdZ
   N0
   L6
   (OA)
 .let WQ:ℤ:=((za+1-1-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Sda (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=WQ) (LH:=oR) (LS:=AGD) (LU:=AGb) (Kp:=ADj) (KN:=AGE) (La:=AL0) (Ku:=AK3) (KV:=AJZ) (KL:=AIu) (MI:=ASM) (MU:=ANv) (MJ:=AQL) (MD:=YM) (Mq:=zg) (NJ:=Ki) (Ms:=zh) (Lr:=zk) (NP:=zl) (Nb:=zm) (Nk:=oE) (OV:=XQ) (PK:=tF) (O9:=ALA) (RG:=zo) (Ri:=NQ) (TU:=zs) (TG:=NC) (VE:=zv) (VX:=zy) (Xa:=KQ) (Xd:=LO)
   EJC
   EZ1
   Ar6
   om5
   As2
   Aqk
   Aak
   Aal
   BUO
   BMs
   BSs
   BHc
   BgW
   Bbw
   BHd
   Azp
   om2
   om0
   BGb
   om2
   om2
   om2
   om0
   BKT
   BKT
   C7Y
   CHW
   DFx
   CHW
   DFx
   CHW
   r5
   (A5x r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (BFO NZ)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (Bhm Ot)
   (Aam PM)
   (BJG Oo)
   (AY8 Pr)
   Qo
   (Bu9 My)
   (Bj3 My)
   NA
   (EJG Vo)
   (BpF VH)
   (AxK Sl)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (ArX Sx)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (FsI r61)
   (BUP lS)
   (BEJ r64)
   (BEJ r66)
   (BEJ yU)
   (BV2 iW)
   (K8 kQ)
   (K9 lG)
   (Kj r77)
   (OB r79)
   (OB zO)
   (OB r83)
   (OB r98)
   (OB r99)
   (OB no)
   om6
   D3B
   DFs
   GeL
   (OA)
   BOF
   Dbz
   MZ
   DcB
   IyD
   Mc
   D3R
   Md
   MT
   D3Q
   (OA)
   (OA)
   DcB
   EJE
   LR
   L5
   AbB
   EJE
   EaU
   LL
   Mo
   Dbz
   FK3
   B9Z
   Iwk
   (OA)
   BOF
   EZ5
   Iwg
   L6
   om8
   FsK
   EJK
   EuB
   (OA)
   Eud
   (OA)
   D3R
   (OA)
   (OA)
   EZ4
   FsR
   (OA)
   Gc7
   N1
   Hfg
   GdY
   (OA)
   EZ5
   (OA)
   B5T
   (OA)
   Gc8
   (OA)
private abbrev K5:=(s 7 9 3 0x5210087)
private abbrev NL:=(s 7 10 14 0xc150220200809c04061b2008b4090326501)
private abbrev Nn:=(s 6 10 19 0x10b41883200ab8508c23105134c341904409024088020d01)
private abbrev Nr:=(s 7 14 18 jY)
private abbrev Nt:=(s 7 14 18 (KB jY 192 0x3))
private abbrev Lq:=(s 6 9 17 0x10a4390d00bc41a590880222109251209008a41)
private abbrev L7:=(s 6 12 20 0x883202300a0082e210204080a0810210a10410014e1c3307105082388601)
private abbrev Nz:=(s 6 12 24 0xc082c198230177f4440c02ca6060418822c22c21c22c11c0442441042044310545c02601)
private abbrev Pq:=(s 7 12 21 oK)
private abbrev Py:=(s 7 12 21 (KB oK 116 0x3))
private abbrev Rf:=(d 53 (d 151 Pq Py) (s 7 14 22 tY))
private abbrev Ls:=(s 7 12 19 0x40840230a641417a01808108401a02a8080320008108a202a86401801)
private abbrev L8:=(s 7 10 11 0x30a612434319680a0341916c0901)
private abbrev L9:=(s 7 14 22 (KB tY 23 0x7180098227161468e000019202d))
private abbrev Q0:=(s 6 12 22 0x18ac012c13823001c077f4454910418822c22c21c22c2442441042044310548601)
private abbrev Q1:=(d 165 (d 4 (d 161 Nz (d 170 Rf Ls)) (d 161 L8 (d 170 (d 53 (d 151 Pq Py) L9) Ls))) Q0)
private abbrev LC:=(s 6 12 23 0x18ac012c13823001c077f4454910418802c12c22c21c22c2442441042044310548601)
private abbrev Lw:=(s 6 9 15 0x22e868241900f9832e900a244673018b01)
private abbrev Q3:=(d 153 (s 6 12 22 0x50a380d008026026832802ab81408004940240a404300404102d0220668840520d) (s 7 10 15 0x20c40a0280d005011d40107a25042388021581))
private abbrev Q4:=(d 151 (s 7 14 21 yG) (s 7 14 21 (KB yG 248 0x3)))
private abbrev O0:=(s 7 14 20 0x300c2042008502111c61380086050a05c0340090050e0438d181070110004023008b81)
private abbrev Q6:=(d 151 (s 7 13 19 yH) (s 7 13 19 (KB yH 126 0x3)))
private abbrev Q7:=(d 160 (s 7 12 18 0xe0050c9c1204112701401b0558060520220170270348e702706e03) (s 7 13 20 0x80380c2089801f28e03c044051008c0dc049817800e087069883828e0c106085))
private abbrev O2:=(s 7 14 19 (KB jY 155 0xe0000002021009c906240d03343))
private abbrev On:=(s 7 14 19 (KB jY 155 0xe00000020210084906240d03343))
private abbrev Rh:=(d 148 (s 7 13 14 0x1000800800912a0030d080080562f503180844ac10301) (s 7 12 15 0x8008030024478010e20110109580360150308e708601))
private abbrev P7:=(d 149 (d 148 (s 7 11 13 0x801004012240011c8048bc03602c49c4301) Rh) (s 7 13 12 0x40851690030d0812c3c40f503080844ac10101))
private abbrev N4:=(s 7 13 24 qY)
private abbrev K7:=(s 7 10 18 0xc0e014008020a027018f80501212044008b4090525d01)
private abbrev Lg:=(s 7 12 17 0x4032017051024004043c120820880520408a802800214707402)
private abbrev QL:=(s 7 11 16 0x10460043a008b48090110660241cc199020a60440181)
private abbrev Qn:=(s 7 10 11 0x100dc208211002048d2150140101)
private abbrev Qv:=(s 7 11 19 0x801c208320f0088015420500a0120680280d0110050685901201)
private abbrev RK:=(s 7 11 19 0xc1481a07202608e9d822044084310110700ac0183120e1441081)
private abbrev Ln:=(d 154 (d 155 QL Qn) (d 164 Qv RK))
private abbrev K6:=(s 7 12 16 0xa0608008030020454010e20110181580278010508e708101)
private abbrev Lo:=(s 7 13 24 (KB qY 231 0x3))
private abbrev P8:=(s 7 16 20 0x80004447c80118d06023c000283040204020206100102037a030f0308000281028d808502021001)
private abbrev N5:=(s 7 11 16 0x80b01481a004049008520e40822c8118222840481402)
private abbrev N6:=(s 7 12 22 0xb03601300200201800c025c110060d80140120460260218260720340520e708401)
private abbrev P9:=(s 7 14 23 0x140308051024000c01141c8c3384a0002004e0230004010a05c003009002401ca0d28107055008a01)
private abbrev N7:=(s 8 14 16 0x68142024c04c011c0e2007a54d071c0c80354084011830715340470b)
private abbrev N8:=(s 8 10 11 0x206805a14150541e094090841d10)
private abbrev PL:=(s 8 14 16 0x6810200780530130047038a58d071c0c80354084011830715340470b)
private abbrev PR:=(s 8 14 16 0x10102028804c05126420520088031808401182c8022020f07081070b)
private abbrev Pe:=(s 8 12 15 0x40748d80011080260120360040460880280830a40170b)
private abbrev Pn:=(s 8 13 15 0x80a802c00600180e801c9d301d00e804401306182821870b)
private abbrev Po:=(d 228 (d 57 Pe (d 226 Pn (d 236 (d 230 (d 237 N7 N8) PL) PR))) (s 8 14 18 0x400a09314428033000404080860aa00ab00480240348003000c36306480a401))
private abbrev N9:=(s 7 11 16 0xc1e40501b041002150010268ec0901101a3700a8c390)
private abbrev K3:=(s 7 9 3 0x5c50086)
private abbrev Rd:=(d 107 (s 5 11 24 0x906838b0a454b75090690e0d222580a030822081188c604c143198c21440081083) (s 5 12 25 0x78414d2213c10833c021a8d011b1064012030c008306c20120140240512318908d100102083))
private abbrev Re:=(d 175 Rd (s 5 12 25 0x78320e2213c10833db8df0ac1064012030c008306c20120140240512318110708d100102083))
private abbrev Q8:=(d 158 (s 5 9 17 0x10661a04429fe1270671b81414872c451008423) (d 151 (s 5 11 24 0x92458522a404355090e069112c050184110408c4630260a18cc010b21440081083) Re))
private abbrev Q9:=(d 157 (s 5 10 15 zI) (d 179 Q8 (s 7 9 5 0x10e4320df29f)))
private abbrev P5:=(d 158 (s 5 10 15 (MH zI 110 0xc01 16 0x7)) (d 157 (s 5 10 15 (KB zI 16 0x7)) Q9))
private abbrev Lx:=(s 6 12 24 0x4818000cd10725b6c282620954010410120208320b48054254430540b401608400402203)
private abbrev M5:=(s 6 12 24 0x78180014d1032033db36c4064c070430020318c8010814c24c4306407204608400402203)
private abbrev P6:=(d 57 (s 6 12 18 _hc) (s 6 12 20 (KB _hc 168 0xe022ab12969e550757)))
private abbrev LI:=(s 6 12 19 0x6014821410a3a8221c0d3602506500289300145607104717100102083)
private abbrev M8:=(s 6 10 19 0x201608a5e091c14e0281a0042500216067008485c8020843)
private abbrev M9:=(s 6 10 20 0x80582297824705380a068010940085818c020c8085c8020843)
private abbrev MM:=(s 5 10 18 0xc0183e00e03844327f5f0bb8270506c11803390246290)
private def K4 (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem Oph {OR zF zH zQ zR zT zU zX zY NN za zb zd ze YM zg Ki zh zi zk zl zm zo NQ zs NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (Aqj:zk%2=0)
 (BC6:zl%2=zF)
 (dji:0<=zd+zi)
 (Bu5:0<=KQ)
 (cpL:zl<=max 0 (2*zm-NC)+2*zi)
 (Ajo:NQ=max (za+3*zi) (max (4*zm+4*zi-ze) (2*zm+za+2*zi-zh)))
 (sc:0<zs->zs<=max (-(LO+zR)) (-(Ki+zT))/\4*zs<=max (NQ-4*LO) (-zF-4*zT))
 (AKp:K4 zX zY 0)
 (ATh:K4 zU NN zY)
 (eqA:za+zh=2*zo+zy)
 (AIn:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<Ki then 1 else 0))
 (C6k:0<zm->za+ze-zi<zm->(za+ze-zi-zm)%2=0)
 (BXF:NC-zm<(zm+1)/2->NC-zm-zi-za=2*zR)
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
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (NA:(zs>=0))
 (Vo:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (VH:BiE zT zk zi)
 (Sl:AYp zg KQ)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (lS:(((zg-KQ)%2)=0))
 (r64:((zX%2)=0))
 (r66:((zU%2)=0))
 (yU:((NN%2)=0))
 (iW:(((zR-zT)%4)=0))
 (kQ:(((zg-KQ)-((zg-KQ)%4))<=zv))
 (lG:((-((zU/2)%2))<=YM))
 (r77:((((zX/2)-((zX/2)%2))<=(YM+(zU/2)))\/(((NN/2)-((NN/2)%2))<=(YM+(zU/2)))))
 (r79:((((((((((((10*zk)-(7*zl))-zs)+(4*za))+(9*zd))-(7*zo))-(2*(za%2)))+(39*zi))-(6*zb))+(10*KQ))+(5*zv))>=0))
 (zO:(((((((((((3*zk)-zl)-(3*zs))+(2*za))+(2*zd))-(3*(za%2)))+(13*zi))-zb)+(6*KQ))+(3*zv))>=0))
 (r83:((((((((((13*zk)-(20*zs))+(6*za))+(12*zd))-(4*(za%2)))+(52*zi))-(8*zb))+(16*KQ))+(8*zv))>=0))
 (r98:((((((((((((((9*zk)-(6*zl))-(2*zs))+(7*za))+(25*zd))-(14*zo))-(2*(za%2)))+(36*zi))-(9*zb))+(27*KQ))+(16*zH))+(3*zv))+(4*YM))>=0))
 (r99:(((((((((((23*zk)-(17*zl))+(21*za))+(90*zd))-(51*zo))-(7*(za%2)))+(138*zi))-(72*zb))+(161*KQ))+(10*zv))>=0))
 (AEd:BZJ ze za zh zo KQ zg)
 (AUs:CAC ze zo zd LO Ki)
 :0<=(((((((((0+(6*zk))+((-4)*zl))+(1*za))+(16*zd))+((-10)*zo))+(7*(za%2)))+(26*zi))+((-14)*zb))+(6*zH)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let oR:ℤ:=((1+zm)/2)
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Gap74.uci (b 21 (b 10 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 7 (b 6 (l zX) (l zY)) (b 8 (l NN) (b 9 (l za) (l zd))))) (b 15 (b 12 (b 11 (l oR) (l AGD)) (b 13 (l AGb) (b 14 (l ADj) (l AGE)))) (b 18 (b 16 (l AL0) (b 17 (l AJZ) (l AIu))) (b 19 (l ASM) (b 20 (l ANv) (l AQL)))))) (b 32 (b 26 (b 23 (b 22 (l YM) (l zg)) (b 24 (l Ki) (b 25 (l zh) (l zk)))) (b 29 (b 27 (l zl) (b 28 (l zm) (l sZ))) (b 30 (l oE) (b 31 (l zo) (l zs))))) (b 37 (b 34 (b 33 (l NC) (l zv)) (b 35 (l zy) (b 36 (l KQ) (l LO)))) (b 40 (b 38 (l OR) (b 39 (l ((zk)/2)) (l (zl/2)))) (b 41 (l ((za+(0:ℤ)-(0:ℤ)-zm)/2)) (b 42 (l ((zm+1)/2)) (l NQ))))))) (b 85 (b 42 (b 21 (b 10 (b 5 (b 2 (b 1 (l (q (a KQT KAE))) (l (q (a KEO KAG)))) (b 3 (l (q (a KBk KAD))) (b 4 (l (q (a (a KBk KCf) KEO))) (l (o (q (a KBQ KAS)) (q (a (a KBQ KCg) KDs))))))) (b 7 (b 6 KJX (l (q (a (a (a KAu KCg) KAD) lX)))) (b 8 (l (o KDX (q (a (a (a KAv KCf) KAS) KAY)))) (b 9 (l (q (a KLe KDq))) (l (q (a KAv KBr))))))) (b 15 (b 12 (b 11 KG0 KLc) (b 13 (l (q (a K46 KBJ))) (b 14 Khy K0P))) (b 18 (b 16 K47 (b 17 (l (q (a (a KUE KA9) KDl))) (l (q (a KBT KIc))))) (b 19 (l (q (a KCH KIe))) (b 20 (l (q (a KBN KOF))) (l (q (a KEq KMx)))))))) (b 31 (b 26 (b 23 (b 22 K1p Kd1) (b 24 KCR (b 25 Kbx (l (q (a (a (a lX KCD) KIR) KAM)))))) (b 28 (b 27 (l (q (a K48 KAI))) (l (q (a (a KCf KAi) KB1)))) (b 29 (l (q (a (a KCg KAf) KB5))) (b 30 KJh (l (q (a KEO KGC))))))) (b 36 (b 33 (b 32 K4T KQm) (b 34 KOD (b 35 (l (q (a (a KAf KCk) KA6))) (l (q (a (a KAi KFl) KA2)))))) (b 39 (b 37 (l (q (a KFn KB8))) (b 38 (l (q (a KCo KCB))) (l (o (q (a (a KCf KEO) KAS)) (q (a (a (a KCf KEO) KAY) KCr)))))) (b 40 (l (q (a (a KBk lX) KCs))) (b 41 (l (q (a (a (a (a (a KAi KES) lX) KAq) KBq) KCm))) Kd5)))))) (b 63 (b 52 (b 47 (b 44 (b 43 KHb (l (q (a KAw KCK)))) (b 45 (l (o KJI KBB)) (b 46 (l (q (a (a (a KC6 KEN) KC8) KC5))) (l (q (a (a (a KDA KCK) KDB) KDC)))))) (b 49 (b 48 (l (q (a (a (a (a (a KDE KAi) KB1) KAb) KC8) KC5))) (l (q (a (a (a (a (a KDF KAf) KB5) KEb) KDB) KDC)))) (b 50 (l (q (a (a (a (a (a KDG KAi) KB1) KAx) lX) KCs))) (b 51 (l (q (a (a (a (a (a KDH KAf) KB5) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KAi) KES) KBA) lX) KAq))))))) (b 57 (b 54 (b 53 (l (q (a (a (a (a (a KDI KAf) KB0) KA9) KAY) KAt))) KDS) (b 55 KDW (b 56 (l (q (a KB0 KER))) (l (q (a KES KB7)))))) (b 60 (b 58 (l (q (a KAI KA6))) (b 59 (l (q (a KAM KA2))) (l (q (a (a KEb KD4) KAi))))) (b 61 (l (q (a KA9 KAR))) (b 62 (l (q (a KBA KAQ))) (l (q (a (a (a (a (a (m 15 KCK) Kxm) KC8) KDd) KI2) KBG)))))))) (b 74 (b 68 (b 65 (b 64 (l (q (a K49 KDe))) K5A) (b 66 K5B (b 67 K5C (l (q (a KBb KAB)))))) (b 71 (b 69 (l (q (a (a KBT KIc) KBt))) (b 70 (l (o (q (a (a KOF KBt) KBT)) (q (a (a KHE KBt) KBT)))) (l (q (a (a (a (a (a (a (a (a (m 10 KCK) Kol) KC7) KC8) KcP) (m (-7) KAf)) Kgb) (m 10 KA9)) (m 5 KAB)))))) (b 72 (l (q (a (a (a (a (a (a (a KjU KEb) KIX) KAY) KFl) KIN) (m 6 KA9)) Kth))) (b 73 (l (q (a (a (a (a (a (a (a (a (a (m 9 KCK) K5D) KGg) K2D) K5E) (m (-14) KAf)) Kgb) (m 27 KA9)) Kth) KBy))) (l (q (a (a (a (a (a (a (a (m 23 KCK) (m (-17) KAb)) KeN) (m 90 yO)) (m (-51) KAf)) K5F) (m 161 KA9)) (m 10 KAB)))))))) (b 79 (b 76 (b 75 (l (o (q (a K48 KOr)) (q K49))) (l (o (q K46) (q (a (a (a Kc8 KAY) KEf) KI2))))) (b 77 (l (q (a (a (a (a (a (a KEC (m (-6) KCK)) KJ2) K5G) KXo) (m 10 KAf)) K5F))) (b 78 KEe (l (o (q (a KCG KIe)) (q (a KEy KIc))))))) (b 82 (b 80 (l (o (q (a KEi KMx)) (q (a KEj KOF)))) (b 81 KJ7 KdN)) (b 83 (l (o (q (a (a Kdo KA9) KDl)) (q (a (a KUC KBA) KBb)))) (b 84 KLy (l (o (q (a (a KET KA9) KDl)) (q (a K46 KBb))))))))))) (b 128 (b 106 (b 95 (b 90 (b 87 (b 86 KeX KRS) (b 88 KPr (b 89 (l (o (q (a KBm KHG)) (q (a KGH KHE)))) Kec))) (b 92 (b 91 KfC K5H) (b 93 KIW (b 94 (l (o (q (a KFQ KDt)) (q (a KBw KBe)))) KoV)))) (b 100 (b 97 (b 96 K5I (l (o (q (a (a KUF KA9) KDl)) (q (a (a KT9 KBA) KBb))))) (b 98 Kwl (b 99 (l (o (q (a (a (a (a (a (a (a (a (a KFM KDI) KAY) KBI) KBW) KEH) KHM) KB0) KAf) KA9)) (q (a (a (a (a (a (a (a (a (a KAq KBd) lX) KFG) KBm) KBh) KBq) KES) KAi) KBA)))) KF6))) (b 103 (b 101 Ked (b 102 KF3 (l (o (q (a KFE KEH)) (q (a KFF KBh)))))) (b 104 Koq (b 105 K2f KWP))))) (b 117 (b 111 (b 108 (b 107 (l (o (q (a KKB KAG)) (q (a KDs KAE)))) KL1) (b 109 (l (o (q (a KuI KAS)) (q (a Kvd KAD)))) (b 110 (l (o (q (a KuI KEi)) (q (a Kvd KBN)))) K5J))) (b 114 (b 112 (l (o (q (a (k 40) KDN)) (q (a Kv0 KBV)))) (b 113 (l (o (q (a Kv0 KAx)) (q (a (k 40) KAw)))) (l (o (q (a (k 61) KEb)) (q (a (k (-62)) KAb)))))) (b 115 (l (o (q (a (k 42) KEN)) (q (a Ka8 KCK)))) (b 116 (l (o (q (a KLt KB3)) (q (a KaB KBt)))) (l (o (q (a KVe KAS)) (q (a Kvn KAD)))))))) (b 122 (b 119 (b 118 (l (o (q (a KVe KCn)) (q (a Kvn KCm)))) Kw6) (b 120 K5K (b 121 (l (o (q (a Kvf KEO)) (q (a Kve KDs)))) Kw7))) (b 125 (b 123 Kw8 (b 124 (l (o (q (a KuY KC7)) (q (a Kv4 KCe)))) (l (o (q (a (k 56) KDN)) (q (a (k (-57)) KBV)))))) (b 126 (l (o (q (a Kwg KBk)) (q (a KUu KBQ)))) (b 127 KwZ (l (o (q (a KAS KCf)) (q (a KEI KCg)))))))))) (b 149 (b 138 (b 133 (b 130 (b 129 (l (o (q (a (k 36) KEN)) (q (a K5L KCK)))) (l (o (q (a KoU KAS)) (q (a KXJ KAD))))) (b 131 K2h (b 132 (l (o (q (a (a (a (a (a (a (a (a KFE KBG) KFG) KCG) KBW) KCK) KEb) KAB) KOi)) (q (a (a (a (a (a (a (a (a KFF KBE) KBI) KBT) KBm) KEN) KAb) KAF) KOf)))) (l (o (q (a K49 KDl)) (q (a (a KJJ KBA) KBb))))))) (b 135 (b 134 KL4 (l (o (q (a (a (a (a (a (a (a (a (a (a (a KxH KEL) KBT) KSk) KBp) KB0) KEN) KAb) KAf) KC7) KAF) KBA)) (q (a (a (a (a (a (a (a (a (a (a (a KxI yO) KCG) KTS) KBo) KES) KCK) KEb) KAi) KCe) KAB) KA9))))) (b 136 (l (o (q (a KFG KSk)) (q (a KFH KTS)))) (b 137 Kwh K5M)))) (b 143 (b 140 (b 139 Kwd Kvh) (b 141 (l (o (q (a (a (a (a (a (a (a (a (a (a (a KuT lX) KBG) KBI) KBW) KBe) KBp) KES) KCK) KC7) KAB) KOi)) (q (a (a (a (a (a (a (a (a (a (a (a KCr KAY) KBE) KFG) KBm) KDt) KBo) KB0) KEN) KCe) KAF) KOf)))) (b 142 (l (q (a KCK KWc))) (l (q (a KEN KR7)))))) (b 146 (b 144 (l (q (a (a KAb KA6) KHS))) (b 145 (l (q (a (a KEb KA2) KHV))) KFe)) (b 147 KLS (b 148 (l (o KE7 (q (a (a KEb KHh) KCg)))) (l (o Kjp (o (q (a KD6 KCY)) (q (a (a (a lX KEf) KHh) KCY)))))))))) (b 160 (b 154 (b 151 (b 150 (l (o KJC (o (q (a (a KGB KCT) KRo)) (q (a (a KGB KA6) KA7))))) KDM) (b 152 KZm (b 153 KO6 K5N))) (b 157 (b 155 KK3 (b 156 KJB KT8)) (b 158 KQC (b 159 (l (o (q (a (a (a K5O KjU) KAc) KRi)) (q (a (a (a K5P KeP) KHZ) (m 5 KAf))))) KJH)))) (b 165 (b 162 (b 161 (l (o (q (a KbT KBV)) (q (a Ktd KDN)))) (l (o (q (a KBk KEi)) (q (a KKw KBN))))) (b 163 (l (o (q (a KBQ KBm)) (q (a KRE KBW)))) (b 164 (l (o (q (a KAf KEJ)) (q (a Kcn KBD)))) (l (o (q (a KAj KAg)) (q (a KQB KAd))))))) (b 168 (b 166 (l (o (q (a (a (a K5Q KjU) KAc) KRi)) (q (a (a (a K5R KeP) KHZ) (m 5 KAf))))) (b 167 (l (o (q (a Ksj KAg)) (q (a (a KEM KAm) KAd)))) (l (o (q (a KCH KAt)) (q (a KVr KAq)))))) (b 169 (l (o (q (a (a (a (a (a (a (a (a (a Kxd KBd) lX) KFG) KBm) KBh) KBq) KES) KAi) KBA)) (q (a (a (a (a (a (a (a (a (a Kxe KDI) KAY) KBI) KBW) KEH) KHM) KB0) KAf) KA9)))) (b 170 (l (o (q (a Kh6 KCn)) (q (a Kp1 KCm)))) (l (o (q (a (a (a KGK KHM) KB0) KAf)) (q (a (a (a KGM KBq) KES) KAi)))))))))))) (d 158 (s 7 9 2 0x2a2cc) (d 163 (d 54 (d 167 (d 166 (d 77 (d 147 (s 7 14 15 0x145ee0088d0c09e00020c60418003041804605ec200810237e8a) (d 151 (s 7 15 16 0x49342005c684025000020c5020a000c0404045008805a0100204046d48a) (d 81 (s 7 11 16 0x28a80dc009110500182300408c090120161020446b8a) (d 7 K5 (s 7 15 20 0x2060304101cb00161a100940184000c0818001c20602040408065830191a20208001028101))))) (d 156 (d 75 (d 4 (d 162 (d 150 (d 147 (s 7 9 11 0x41604808040980818da0116a2) NL) (d 152 (s 7 11 15 0x816819012088096010a2204084110140c4088e202) (s 7 11 16 0x40b40c80904404b008510b2084084110140c4088e202))) (s 7 11 18 0x201c05818802202014290050140040900c84a8520e82a81281)) (s 7 10 11 yF)) (s 7 10 14 0x8260a805009028124482812004120842099)) (d 147 (s 7 9 5 0x1098420d82cd) (d 44 (d 75 (d 74 (s 5 8 6 0x2180302c9239) (d 38 (d 168 (d 98 (d 154 Nn (d 159 (d 165 (s 6 11 21 0x70020ae2cc1b80756853c608c20a101029838043288210220440c81981) (d 79 (s 6 10 19 _he) (d 81 (s 7 12 20 _hf) (d 150 (s 6 11 19 _hg) (d 7 K5 (d 153 (d 155 (d 151 Nr Nt) Lq) (s 7 12 19 _hh))))))) (s 6 12 22 _hi))) (d 81 (d 154 (d 150 L7 (d 159 (d 152 Q1 (d 165 (d 151 (d 170 (d 53 (s 7 14 20 _hj) (d 161 (d 4 (s 7 12 21 _hk) L8) L9)) (s 7 12 20 0x70b3054006805c4705411881e00981402980602080800985701882895a8a)) (d 170 (d 53 (s 7 14 20 (KB _hj 149 0x7)) (d 161 (d 4 (s 7 12 21 _hl) L8) L9)) (s 7 13 22 0x1c166054002c0c382e05408c40780120140148015070009020801c031028818246a10101))) LC)) (s 6 12 21 _hm))) (s 6 11 20 _hn)) (d 7 K5 (d 155 (d 150 (d 154 Lw Q3) (d 153 (d 4 (d 162 (d 154 Q4 (d 151 Nr Nt)) O0) (d 154 (s 7 9 8 0xa44e51c80412050081) (d 151 Nr Nt))) (s 7 12 19 _hh))) Lq)))) (s 7 11 19 _ho)) (d 81 (d 159 (d 169 (d 161 (d 4 (d 98 (d 154 Nn (s 6 11 21 0x202216218418801570504608c40a10101a0110c3288220240440c81881)) (d 154 (d 150 L7 (d 152 Nz (d 165 (d 151 (s 7 12 21 _hk) (s 7 12 21 _hl)) LC))) (s 6 11 22 _hp))) (s 7 10 16 _hq)) (d 170 (d 53 (d 165 Q6 (d 152 (s 6 13 24 _hr) (s 6 13 25 (KB _hr 195 0x100638b546441647cb3a40a6e41103301)))) (d 165 Q7 (s 7 11 19 _hs))) Ls)) (s 7 12 19 _ht)) (s 7 11 16 _hu)) (d 7 K5 (d 153 (d 155 (d 154 (d 150 Lw (d 162 (s 7 10 12 _hv) (d 4 O0 (s 7 9 8 0xa44e51c80412050081)))) (s 7 12 15 0x8238038030515b80a70340120040518218408e080087)) (s 6 9 22 0x2148721a0178836ac01088021c010481202088a9120a010a41)) (s 7 10 18 0x8310540d005019582a034048040882408842390041581)))))) (s 5 8 5 0x21312c9239)) (d 74 (s 5 8 5 0x22302c9239) (d 75 (d 38 (d 168 (d 98 (d 154 Nn (d 159 (d 165 (s 6 11 22 0x38010571660dc03ab429e090488c20a101029838043288210220440c81981) (d 79 (s 6 10 19 _he) (d 81 (s 7 12 20 _hf) (d 150 (s 6 11 19 _hg) (d 7 K5 (d 153 (d 155 (d 151 O2 On) Lq) (s 7 12 20 (KB _hh 144 0x20c30e300301003040242b07)))))))) (s 6 12 22 _hi))) (d 81 (d 154 (d 150 L7 (d 159 (d 152 Q1 (d 170 (d 165 (d 151 (d 53 (s 7 14 20 _hj) (d 161 (d 4 (s 7 12 21 (KB _hk 108 0x3003)) L8) L9)) (d 53 (s 7 14 20 (KB _hj 149 0x7)) (d 161 (d 4 (s 7 12 21 (KB _hl 120 0x3003)) L8) L9))) LC) (s 7 14 23 0x1c0b301500158093c170190108807800640500264004812c060006411a007006202880c691a820d01))) (s 6 12 21 _hm))) (s 6 11 20 _hn)) (d 7 K5 (d 155 (d 150 (d 154 Lw Q3) (d 153 (d 4 (d 162 (d 154 Q4 (d 151 O2 On)) (s 7 13 23 0x100c8164021018800480702909500840a201a01a8094045040400c1020e2062801408804481)) (d 154 (s 7 9 8 0xa44e51c80412050081) (d 151 O2 On))) (s 7 12 20 (KB _hh 144 0x20c30e300301003040242b07)))) Lq)))) (s 7 11 19 _ho)) (d 81 (d 159 (d 169 (d 161 (d 4 (d 98 (d 165 (s 6 11 24 0x604e00429cb186700f5f147850248638510100d808c34043290238270480d018c1) (s 6 11 25 _hw)) (d 154 (d 150 L7 (d 152 Nz (d 165 (d 151 (s 7 12 21 (KB _hk 108 0x3003)) (s 7 12 21 (KB _hl 120 0x3003))) LC))) (s 6 11 22 _hp))) (s 7 10 16 _hq)) (d 170 (d 165 (d 53 Q6 Q7) (d 53 (d 98 (s 6 11 25 _hw) (d 154 (d 150 L7 (d 152 Q0 LC)) (s 6 11 21 (O5 _hn 11 0 0xec14a0ac4c0000b65ace30ec28c4a01)))) (s 7 11 19 _hs))) Ls)) (s 7 12 20 (KB _ht 180 0x40a70054b547719))) (s 7 11 16 _hu)) (d 7 K5 (d 153 (d 155 (d 154 (d 150 Lw (d 162 (s 7 10 12 _hv) (d 159 (d 4 (s 7 14 21 0x1c02080cb01680860209149000206412d008e050c072036809a022410a01082ce0a7008e01) (s 7 9 8 0xa44e51c80412050081)) (s 7 11 15 0xe108324140824a07a058050018190331c40082c01)))) (s 7 12 16 0x8238038030514871280a70340120040518218408e080087)) (s 6 9 23 0x4290e43402f106c289401088021c010481202088a9120a010a41)) (s 7 10 22 0x8310520d005018284a004110020e004090120102215042390041481))))) (s 5 8 6 0x2120902c9239))))))) (s 7 11 15 0x4018390d30472c43d822086004218140b00acab8a)) (s 7 11 13 0x25a12500a02300408c0502c0281062081b8a)) (d 7 (d 81 (d 153 (d 147 (d 77 (d 149 (s 7 12 11 _hx) P7) (d 157 (s 7 9 4 0x84a0d82cd) (d 150 (d 75 (s 7 12 14 0xa0660360040054308061170930030a20270808c38a) (d 156 (s 7 10 12 0x816024060250181244894010b42099) (s 7 11 13 _hy))) (d 44 (d 75 (d 152 (s 6 12 20 _hz) (d 149 (s 6 12 18 0x5816009838bf68338008058f4c3d025842c0301c0368268239738a) (d 149 (d 148 (s 6 11 22 _hA) (d 74 (s 5 8 6 0x2180302c9239) (d 156 (d 4 (d 162 (s 7 10 16 _hB) (d 148 N4 K7)) (s 7 10 11 yF)) (d 162 Lg (d 148 (d 4 N4 Ln) K6))))) (s 6 12 21 _hC)))) (s 5 8 5 0x21312c9239)) (d 74 (s 5 8 5 0x22302c9239) (d 152 (s 6 12 20 (KB _hz 144 0x1341)) (d 149 (s 6 11 17 0x481601a0d5f984082639a1b02908900c0e03304634e61ca) (d 149 (d 75 (d 148 (s 6 11 22 (KB _hA 143 0x901)) (d 156 (d 4 (d 162 (s 7 10 16 _hB) (d 148 Lo K7)) (s 7 10 11 yF)) (d 162 Lg (d 148 (d 4 Lo Ln) K6)))) (s 5 8 6 0x2120902c9239)) (s 6 12 21 (KB _hC 156 0x1701)))))))))) (d 4 (d 77 P8 (d 75 (d 156 (d 150 NL (d 152 (s 6 12 22 0xb833013822016025fc4031000803138023023021c2302402402102403210388401) (d 44 (s 7 10 21 _hD) (s 7 10 20 (KB _hD 131 0x60701006c1b066118203))))) (s 7 12 19 _hE)) (d 44 (s 5 8 5 0x21312c9239) (d 156 (d 150 (s 7 10 15 0x30540881809c0604912248022d0240c8125d01) (d 152 (s 7 10 17 0x30340504409c0456024090220500409024091920087) (s 7 10 20 (KB _hD 131 0x60701006c1b066118203)))) (s 7 12 20 0x7083002043c010009180220220210810380278028310108e705300201401))))) Ln)) (s 8 10 3 0x29040107)) K5) (d 4 (d 147 (d 150 (d 156 (s 7 12 11 0x405a0270180224109c500504a1108c38a) (s 7 11 13 _hy)) (d 77 (d 149 (s 7 12 11 _hx) P7) (d 44 (d 75 (d 74 (s 5 8 6 0x2180302c9239) (d 162 (d 156 N5 Lg) (d 153 (d 149 (s 7 15 23 0x30204010c00108e1c00080060f0806f008302860180067808f01070417002c30302070116002c086010b81) (d 149 (d 148 (d 152 (s 7 15 26 0x90184041400140470004000802095080088038004380828107017400140900120071d002c304820e0116002c089010e81) (s 7 14 23 0x140308110004804c001a006c80835a01340e00270109001805c034009007281408728107055008a01)) (d 148 N4 (d 156 (d 152 N6 K7) K6))) (s 7 12 23 _hF))) (d 87 (s 6 12 21 _hG) (d 149 (s 6 11 23 0x10f60508021e805c0a0220f00c81101704e0180b401084050290470220042b41) (d 149 (d 148 (s 6 11 23 0x4009e40a102c3200a0170280885902202e09c03016802190290470220042b41) (d 148 (s 6 11 26 _hH) (d 156 (d 152 N6 K7) K6))) (s 6 11 25 (MH _hH 97 0x200008000008098030090300980001e0780400000000201 9 0x1)))))))) (s 5 8 5 0x21312c9239)) (d 74 (s 5 8 5 0x22302c9239) (d 75 (d 162 (d 156 N5 Lg) (d 87 (d 153 (d 149 (d 152 (s 7 14 24 0x74217001604700312018180386010206e0250085820e0740016097025c040820208e8d3a10a857408e81) (s 7 15 22 0x110182043c002c0460013470e04bc384c1bc0238081600300cb033c047808382110d22081c151011101)) (d 149 (d 152 (d 156 P9 (d 148 (s 7 13 26 0x2610d0034094006003470c0c0318026012c0e80a004682140d000d04d026809608b0498d4c22a16604981) (d 148 Lo K6))) (d 148 (s 7 14 23 0x1408400120130006801b1c1016831a01340e00270109001805c034009007281408728107055008a01) (d 148 Lo (d 156 K7 K6)))) (s 7 12 23 (KB _hF 216 0x1a01)))) (s 6 12 21 (KB _hG 134 0x140000002043c02800180140481))) (d 149 (s 6 11 24 (KB (KB (KB _hH 220 0x400bcc6f22dc6d0f) 152 0x1) 86 0x1)) (d 149 (d 148 (s 6 11 23 0x4009e40a102c3200a0170280885902202e09c03016802190290470220042b41) (d 148 (s 6 11 26 (KB _hH 241 0x1)) (d 156 (d 152 N6 K7) K6))) (s 6 11 25 (MH _hH 97 0x200008000010098030090300980001e0780400000000201 9 0x1)))))) (s 5 8 6 0x2120902c9239)))))) (d 87 (d 77 P8 (d 75 (d 156 (d 150 NL (d 162 N5 (d 44 (d 153 O0 (s 6 12 21 _hG)) (d 74 (s 5 8 5 0x22302c9239) (d 153 (d 152 P9 (s 6 13 21 0xd08200120460437b80501510047041200604e064022048d0c3808061420715a04681)) (s 6 12 21 0x8450230213b80c90720a8032041817034024070403841c040b1c1480485241)))))) (s 7 12 19 _hE)) (d 44 (s 5 8 5 0x21312c9239) (d 74 (s 5 8 5 0x22302c9239) (s 5 8 6 0x2120902c9239))))) (s 6 11 24 0x2004ea050927824010110220e200a0881784f01809c118a81482381080108a13c1))) Ln))) (s 8 10 5 0x282415014350a))) ⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR1 r5,⟨OR1 r6,OR1 r7⟩⟩⟩,⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,⟨OR1 r9,OR1 NG⟩⟩⟩⟩,⟨⟨⟨OR1 NZ,OR1 Pc⟩,⟨OR1 OP,⟨OR1 LQ,OR1 LQ⟩⟩⟩,⟨⟨OR1 Oc,⟨OR1 Oc,OR1 Ot⟩⟩,⟨OR1 O6,⟨OR1 PM,OR1 Qo⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 NA,OR1 VH⟩,⟨OR1 Sl,⟨OR1 PZ,OR1 PZ⟩⟩⟩,⟨⟨OR1 Oe,OR1 Oe⟩,⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩⟩⟩,⟨⟨⟨OR1 TM,OR1 St⟩,⟨OR1 Sx,⟨OR1 Vh,OR1 Vh⟩⟩⟩,⟨⟨OR1 Ux,⟨OR1 Ux,OR1 r57⟩⟩,⟨OR1 Wi,⟨OR1 Wi,OR1 r61⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 lS,OR1 r64⟩,⟨OR1 r66,⟨OR1 yU,OR1 kQ⟩⟩⟩,⟨⟨OR1 lG,⟨OR1 r77,OR1 r79⟩⟩,⟨OR1 zO,⟨OR1 r98,OR1 r99⟩⟩⟩⟩,⟨⟨⟨OR1 AEd,OR1 AEd⟩,⟨OR1 no,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR1 Aqj,OR1 Aqj⟩⟩⟩,⟨⟨OR1 BC6,⟨OR1 BC6,OR1 dji⟩⟩,⟨OR1 Bu5,⟨OR1 cpL,OR1 Ajo⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 sc,(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩,⟨(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨(by unfold K4 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Gap74.uci (b 22 (b 11 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 8 (b 6 (l zX) (b 7 (l zY) (l NN))) (b 9 (l za) (b 10 (l zd) (l oR))))) (b 16 (b 13 (b 12 (l AGD) (l AGb)) (b 14 (l ADj) (b 15 (l AGE) (l AL0)))) (b 19 (b 17 (l AK3) (b 18 (l AJZ) (l AIu))) (b 20 (l ASM) (b 21 (l ANv) (l AQL)))))) (b 33 (b 27 (b 24 (b 23 (l YM) (l zg)) (b 25 (l Ki) (b 26 (l zh) (l zk)))) (b 30 (b 28 (l zl) (b 29 (l zm) (l XL))) (b 31 (l oE) (b 32 (l ALA) (l zo))))) (b 39 (b 36 (b 34 (l zs) (b 35 (l NC) (l zv))) (b 37 (l zy) (b 38 (l KQ) (l LO)))) (b 42 (b 40 (l OR) (b 41 (l ((zk)/2)) (l (zl/2)))) (b 43 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 44 (l ((zm+1)/2)) (l NQ))))))) (b 121 (b 60 (b 30 (b 15 (b 7 (b 3 K2N (b 5 (b 4 (l (q (a KbD KAI))) (l (o KDX (q (a KbF KAM))))) (b 6 KCS (l (q (a (a (a KAf KAM) KAD) lX)))))) (b 11 (b 9 (b 8 (l (o KQt (q (a (a (a KAi KAI) KAS) KAY)))) (l (q (a KKd KIJ)))) (b 10 (l (o Kcm (q KGQ))) (l (o Kjz KJC)))) (b 13 (b 12 KG0 KLc) (b 14 (l (q (a (a KB7 KAW) KBJ))) Khy)))) (b 22 (b 18 (b 16 K0P (b 17 K47 K5S)) (b 20 (b 19 (l (q (a (a KUJ KAT) KDn))) K5T) (b 21 Kwp Kwq))) (b 26 (b 24 (b 23 K5U K5V) (b 25 KCR KSa)) (b 28 (b 27 (l (q (a (a Kbe KGC) KAQ))) (l (q (a (a KAI KCg) KB8)))) (b 29 (l (q (a (a KAM KCf) KCB))) KC3))))) (b 45 (b 37 (b 33 (b 31 (l (q (a KBk KOl))) (b 32 Kzr Kbk)) (b 35 (b 34 (l (q (a KAA KAR))) KKR) (b 36 (l (q (a (a KCf KCk) KA6))) (l (q (a (a KCg KFl) KA2)))))) (b 41 (b 39 (b 38 K2H Kbn) (b 40 (l (o (q (a (a KAI KBk) KAS)) (q (a (a (a KAI KBk) KAY) KCr)))) (l (q (a (a (a (a (a KCg KER) lX) KAq) KBt) KCm))))) (b 43 (b 42 Kbw (l (q (a KAQ KC7)))) (b 44 (l (q (a KAR KCe))) KCc)))) (b 52 (b 48 (b 46 Kb0 (b 47 (l (o Kcm KAX)) Kb1)) (b 50 (b 49 Kb2 (l (q (a (a (a (a (a KDE KCg) KB8) KDs) KC8) KC5)))) (b 51 (l (q (a (a (a (a (a KDF KCf) KCB) KEO) KDB) KDC))) (l (q (a (a (a (a (a KDG KCg) KB8) KAx) lX) KCs)))))) (b 56 (b 54 (b 53 (l (q (a (a (a (a (a KDH KCf) KCB) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KCg) KER) KAW) lX) KAq)))) (b 55 (l (q (a (a (a (a (a KDI KCf) KB7) KAT) KAY) KAt))) KDQ)) (b 58 (b 57 KDS KDW) (b 59 KcB KcC)))))) (b 90 (b 75 (b 67 (b 63 (b 61 (l (q (a KAQ KA6))) (b 62 (l (q (a KAR KA2))) (l (q (a (a KEO KAO) KCg))))) (b 65 (b 64 (l (o KFf (q (a (a KDs KAK) KCf)))) (l (q (a KAT KAg)))) (b 66 (l (q (a KAW KAd))) (l (q (a (a KER KAT) KDe)))))) (b 71 (b 69 (b 68 K5A K5B) (b 70 K5C K5W)) (b 73 (b 72 (l (q (a KBf KA9))) K5X) (b 74 K5Y (l (q (a (a (a (a (a (a (a KeV KEO) Ktk) KAY) KFl) KIN) KOe) (m 3 KA9)))))))) (b 82 (b 78 (b 76 (l (q (a (a (a (a (a (a (a (a (a (m 9 KAb) K5Z) KAK) K2D) K5E) (m (-14) KCf)) Kgb) (m 27 KAT)) (m 3 KA9)) Kc8))) (b 77 (l (q (a (a (a (a K5a (m (-51) KCf)) K5F) (m 161 KAT)) (m 10 KA9)))) (l (q (a (a (a (a (a (a KEC K5D) KD6) K5G) KXo) (m 10 KCf)) K5F))))) (b 80 (b 79 KFI KxS) (b 81 KIW KJ7))) (b 86 (b 84 (b 83 KL1 KeX) (b 85 KRS KGJ)) (b 88 (b 87 KF3 K5H) (b 89 Kec Kc6))))) (b 105 (b 97 (b 93 (b 91 Kea (b 92 (l (o (q (a KFQ KBp)) (q (a KBw KBo)))) KWP)) (b 95 (b 94 K5I (l (o (q (a KEM KHM)) (q KhG)))) (b 96 K5b (l (o (q (a KP3 KBp)) (q (a KP2 KBo))))))) (b 101 (b 99 (b 98 (l (o (q (a (a (a (a KCr KDN) KAY) KSk) KBo)) (q (a (a (a (a KuT KBV) lX) KTS) KBp)))) K5c) (b 100 KL6 K5d)) (b 103 (b 102 K3Q K5e) (b 104 KdN KJH)))) (b 113 (b 109 (b 107 (b 106 KF6 Ka2) (b 108 (l (o (q (a (a KE0 KAT) KDn)) (q (a (a KE1 KAW) KBf)))) K5f)) (b 111 (b 110 K5g (l (o (q (a KIZ KBp)) (q (a KIY KBo))))) (b 112 (l (o (q (a KLG KAS)) (q (a KLH KAD)))) (l (o (q (a (a KP3 KCG) KMx)) (q (a (a KP2 KBT) KOF))))))) (b 117 (b 115 (b 114 (l (o (q Kcj) (q KCf))) Keh) (b 116 KKD KJB)) (b 119 (b 118 Kwh (l (o (q Ky8) (q (a KFQ KBh))))) (b 120 (l (o (q (a Ke9 KCn)) (q (a KvV KCm)))) Kek))))))) (b 182 (b 151 (b 136 (b 128 (b 124 (b 122 (l (o (q (a KFE KBA)) (q (a KFF KA9)))) (b 123 (l (o (q (a KFC KAt)) (q (a KFB KAq)))) K5h)) (b 126 (b 125 (l (o (q (a KFE KFG)) (q (a KFF KBI)))) (l (o (q (a KBj KCN)) (q (a KSM KBa))))) (b 127 (l (o (q (a KLu KBk)) (q (a Kvc KBQ)))) K5i))) (b 132 (b 130 (b 129 Kwa (l (o (q (a Kvq KAx)) (q (a (k 47) KAw))))) (b 131 (l (o (q (a Kpk KAM)) (q (a KiE KAI)))) K5K)) (b 134 (b 133 Kw6 KXc) (b 135 (l (o (q (a (a KiF KAT) KDn)) (q (a (a KUH KAW) KBf)))) (l (o (q (a KUu KEi)) (q (a Kwg KBN)))))))) (b 143 (b 139 (b 137 (l (o (q (a (k 86) KEO)) (q (a Kvo KDs)))) (b 138 (l (o (q (a (k 58) KDN)) (q (a Kv6 KBV)))) (l (o (q (a Ke9 KER)) (q (a KvV KB7)))))) (b 141 (b 140 K5j (l (o (q (a (a (a KFF KFG) KDt) KB7)) (q (a (a (a KFE KBI) KBe) KER))))) (b 142 (l (o (q (a KFB KHM)) (q (a KFC KBq)))) (l (o (q (a (k 38) KEi)) (q (a KvS KBN))))))) (b 147 (b 145 (b 144 (l (o (q (a (k 116) KAv)) (q (a (k (-117)) KAu)))) (l (o (q (a KuZ KEf)) (q (a KwI KCD))))) (b 146 (l (o (q (a (a KY9 KDt) KB7)) (q (a (a KLs KBe) KER)))) (l (o (q (a (k 84) KEb)) (q (a (k (-85)) KAb)))))) (b 149 (b 148 (l (o (q (a (k 63) KAF)) (q (a (k (-64)) KAB)))) (l (o (q (a (k 42) KEi)) (q (a Ka8 KBN))))) (b 150 (l (o (q (a KLu KAS)) (q (a Kvc KAD)))) KxD))))) (b 166 (b 158 (b 154 (b 152 (l (o (q (a KPz KBq)) (q (a KPy KHM)))) (b 153 KdI KfD)) (b 156 (b 155 (l (o (q (a (a (a (a KIY KFG) KDt) KB7) KAW)) (q (a (a (a (a KIZ KBI) KBe) KER) KAT)))) K5k) (b 157 KwG (l (o (q (a (a (a (a KSM KFG) KDt) KB7) KAW)) (q (a (a (a (a KBj KBI) KBe) KER) KAT))))))) (b 162 (b 160 (b 159 (l (o (q (a Ke9 KHM)) (q (a KvV KBq)))) (l (o (q (a (a (a (a (a (a (a KFJ KIc) KEH) KBq) KB7) KBk) KAB) KAW)) (q (a (a (a (a (a (a (a KFK KIe) KBh) KHM) KER) KBQ) KAF) KAT))))) (b 161 (l (o (q (a KF4 KIe)) (q (a KF5 KIc)))) Kw9)) (b 164 (b 163 (l (o (q (a (k 64) KEi)) (q (a Kwk KBN)))) (l (o (q (a (k 64) KCn)) (q (a Kwk KCm))))) (b 165 (l (o (q (a (k 30) KBA)) (q (a Kwj KA9)))) (l (o (q (a Kpk KCN)) (q (a KiE KBa)))))))) (b 174 (b 170 (b 168 (b 167 (l (o (q (a (k (-135)) KAx)) (q (a (k 134) KAw)))) (l (o (q (a Kpm KAt)) (q (a (k 34) KAq))))) (b 169 (l (o (q (a KVp KHM)) (q (a KVq KBq)))) (l (o (q (a KFB KDt)) (q (a KFC KBe)))))) (b 172 (b 171 (l (o (q (a (k 38) KBp)) (q (a KvS KBo)))) (l (o (q (a (k 77) KDI)) (q (a (k (-78)) KBd))))) (b 173 KwJ (l (o (q (a (a (a (a KPz KFG) KDt) KB7) KAW)) (q (a (a (a (a KPy KBI) KBe) KER) KAT))))))) (b 178 (b 176 (b 175 (l (o (q (a KZD KHM)) (q (a KZE KBq)))) KsH) (b 177 (l (o (q (a (a (a (a KXV KFG) KDt) KB7) KAW)) (q (a (a (a (a KdH KBI) KBe) KER) KAT)))) (l (o (q (a KVe KHM)) (q (a Kvn KBq)))))) (b 180 (b 179 (l (o (q (a (k 94) KEi)) (q (a (k (-95)) KBN)))) (l (o (q (a (k 95) KAM)) (q (a (k (-96)) KAI))))) (b 181 (l (o (q (a (k 143) KAF)) (q (a (k (-144)) KAB)))) Kvb)))))) (b 212 (b 197 (b 189 (b 185 (b 183 (l (o (q (a (a KT6 KHM) KB0)) (q (a (a KKs KBq) KES)))) (b 184 (l (o (q (a Kpk KFG)) (q (a KiE KBI)))) K5l)) (b 187 (b 186 (l (o (q (a KuJ KFG)) (q (a Kvw KBI)))) (l (o (q (a (a (a (a KLH KFG) KDt) KB7) KAW)) (q (a (a (a (a KLG KBI) KBe) KER) KAT))))) (b 188 (l (o (q (a (k 108) KEi)) (q (a (k (-109)) KBN)))) (l (o (q (a (k 326) KEO)) (q (a (k (-327)) KDs))))))) (b 193 (b 191 (b 190 (l (o (q (a (k 218) KDN)) (q (a (k (-219)) KBV)))) (l (o (q (a (k 54) KEf)) (q (a (k (-55)) KCD))))) (b 192 (l (o (q (a (a KwC KFG) KB7)) (q (a (a KwD KBI) KER)))) (l (o (q (a (a (a KvV KFG) KDt) KB7)) (q (a (a (a Ke9 KBI) KBe) KER)))))) (b 195 (b 194 K5m (l (o (q (a KvT KFG)) (q (a KvU KBI))))) (b 196 (l (o (q (a (a (a (a KY9 KFG) KDt) KB7) KAW)) (q (a (a (a (a KLs KBI) KBe) KER) KAT)))) K5n)))) (b 204 (b 200 (b 198 (l (o (q (a KKr KFG)) (q (a Kva KBI)))) (b 199 (l (o (q (a KLs KDt)) (q (a KY9 KBe)))) (l (o (q (a (k 132) KEi)) (q (a (k (-133)) KBN)))))) (b 202 (b 201 (l (o (q (a (k 398) KAv)) (q (a (k (-399)) KAu)))) (l (o (q (a (k 66) KER)) (q (a (k (-67)) KB7))))) (b 203 (l (o (q (a (a KwY KFG) KB7)) (q (a (a Ktw KBI) KER)))) (l (o (q (a (a (a KXJ KFG) KDt) KB7)) (q (a (a (a KoU KBI) KBe) KER))))))) (b 208 (b 206 (b 205 (l (o (q (a (k 34) KHM)) (q (a Kpm KBq)))) (l (o (q (a Kvy KFG)) (q (a Kvz KBI))))) (b 207 (l (o (q (a (a (a (a Kvd KFG) KDt) KB7) KAW)) (q (a (a (a (a KuI KBI) KBe) KER) KAT)))) (l (o (q (a (k 36) KHM)) (q (a K5L KBq)))))) (b 210 (b 209 (l (o (q (a (k 37) KFG)) (q (a Kvg KBI)))) (l (o (q (a (a (a (a KwI KFG) KDt) KB7) KAW)) (q (a (a (a (a KuZ KBI) KBe) KER) KAT))))) (b 211 (l (o (q (a (k 38) KHM)) (q (a KvS KBq)))) (l (o (q (a (k 39) KFG)) (q (a (k (-40)) KBI))))))))) (b 227 (b 219 (b 215 (b 213 (l (o (q (a (a (a (a KZE KFG) KDt) KB7) KAW)) (q (a (a (a (a KZD KBI) KBe) KER) KAT)))) (b 214 (l (o (q (a (k 164) KEi)) (q (a (k (-165)) KBN)))) (l (o (q (a (k 165) KAS)) (q (a (k (-166)) KAD)))))) (b 217 (b 216 (l (o (q (a (k 82) KBm)) (q (a (k (-83)) KBW)))) (l (o (q (a KuY KFG)) (q (a Kv4 KBI))))) (b 218 (l (o (q (a (a (a (a Kap KFG) KDt) KB7) KAW)) (q (a (a (a (a KsG KBI) KBe) KER) KAT)))) (l (o (q (a (a (a (a (a (a (a KGD KBG) KFG) KHM) KAb) KAF) KA9) KJx)) (q (a (a (a (a (a (a (a KAt KBE) KBI) KBq) KEb) KAB) KBA) KJy))))))) (b 223 (b 221 (b 220 KFe KAU) (b 222 (l (q (a (a Kbc KD8) KAR))) (l (o (q (a lX KCy)) (o (q (a KxU KCy)) (q (a K0K KCy))))))) (b 225 (b 224 (l (o KFf (o (q (a (a KAe KCx) KOT)) (q (a (a KAe KA6) KA7))))) (l (o Kcm (q (a KAQ KEC))))) (b 226 (l (o KdK KKY)) KDM)))) (b 235 (b 231 (b 229 (b 228 KO6 KI9) (b 230 Kww KFx)) (b 233 (b 232 (l (o (q (a (a (a K5O KeV) KJa) K5o)) (q (a (a (a K5P Kad) KHh) KPP)))) (l (o (q (a (a (a KGK KB3) KB7) KCf)) (q (a (a (a KGM KBt) KER) KCg))))) (b 234 (l (o (q (a KAD KCn)) (q (a KKy KCm)))) (l (o (q (a KE0 KAt)) (q (a KE1 KAq))))))) (b 239 (b 237 (b 236 (l (o (q (a (a (a K5Q KeV) KJa) K5o)) (q (a (a (a K5R Kad) KHh) KPP)))) (l (o (q (a KBn KBI)) (q (a KP6 KFG))))) (b 238 (l (o (q (a KBm KBI)) (q (a KGH KFG)))) (l (o (q (a KBt KDJ)) (q (a KSR KBZ)))))) (b 241 (b 240 K2J (l (o (q (a KAG KEb)) (q (a KF8 KAb))))) (b 242 (l (o (q (a (a (a (a (a (a KBw KcY) KpL) Kgf) KeV) KJa) K5o)) (q (a (a (a (a (a (a KFQ Ko0) KV8) Kgd) Kad) KHh) KPP)))) (l (o (q (a (a KFJ KgU) KDs)) (q (a (a KFK KgV) KEO)))))))))))) (d 231 (s 8 10 2 0xa654d) (d 225 (d 224 (s 8 9 2 0x201e0) (d 46 (s 8 9 2 0x3652e) (d 78 (s 8 10 4 0x64a0b44d2e) (d 4 (d 226 (s 8 12 13 0xc00c0588d11040a60060b402400a0710c706a04) (d 56 (d 57 (s 8 12 16 _hI) (d 227 (s 8 12 17 (KB _hI 193 0x303)) (d 223 (d 236 (d 230 (d 237 (s 8 14 17 0x3405100d6006004e009809e00f255a064c00e07100cb003030e156804e0b) (s 8 11 14 0x203402406a710190140b0108160940482103a10)) (s 8 13 17 0x1004100500a000c01100626500cc00103201100060c105142900270b)) (s 8 14 17 0x4086800c028a4410a080d1012015c04340060178248022020f07081070b)) (d 228 (d 237 N7 (d 230 N8 (d 223 (d 236 PL PR) (s 8 14 16 0x5018802223850e40056022000402200840208060087809608043230b)))) (d 223 (d 222 (s 8 14 17 0x1400b000c023400d01200048d042f4026804605b011600182c602185470b) (d 230 (s 8 10 11 0x201802a64160440a094090046d04) (d 222 (s 8 14 19 0x14062000801a23850b800900178088001008802100820a7809e01801810c8c26001) (s 8 15 21 0x2800a00050086800d001b1e182da011a01600b40114000a013812c00918026003426a8193011a01)))) (s 8 15 17 0x10024800500c6d01a0166062004a020a0108005001a04400266004051c031004)))))) (s 8 12 14 0xc00c0588d110403c0660060b402400a0710c706a04))) (d 55 (s 8 14 18 0x400048c80003105810404080820a58096002801403280830a40055062809401) (d 234 (d 115 (d 104 (d 242 (d 241 (d 240 (d 239 (d 56 Po (s 7 12 17 0x100600c0e3ec40a3aa60280140620030740140260828028a60e)) (d 235 (d 238 (d 232 (s 7 13 19 0x380b000202101081ceee7246029c04806d042c118244027022421258904901) (s 7 11 19 0x10190027345e81b80c0260860884201e05c014070351fc1941501)) (s 8 12 19 0x8004064a3406e01802204302206401401e02e00500e0350fe06502a01)) (s 7 11 19 0x100d3ba2f40dc060130430441900a01e05c014070351fc1941501))) (s 7 11 18 0x18417346cc060110411280500b02700610c008011ae18c1301)) (s 7 11 18 0xbea366030088208940280581380300c0cc008011ae18c1301)) (s 7 11 17 0x20a4e68db80c0220822500a01e05c00c060331fc18c1301)) (s 5 9 18 0x114fa18306044414a0502c2701818660100d0c4c1)) (d 7 (s 7 9 3 0x5a90087) (d 233 (d 116 (d 229 (d 230 (d 239 (d 56 (d 228 (d 57 Pe (d 226 Pn (d 237 N7 N8))) (s 7 12 18 0x40740026632580009030320810a30230020040320d401206202401)) (s 7 13 19 0x30204e27008128240a066061800c2ca045002818c0d8126054002008a04a01)) (s 7 12 14 0xc0440367132608960670440420230a70270161320b)) (s 7 11 14 0x18088080101075bb6104809021098024084199f)) (s 7 11 17 0x7011031c1dbb80c0681084c02600e09c098280703e00407)) (s 7 11 17 0x7011e52021b380c0681084c02600e09c098282100a00407)) (d 56 Po (s 8 13 16 0x2003004954a01c008818214c015012801200c03487b819205201))))) (s 8 12 14 0x49c11080420410d80280030060330230c706302601))))))) (d 4 (d 223 (s 8 12 13 0x80149110e20181780320060160410c706202601) (d 223 (d 222 (s 8 12 15 0x80110010148e10b402201817803200601611706202601) (d 222 (s 8 12 16 0x80110010148e10b40220181780320060120410c706202601) (s 8 12 15 0x90120020188e10b80240181780460120210030d709601))) (s 8 12 14 0x70119110e20170e40880320020120410c706202201))) (d 55 (s 8 12 16 0x89311080420410210540480330070110130210c706302701) (d 115 (s 7 11 18 0x1f6a25120c060110411280500b03300c0cc008011ae18c1301) (d 7 (s 7 9 3 0x5a90087) (s 8 13 19 0x181640a49e900c008808209400a006406a0090198086195022001009405401))))))) ⟨⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR1 r5,OR1 r6⟩⟩,⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,OR1 r9⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 NG,⟨OR1 NZ,OR1 OI⟩⟩,⟨⟨OR1 Pc,OR1 OP⟩,⟨OR1 LQ,OR1 LQ⟩⟩⟩,⟨⟨⟨OR1 Oc,OR1 Oc⟩,⟨OR1 Ot,OR1 PM⟩⟩,⟨⟨OR1 Qo,OR1 My⟩,⟨OR1 My,OR1 NA⟩⟩⟩⟩,⟨⟨⟨OR1 VH,⟨OR1 Sl,OR1 PZ⟩⟩,⟨⟨OR1 PZ,OR1 Oe⟩,⟨OR1 Oe,OR1 Rb⟩⟩⟩,⟨⟨⟨OR1 Rb,OR1 TM⟩,⟨OR1 TM,OR1 St⟩⟩,⟨⟨OR1 St,OR1 Sx⟩,⟨OR1 Vh,OR1 Vh⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Ux,⟨OR1 Ux,OR1 r57⟩⟩,⟨⟨OR1 ZF,OR1 Wi⟩,⟨OR1 Wi,OR1 lS⟩⟩⟩,⟨⟨⟨OR1 r64,OR1 r66⟩,⟨OR1 yU,OR1 iW⟩⟩,⟨⟨OR1 kQ,OR1 lG⟩,⟨OR1 r77,OR1 zO⟩⟩⟩⟩,⟨⟨⟨OR1 r98,⟨OR1 r99,OR1 no⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR1 dji,OR1 Bu5⟩,⟨OR1 eqA,OR1 Ajo⟩⟩,⟨⟨OR1 sc,OR1 AIn⟩,⟨OR1 AIn,(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩,⟨⟨⟨⟨(by unfold K4 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Gap74.uci (b 23 (b 11 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 8 (b 6 (l zX) (b 7 (l zY) (l NN))) (b 9 (l za) (b 10 (l zd) (l oR))))) (b 17 (b 14 (b 12 (l AGD) (b 13 (l AGb) (l ADj))) (b 15 (l AGE) (b 16 (l AL0) (l AK3)))) (b 20 (b 18 (l AJZ) (b 19 (l AIu) (l ASM))) (b 21 (l ANv) (b 22 (l AQL) (l YM)))))) (b 34 (b 28 (b 25 (b 24 (l zg) (l Ki)) (b 26 (l zh) (b 27 (l zk) (l zl)))) (b 31 (b 29 (l zm) (b 30 (l XL) (l sZ))) (b 32 (l oE) (b 33 (l ALA) (l zo))))) (b 40 (b 37 (b 35 (l zs) (b 36 (l NC) (l zv))) (b 38 (l zy) (b 39 (l KQ) (l LO)))) (b 43 (b 41 (l OR) (b 42 (l ((zk)/2)) (l (zl/2)))) (b 44 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 45 (l ((zm+1)/2)) (l NQ))))))) (b 144 (b 72 (b 36 (b 18 (b 9 (b 4 (b 2 K1n (b 3 KJX (l (q (a KbD KA9))))) (b 6 (b 5 K5p K0p) (b 7 K5q (b 8 K5r KHb)))) (b 13 (b 11 (b 10 K5s K5t) (b 12 K5u (l (q (a KC7 KHO))))) (b 15 (b 14 (l (o Kcm (q KiC))) (l (o Kjz KGi))) (b 16 KLc (b 17 K5v Khy))))) (b 27 (b 22 (b 20 (b 19 K0P K47) (b 21 K5S (l (q (a (a KB7 KAg) KBf))))) (b 24 (b 23 K5w K5T) (b 25 Kwp (b 26 Kwq K5U)))) (b 31 (b 29 (b 28 K5V KCR) (b 30 KSa K5x)) (b 33 (b 32 K5y K5z) (b 34 K50 (b 35 KC3 K51)))))) (b 54 (b 45 (b 40 (b 38 (b 37 Kzr Kbk) (b 39 K52 Kd9)) (b 42 (b 41 K53 K54) (b 43 K2H (b 44 Kbn (l (o K55 (q (a (a (a KA9 KBk) KAY) KCr)))))))) (b 49 (b 47 (b 46 K56 Kbw) (b 48 K57 K58)) (b 51 (b 50 KAJ Kb0) (b 52 (l (o Kcm KKS)) (b 53 (l (q (a (a (a KJj KEb) KC8) KC5))) (l (q (a (a (a KJl KAb) KDB) KDC)))))))) (b 63 (b 58 (b 56 K59 (b 57 K6A K6B)) (b 60 (b 59 K6C K6D) (b 61 KDQ (b 62 KDS KDT)))) (b 67 (b 65 (b 64 KDW KcB) (b 66 KcC K6E)) (b 69 (b 68 K6F K6G) (b 70 K6H (b 71 K6I K6J))))))) (b 108 (b 90 (b 81 (b 76 (b 74 (b 73 K5A K5B) (b 75 K5C K5W)) (b 78 (b 77 K6K K5X) (b 79 K5Y (b 80 (l (q (a (a (a (a (a (a (a (a (m 10 KAb) (m (-7) KDs)) KAM) KC8) KcP) KRC) Kgb) (m 10 KAd)) (m 5 KAQ)))) (l (q (a (a (a (a (a (a (a KeV KEO) Kp3) KAY) KFl) KIN) KRk) KTd))))))) (b 85 (b 83 (b 82 (l (q (a (a (a (a K5a (m (-51) KAB)) K5F) (m 161 KAd)) (m 10 KAQ)))) (l (o (q (a KEu KAm)) (q (a (a KsO KAF) KFl))))) (b 84 (l (q (a (a (a (a (a (a KIY K5D) KD6) K5G) KXo) (m 10 KAB)) K5F))) Kc6)) (b 87 (b 86 K5b KL1) (b 88 KFL (b 89 KeX K5e))))) (b 99 (b 94 (b 92 (b 91 (l (o (q (a KzY KMx)) (q (a KpP KOF)))) K2f) (b 93 KJH KF6)) (b 96 (b 95 Keh KFD) (b 97 KpO (b 98 (l (o (q (a KuJ KEO)) (q (a Kvw KDs)))) Kwx)))) (b 103 (b 101 (b 100 (l (o (q (a KuZ KDN)) (q (a KwI KBV)))) K5N) (b 102 KKD Kn3)) (b 105 (b 104 K5f (l (o (q (a KuJ KDN)) (q (a Kvw KBV))))) (b 106 KPo (b 107 (l (o (q (a KuJ KEb)) (q (a Kvw KAb)))) (l (o (q (a Kee KAS)) (q (a KJ3 KAD)))))))))) (b 126 (b 117 (b 112 (b 110 (b 109 (l (o (q (a Kct KBG)) (q (a lX KBE)))) (l (o (q (a KXV KAi)) (q (a KdH KAf))))) (b 111 KvQ K5g)) (b 114 (b 113 (l (o (q (a (k 39) KAv)) (q (a (k (-40)) KAu)))) (l (o (q (a KLG KDI)) (q (a KLH KBd))))) (b 115 KJB (b 116 K5M K5h)))) (b 121 (b 119 (b 118 KEn (l (o (q (a KsG KEi)) (q (a Kap KBN))))) (b 120 (l (o (q (a KKr KAM)) (q (a Kva KAI)))) Kwe)) (b 123 (b 122 K6L (l (o (q (a KPy KER)) (q (a KPz KB7))))) (b 124 K6M (b 125 KxS Kek))))) (b 135 (b 130 (b 128 (b 127 (l (o (q (a (a KP3 KFG) KB7)) (q (a (a KP2 KBI) KER)))) KXc) (b 129 (l (o (q (a KvT KEi)) (q (a KvU KBN)))) (l (o (q (a KUu KCn)) (q (a Kwg KCm)))))) (b 132 (b 131 (l (o (q (a Ke9 KEf)) (q (a KvV KCD)))) K5j) (b 133 K6N (b 134 (l (o (q (a Ktw KBA)) (q (a KwY KA9)))) (l (o (q (a KLs KES)) (q (a KY9 KB0)))))))) (b 139 (b 137 (b 136 Kvu (l (o (q (a (k 37) KEi)) (q (a Kvg KBN))))) (b 138 (l (o (q (a KVp KAR)) (q (a KVq KAQ)))) (l (o (q (a (a KJ3 KDt) KAQ)) (q (a (a Kee KBe) KAR)))))) (b 141 (b 140 (l (o (q (a Kvx KAx)) (q (a (k 78) KAw)))) KxA) (b 142 (l (o (q (a KaB KBq)) (q (a KLt KHM)))) (b 143 KwE K6O)))))))) (b 216 (b 180 (b 162 (b 153 (b 148 (b 146 (b 145 (l (o (q (a (k 47) KEi)) (q (a Kvq KBN)))) (l (o (q (a (k 46) KDI)) (q (a KYz KBd))))) (b 147 KxE (l (o (q (a (a (a KXV KBZ) KHM) KB0)) (q (a (a (a KdH KDJ) KBq) KES)))))) (b 150 (b 149 (l (o (q (a (k 51) KEi)) (q (a Kvi KBN)))) (l (o (q (a (k 152) KEO)) (q (a (k (-153)) KDs))))) (b 151 (l (o (q (a (k 102) KBk)) (q (a Kvt KBQ)))) (b 152 (l (o (q (a Kvl KAt)) (q (a KfB KAq)))) K5k)))) (b 157 (b 155 (b 154 (l (o (q (a (k 55) KEi)) (q (a (k (-56)) KBN)))) (l (o (q (a (k 54) KCn)) (q (a (k (-55)) KCm))))) (b 156 (l (o (q (a KwD KER)) (q (a KwC KB7)))) Kwy)) (b 159 (b 158 (l (o (q (a KVe KCN)) (q (a Kvn KBa)))) (l (o (q (a (k (-62)) KAi)) (q (a (k 61) KAf))))) (b 160 (l (o (q (a (k 63) KEi)) (q (a (k (-64)) KBN)))) (b 161 (l (o (q (a (k 188) KAv)) (q (a (k (-189)) KAu)))) (l (o (q (a (k (-127)) KAx)) (q (a (k 126) KAw))))))))) (b 171 (b 166 (b 164 (b 163 (l (o (q (a KKr KEf)) (q (a Kva KCD)))) (l (o (q (a (k 65) KEi)) (q (a KwF KBN))))) (b 165 (l (o (q (a (k 65) KBA)) (q (a KwF KA9)))) (l (o (q (a (k 98) KAM)) (q (a (k (-99)) KAI)))))) (b 168 (b 167 (l (o (q (a (k 132) KEb)) (q (a (k (-133)) KAb)))) (l (o (q (a (k 30) KAR)) (q (a Kwj KAQ))))) (b 169 (l (o (q (a (a KT6 KDt) KAQ)) (q (a (a KKs KBe) KAR)))) (b 170 (l (o (q (a (k 69) KEi)) (q (a (k (-70)) KBN)))) (l (o (q (a (k 68) KCn)) (q (a (k (-69)) KCm)))))))) (b 175 (b 173 (b 172 (l (o (q (a (a (a (a (a (a (a (a Kpm KCm) KAq) KBd) lX) KBm) KBt) KER) KAF)) (q (a (a (a (a (a (a (a (a (k 34) KCn) KAt) KDI) KAY) KBW) KB3) KB7) KAB)))) Kv3) (b 174 (l (o (q (a (k 73) KEi)) (q (a (k (-74)) KBN)))) (l (o (q (a (k 72) KCn)) (q (a KuM KCm)))))) (b 177 (b 176 (l (o (q (a (a (a (a (a (a (a (a K5L KCm) KAq) KBd) lX) KBm) KBt) KER) KAF)) (q (a (a (a (a (a (a (a (a (k 36) KCn) KAt) KDI) KAY) KBW) KB3) KB7) KAB)))) (l (o (q (a (k 75) KEi)) (q (a (k (-76)) KBN))))) (b 178 (l (o (q (a (k 74) KCn)) (q (a (k (-75)) KCm)))) (b 179 (l (o (q (a (a (a (a (a (a (a (a Kvg KCm) KAq) KBd) lX) KBm) KBt) KER) KAF)) (q (a (a (a (a (a (a (a (a (k 37) KCn) KAt) KDI) KAY) KBW) KB3) KB7) KAB)))) (l (o (q (a KuI KHM)) (q (a Kvd KBq)))))))))) (b 198 (b 189 (b 184 (b 182 (b 181 (l (o (q (a KQF KES)) (q (a KQE KB0)))) (l (o (q (a KsI KAS)) (q (a KsJ KAD))))) (b 183 (l (o (q (a KLG KCN)) (q (a KLH KBa)))) (l (o (q (a KuI KBm)) (q (a Kvd KBW)))))) (b 186 (b 185 Kw3 (l (o (q (a KoU KCN)) (q (a KXJ KBa))))) (b 187 KvZ (b 188 KwG (l (o (q (a (k 124) KDN)) (q (a (k (-125)) KBV)))))))) (b 193 (b 191 (b 190 (l (o (q (a (k 92) KAM)) (q (a Kwc KAI)))) (l (o (q (a (k 62) KAS)) (q (a (k (-63)) KAD))))) (b 192 (l (o (q (a KLs KHM)) (q (a KY9 KBq)))) (l (o (q (a (k 133) KBk)) (q (a (k (-134)) KBQ)))))) (b 195 (b 194 (l (o (q (a KwY KAt)) (q (a Ktw KAq)))) (l (o (q (a KuJ KCN)) (q (a Kvw KBa))))) (b 196 (l (o (q (a (k 145) KEb)) (q (a (k (-146)) KAb)))) (b 197 Kwb (l (o (q (a (k 74) KAS)) (q (a (k (-75)) KAD))))))))) (b 207 (b 202 (b 200 (b 199 (l (o (q (a (k 78) KAS)) (q (a Kvx KAD)))) (l (o (q (a (k 78) KCn)) (q (a Kvx KCm))))) (b 201 (l (o (q (a (k 39) KER)) (q (a (k (-40)) KB7)))) K6P)) (b 204 (b 203 (l (o (q (a (a KaB KBe) KAd)) (q (a (a KLt KDt) KAg)))) (l (o (q (a (k 84) KAS)) (q (a (k (-85)) KAD))))) (b 205 (l (o (q (a (k (-84)) KAi)) (q (a (k 83) KAf)))) (b 206 (l (o (q (a KuY KES)) (q (a Kv4 KB0)))) (l (o (q (a (k 86) KAS)) (q (a Kvo KAD)))))))) (b 211 (b 209 (b 208 (l (o (q (a (k 258) KEO)) (q (a (k (-259)) KDs)))) (l (o (q (a (k (-174)) KAx)) (q (a (k 173) KAw))))) (b 210 (l (o (q (a KLu KEf)) (q (a Kvc KCD)))) (l (o (q (a (a KPz KBe) KAd)) (q (a (a KPy KDt) KAg)))))) (b 213 (b 212 (l (o (q (a (k 92) KAS)) (q (a Kwc KAD)))) (l (o (q (a (k 92) KDI)) (q (a Kwc KBd))))) (b 214 (l (o (q (a (k 44) KAR)) (q (a (k (-45)) KAQ)))) (b 215 (l (o (q (a (k 278) KAv)) (q (a (k (-279)) KAu)))) (l (o (q (a (k 94) KBA)) (q (a (k (-95)) KA9))))))))))) (b 252 (b 234 (b 225 (b 220 (b 218 (b 217 (l (o (q (a (k 94) KAS)) (q (a (k (-95)) KAD)))) (l (o (q (a (k 95) KEi)) (q (a (k (-96)) KBN))))) (b 219 (l (o (q (a (k 47) KBm)) (q (a Kvq KBW)))) (l (o (q (a KT6 KBq)) (q (a KKs KHM)))))) (b 222 (b 221 (l (o (q (a (k 98) KAS)) (q (a (k (-99)) KAD)))) (l (o (q (a Kvf KBp)) (q (a Kve KBo))))) (b 223 K5l (b 224 (l (o (q (a (k 102) KAS)) (q (a Kvt KAD)))) (l (o (q (a (k 102) KCn)) (q (a Kvt KCm)))))))) (b 229 (b 227 (b 226 (l (o (q (a (k 51) KER)) (q (a Kvi KB7)))) (l (o (q (a (a KJ3 KBe) KAd)) (q (a (a Kee KDt) KAg))))) (b 228 (l (o (q (a KfB KHM)) (q (a Kvl KBq)))) (l (o (q (a (k 110) KAS)) (q (a (k (-111)) KAD)))))) (b 231 (b 230 (l (o (q (a (k 110) KDI)) (q (a (k (-111)) KBd)))) (l (o (q (a (k 54) KES)) (q (a (k (-55)) KB0))))) (b 232 (l (o (q (a (k 225) KEb)) (q (a (k (-226)) KAb)))) (b 233 (l (o (q (a (a (a KwC KBZ) KHM) KB0)) (q (a (a (a KwD KDJ) KBq) KES)))) (l (o (q (a (k 114) KAS)) (q (a (k (-115)) KAD))))))))) (b 243 (b 238 (b 236 (b 235 (l (o (q (a (k (-114)) KAi)) (q (a (k 113) KAf)))) (l (o (q (a (k (-58)) KAt)) (q (a (k 57) KAq))))) (b 237 K5m (l (o (q (a (k 118) KAS)) (q (a (k (-119)) KAD)))))) (b 240 (b 239 (l (o (q (a (k 354) KEO)) (q (a (k (-355)) KDs)))) (l (o (q (a (k 59) KEf)) (q (a (k (-60)) KCD))))) (b 241 (l (o (q (a (a KvV KBe) KAd)) (q (a (a Ke9 KDt) KAg)))) (b 242 K5n (l (o (q (a (k 126) KAS)) (q (a (k (-127)) KAD)))))))) (b 247 (b 245 (b 244 (l (o (q (a (k 378) KAv)) (q (a (k (-379)) KAu)))) (l (o (q (a (k (-254)) KAx)) (q (a (k 253) KAw))))) (b 246 (l (o (q (a (k 190) KAM)) (q (a (k (-191)) KAI)))) (l (o (q (a (k 254) KBk)) (q (a (k (-255)) KBQ)))))) (b 249 (b 248 (l (o (q (a (k 128) KBA)) (q (a (k (-129)) KA9)))) (l (o (q (a (k 257) KDN)) (q (a (k (-258)) KBV))))) (b 250 (l (o (q (a (k 128) KAS)) (q (a (k (-129)) KAD)))) (b 251 (l (o (q (a (k 62) KAR)) (q (a (k (-63)) KAQ)))) (l (o (q (a (k 64) KBm)) (q (a Kwk KBW)))))))))) (b 270 (b 261 (b 256 (b 254 (b 253 (l (o (q (a (k 130) KAS)) (q (a (k (-131)) KAD)))) (l (o (q (a (k 130) KCn)) (q (a (k (-131)) KCm))))) (b 255 (l (o (q (a (a (a (a (a (a (a (a KwF KCm) KAq) KBd) lX) KBm) KBt) KER) KAF)) (q (a (a (a (a (a (a (a (a (k 65) KCn) KAt) KDI) KAY) KBW) KB3) KB7) KAB)))) (l (o (q (a KsI KHM)) (q (a KsJ KBq)))))) (b 258 (b 257 (l (o (q (a (k 134) KAS)) (q (a (k (-135)) KAD)))) (l (o (q (a (a (a (a (a (a (a (a KEM KA2) KAq) lX) yO) KAD) KEJ) KER) KAF)) (q (a (a (a (a (a (a (a Kcv KAt) KAY) KEL) KAS) KBD) KB7) KAB))))) (b 259 KJ7 (b 260 KFI KWP)))) (b 265 (b 263 (b 262 Kor Kw9) (b 264 (l (o (q (a KwD KCN)) (q (a KwC KBa)))) KwJ)) (b 267 (b 266 (l (o (q (a KsI KCN)) (q (a KsJ KBa)))) KxB) (b 268 Kwm (b 269 (l (o (q (a KKr KCN)) (q (a Kva KBa)))) (l (o (q (a KVe KEH)) (q (a Kvn KBh))))))))) (b 279 (b 274 (b 272 (b 271 (l (o (q (a (k 34) KCN)) (q (a Kpm KBa)))) (l (o (q (a (a (a (a KFH KHM) KER) KCD) KAd)) (q (a (a (a (a KFG KBq) KB7) KEf) KAg))))) (b 273 KLy KSB)) (b 276 (b 275 KLJ (l (o (q (a (a (a (a yO KCG) KCN) KBh) KAF)) (q (a (a (a (a KVB KBT) KBa) KEH) KAB))))) (b 277 (l (q (a KpG KCU))) (b 278 (l (q (a KpH KCX))) KFe)))) (b 283 (b 281 (b 280 (l (o (q (a lX KAP)) (o (q (a KxU KAP)) (q (a K0K KAP))))) (l (q (a KAY KAL)))) (b 282 K6Q (l (o Kcm (q (a KAT KEC)))))) (b 285 (b 284 (l (o KdK KAX)) KG0) (b 286 KFx (b 287 KPt (l (o (q (a (a (a (a (a (a (a KA6 KAt) KAY) KEL) KAS) KBD) KB7) KAB)) (q (a (a (a (a (a (a (a KEd KAq) lX) yO) KAD) KEJ) KER) KAF))))))))))))) (d 281 (s 8 12 12 0x7028024c210e40161860260160160511a601) (d 4 (d 281 (d 279 (d 286 (s 8 13 14 0x2002702080840918010e10d2004802a003009875404601) (s 8 12 14 0x4017021011012c110e201a18801400a01601620601)) (d 279 (s 8 12 15 0xe023013004c220e601e18e01c00e00200c07217202c01) (d 286 (s 8 12 14 0xe017031001027c0110118803b00601403119b02601) (s 8 12 13 0x8017031001014c1110c18802b0160140311c601)))) (s 8 12 12 0xe023024c220e601b0fc08e02b00208217204)) (d 44 (d 283 (s 8 13 14 0x2a010042610c42c2a402b0158018012034018c5d805401) (s 8 13 14 0x2a016042610c42c27001201580d8012034018c5d805401)) (d 101 (d 287 (s 8 12 17 0x4029b6411110401812401401802500400603400101118402801) (s 8 12 16 0xc021b6411110c01812400800404d00400602401101118404)) (d 10 (s 7 9 3 0x565008a) (d 285 (s 8 12 14 0x4007b6811110a18a02a00400607510400405402801) (s 8 13 18 0x8015c818848060248002002006405200600480c8063102001015805401))))))) ⟨⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR1 r5⟩,⟨OR1 r6,OR1 r7⟩⟩,⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,⟨OR1 r9,OR1 NG⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 NZ,OR1 OI⟩,⟨OR1 Pc,OR1 OP⟩⟩,⟨⟨OR1 LQ,OR1 LQ⟩,⟨OR1 Oc,⟨OR1 Oc,OR1 Ot⟩⟩⟩⟩,⟨⟨⟨OR1 PM,OR1 Qo⟩,⟨OR1 My,OR1 My⟩⟩,⟨⟨OR1 NA,OR1 VH⟩,⟨OR1 Sl,⟨OR1 PZ,OR1 PZ⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Oe,OR1 Oe⟩,⟨OR1 Rb,OR1 Rb⟩⟩,⟨⟨OR1 TM,OR1 TM⟩,⟨OR1 St,⟨OR1 St,OR1 Sx⟩⟩⟩⟩,⟨⟨⟨OR1 Sx,OR1 Vh⟩,⟨OR1 Vh,OR1 Ux⟩⟩,⟨⟨OR1 Ux,OR1 r57⟩,⟨OR1 Wi,⟨OR1 Wi,OR1 lS⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR1 r64,OR1 r66⟩,⟨OR1 yU,OR1 iW⟩⟩,⟨⟨OR1 kQ,OR1 lG⟩,⟨OR1 r77,⟨OR1 r79,OR1 zO⟩⟩⟩⟩,⟨⟨⟨OR1 r99,OR1 AUs⟩,⟨OR1 no,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR1 BC6,⟨OR1 BC6,OR1 dji⟩⟩⟩⟩,⟨⟨⟨OR1 Ajo,OR1 Ajo⟩,⟨OR1 sc,OR1 AIn⟩⟩,⟨⟨OR1 AIn,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(min (oR) (NC-zm))
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Gap74.uci (b 23 (b 11 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 8 (b 6 (l zX) (b 7 (l zY) (l NN))) (b 9 (l za) (b 10 (l zd) (l oR))))) (b 17 (b 14 (b 12 (l AGD) (b 13 (l AGb) (l ADj))) (b 15 (l AGE) (b 16 (l AL0) (l AK3)))) (b 20 (b 18 (l AJZ) (b 19 (l AIu) (l ASM))) (b 21 (l ANv) (b 22 (l AQL) (l YM)))))) (b 34 (b 28 (b 25 (b 24 (l zg) (l Ki)) (b 26 (l zh) (b 27 (l zk) (l zl)))) (b 31 (b 29 (l zm) (b 30 (l XL) (l sZ))) (b 32 (l oE) (b 33 (l ALA) (l zo))))) (b 40 (b 37 (b 35 (l zs) (b 36 (l NC) (l zv))) (b 38 (l zy) (b 39 (l KQ) (l LO)))) (b 43 (b 41 (l OR) (b 42 (l ((zk)/2)) (l (zl/2)))) (b 44 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (b 45 (l ((zm+1)/2)) (l NQ))))))) (b 95 (b 47 (b 23 (b 11 (b 5 (b 2 K1n (b 3 KJX (b 4 K5p K0p))) (b 8 (b 6 K5q (b 7 K5r KHb)) (b 9 K5s (b 10 K5t K5u)))) (b 17 (b 14 (b 12 (l (o Kjz KGi)) (b 13 KG0 KLc)) (b 15 K5v (b 16 (l (q (a (a KE0 KAd) KDe))) Khy))) (b 20 (b 18 KhM (b 19 K0P (l (q (a KpR KJ9))))) (b 21 K47 (b 22 (l (q (a Kdu KEY))) K5S))))) (b 35 (b 29 (b 26 (b 24 K5w (b 25 K5T Kwq)) (b 27 K5U (b 28 K5V KCR))) (b 32 (b 30 K09 (b 31 K5x K5y)) (b 33 K5z (b 34 K50 KC3)))) (b 41 (b 38 (b 36 K51 (b 37 K1A K1B)) (b 39 KAU (b 40 K52 Kd9))) (b 44 (b 42 K53 (b 43 K54 Kbn)) (b 45 (l (o K55 (q (a (a (a KJS KBk) KAY) KCr)))) (b 46 K1D K56)))))) (b 71 (b 59 (b 53 (b 50 (b 48 Kbw (b 49 K57 K58)) (b 51 K1E (b 52 (l (o Kcm KKS)) Kb1))) (b 56 (b 54 Kb2 K59) (b 57 K6A (b 58 K6B K6C)))) (b 65 (b 62 (b 60 K6D (b 61 KDW KcB)) (b 63 K6E (b 64 K6F K6G))) (b 68 (b 66 K6H (b 67 K6I (l (q (a (a (a (a (a (a KKp KcF) (m (-20) KAI)) KC8) KDd) KAO) KBG))))) (b 69 K6J (b 70 K5A K5B))))) (b 83 (b 77 (b 74 (b 72 K5C (b 73 K5W K6K)) (b 75 K5X (b 76 K5Y (l (q (a (a (a (a (a (a (a (a (a (k 39) (m 10 KAb)) (m (-7) KDs)) KAM) KC8) KcP) KRC) Kgb) (m 10 KAd)) (m 5 KAQ))))))) (b 80 (b 78 (l (q (a (a (a (a (a (a (a (a KLG KeV) KEO) Kp3) KAY) KFl) KIN) KRk) KTd))) (b 79 (l (q (a (a (a (a (a (a (a (k 52) (m 13 KAb)) (m (-20) KAI)) KC8) KPe) Kh0) (m 16 KAd)) (m 8 KAQ)))) (l (q (a (a (a (a (a (a (a (a (a (a (k 36) (m 9 KAb)) K5Z) KOg) K2D) K5E) KTF) Kgb) (m 27 KAd)) KTd) Kc8))))) (b 81 (l (q (a (a (a (a (a (a Kvl K5D) KD6) K5G) KXo) (m 10 KAB)) K5F))) (b 82 KFI KeX)))) (b 89 (b 86 (b 84 KJH (b 85 (l (o (q (a KCG KMx)) (q (a KEy KOF)))) KJ7)) (b 87 KEe (b 88 K5b KPr))) (b 92 (b 90 (l (o (q (a KC7 KHO)) (q (a KGQ KIJ)))) (b 91 KNd KKD)) (b 93 KL6 (b 94 KFL KP7))))))) (b 142 (b 118 (b 106 (b 100 (b 97 (b 96 KdN KF6) (b 98 KL4 (b 99 Ka2 K6P))) (b 103 (b 101 K5e (b 102 Kn1 (l (o (q (a KSM KAt)) (q (a KBj KAq)))))) (b 104 Kw1 (b 105 (l (o (q (a KKr KDN)) (q (a Kva KBV)))) Kw2)))) (b 112 (b 109 (b 107 KJB (b 108 (l (o (q (a (k 52) KEO)) (q (a (k (-53)) KDs)))) (l (o (q (a KsI KEb)) (q (a KsJ KAb)))))) (b 110 (l (o (q (a KoU KCn)) (q (a KXJ KCm)))) (b 111 (l (o (q (a KLt KEf)) (q (a KaB KCD)))) (l (o (q (a (k 56) KAv)) (q (a (k (-57)) KAu))))))) (b 115 (b 113 KI5 (b 114 K5J (l (o (q (a (k 30) KAM)) (q (a Kwj KAI)))))) (b 116 (l (o (q (a Kv4 KAx)) (q (a KuY KAw)))) (b 117 (l (o (q (a KZE KAi)) (q (a KZD KAf)))) Kvh))))) (b 130 (b 124 (b 121 (b 119 (l (o (q (a KFB KCN)) (q (a KFC KBa)))) (b 120 (l (o (q (a KKs KBA)) (q (a KT6 KA9)))) (l (o (q (a KdH KAR)) (q (a KXV KAQ)))))) (b 122 Kwa (b 123 K2g (l (o (q (a KBw KDt)) (q (a KFQ KBe))))))) (b 127 (b 125 Kvu (b 126 (l (o (q (a KoU KBm)) (q (a KXJ KBW)))) (l (o (q (a Kvd KAt)) (q (a KuI KAq)))))) (b 128 Kw3 (b 129 KxA (l (o (q (a KZD KEf)) (q (a KZE KCD)))))))) (b 136 (b 133 (b 131 (l (o (q (a (a KPz KFG) KB7)) (q (a (a KPy KBI) KER)))) (b 132 KxD (l (o (q (a KVe KER)) (q (a Kvn KB7)))))) (b 134 (l (o (q (a (a KXV KFG) KB7)) (q (a (a KdH KBI) KER)))) (b 135 KxF (l (o (q (a (k 72) KAM)) (q (a KuM KAI))))))) (b 139 (b 137 Kvs (b 138 (l (o (q (a (a KiE KBd) KBm)) (q (a (a Kpk KDI) KBW)))) (l (o (q (a Kpk KAR)) (q (a KiE KAQ)))))) (b 140 KxG (b 141 (l (o (q (a Kvw KAt)) (q (a KuJ KAq)))) (l (o (q (a KJ3 KBq)) (q (a Kee KHM)))))))))) (b 166 (b 154 (b 148 (b 145 (b 143 (l (o (q (a KwC KAt)) (q (a KwD KAq)))) (b 144 (l (o (q (a (a (a (a (a (a Knn lX) KCN) KAb) KBk) KAi) KCe)) (q (a (a (a (a (a (a Knm KAY) KBa) KEb) KBQ) KAf) KC7)))) (l (o (q (a (k 57) KEi)) (q (a (k (-58)) KBN)))))) (b 146 (l (o (q (a (k 115) KBk)) (q (a (k (-116)) KBQ)))) (b 147 (l (o (q (a (k 114) KEb)) (q (a (k (-115)) KAb)))) (l (o (q (a (k 58) KAS)) (q (a Kv6 KAD))))))) (b 151 (b 149 (l (o (q (a KUu KES)) (q (a Kwg KB0)))) (b 150 (l (o (q (a (k 59) KCn)) (q (a (k (-60)) KCm)))) (l (o (q (a (k 120) KDN)) (q (a (k (-121)) KBV)))))) (b 152 (l (o (q (a (k 60) KDI)) (q (a (k (-61)) KBd)))) (b 153 (l (o (q (a KFH KHM)) (q (a KFG KBq)))) (l (o (q (a KIf KHG)) (q (a KBN KHE)))))))) (b 160 (b 157 (b 155 K5c (b 156 KEs KP0)) (b 158 K5f (b 159 KfF Kcb))) (b 163 (b 161 KEn (b 162 Kwi K5K)) (b 164 Kww (b 165 (l (o (q (a (k (-53)) KAx)) (q (a (k 52) KAw)))) (l (o (q (a (k 51) KDN)) (q (a Kvi KBV))))))))) (b 178 (b 172 (b 169 (b 167 Kvp (b 168 (l (o (q (a KuJ KEi)) (q (a Kvw KBN)))) K6N)) (b 170 Kwz (b 171 K3T KxC))) (b 175 (b 173 (l (o (q (a KuY KEi)) (q (a Kv4 KBN)))) (b 174 (l (o (q (a (k 45) KEi)) (q (a (k (-46)) KBN)))) (l (o (q (a (k 99) KDN)) (q (a (k (-100)) KBV)))))) (b 176 (l (o (q (a (k 106) KEb)) (q (a (k (-107)) KAb)))) (b 177 Kwy (l (o (q (a (k (-120)) KAx)) (q (a (k 119) KAw)))))))) (b 184 (b 181 (b 179 (l (o (q (a (k 58) KCn)) (q (a Kv6 KCm)))) (b 180 (l (o (q (a (k 59) KDI)) (q (a (k (-60)) KBd)))) Kw9)) (b 182 (l (o (q (a (k 30) KBp)) (q (a Kwj KBo)))) (b 183 K6M (l (o (q (a (a (a (a (a (a KEM KCr) KDN) KAY) KBN) KBm) KB7)) (q (a (a (a (a (a (a KAA KCs) KBV) lX) KEi) KBW) KER))))))) (b 187 (b 185 KKR (b 186 (l (o (q (a KL7 KAP)) (o (q (a (a KBw KFs) KAP)) (q (a K2B KAP))))) K6Q)) (b 188 KDM (b 189 KZm KO6)))))))) (d 186 (s 7 14 13 0x46916302025806613980a6820c043020204090a228301) (d 106 (s 5 11 8 0xb22b0212818a710a2d48c) (d 3 (d 186 (d 187 (s 7 11 15 0x9408c89180e40082a048050058020142b02180a01) (d 185 (d 189 (s 7 11 22 0x1009001003390c88d40240601202404209012048050048008112b22080881) (s 7 12 18 0xc0160038038024d61908de01701402c0460030a402401118688103)) (d 185 (s 7 13 16 0x4002004ce30c0800805603513a81540420030108ad820202301) (s 7 12 16 0x8008026710d201101813802781300601503091708301601)))) (s 7 13 14 0x1d230c0812c06916207a81520420010108ad820202101)) (d 188 (s 7 12 16 0x151219111806082084404802801380680082293808381681) (d 91 (s 7 11 17 0x1604144478040511080900702e02e0300102327c21c0e01) (d 9 (s 7 9 3 0x5410089) (s 7 14 20 0x5ac60c0809401a40040502202020802902a4043801800082064ec0104001050e04681))))))) ⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR1 r5⟩⟩⟩,⟨⟨OR1 r6,⟨OR1 r7,OR1 r7⟩⟩,⟨OR1 r8,⟨OR1 r8,OR1 r9⟩⟩⟩⟩,⟨⟨⟨OR1 NG,⟨OR1 NZ,OR1 OI⟩⟩,⟨OR1 OZ,⟨OR1 Pc,OR1 OP⟩⟩⟩,⟨⟨OR1 LQ,⟨OR1 LQ,OR1 Oc⟩⟩,⟨OR1 Ot,⟨OR1 O6,OR1 PM⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Qo,⟨OR1 My,OR1 My⟩⟩,⟨OR1 VH,⟨OR1 Sl,OR1 PZ⟩⟩⟩,⟨⟨OR1 PZ,⟨OR1 Oe,OR1 Oe⟩⟩,⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩⟩⟩,⟨⟨⟨OR1 TM,⟨OR1 Sx,OR1 Vh⟩⟩,⟨OR1 Ux,⟨OR1 Ux,OR1 r57⟩⟩⟩,⟨⟨OR1 Wi,⟨OR1 Wi,OR1 r61⟩⟩,⟨OR1 lS,⟨OR1 r64,OR1 r66⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 yU,⟨OR1 iW,OR1 kQ⟩⟩,⟨OR1 lG,⟨OR1 r77,OR1 r79⟩⟩⟩,⟨⟨OR1 zO,⟨OR1 r83,OR1 r98⟩⟩,⟨OR1 no,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR1 Bu5,⟨OR1 Ajo,OR1 sc⟩⟩,⟨(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K4 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((za+1-1-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let oE:ℤ:=(max (0) (NC-oR-za))
  let AQL:ℤ:=((1+oE)/2)
  let XQ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let tF:ℤ:=(max (za+3*1) (XQ))
  let ALA:ℤ:=(if 0<zg then 1 else 0)
  let AGD:ℤ:=((za)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((zX)/2)
  let AGE:ℤ:=((zU)/2)
  let AL0:ℤ:=((NN)/2)
  let AK3:ℤ:=((zR-zT)/4)
  let AJZ:ℤ:=((zg-KQ)/4)
  let AIu:ℤ:=((AGE)/2)
  let ASM:ℤ:=((ADj)/2)
  let ANv:ℤ:=((AL0)/2)
  exact Gap74.uci (b 23 (b 11 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 8 (b 6 (l zX) (b 7 (l zY) (l NN))) (b 9 (l za) (b 10 (l zd) (l WQ))))) (b 17 (b 14 (b 12 (l oR) (b 13 (l AGD) (l AGb))) (b 15 (l ADj) (b 16 (l AGE) (l AL0)))) (b 20 (b 18 (l AK3) (b 19 (l AJZ) (l AIu))) (b 21 (l ASM) (b 22 (l ANv) (l AQL)))))) (b 35 (b 29 (b 26 (b 24 (l YM) (b 25 (l zg) (l Ki))) (b 27 (l zh) (b 28 (l zk) (l zl)))) (b 32 (b 30 (l zm) (b 31 (l oE) (l XQ))) (b 33 (l tF) (b 34 (l ALA) (l zo))))) (b 41 (b 38 (b 36 (l NQ) (b 37 (l zs) (l NC))) (b 39 (l zv) (b 40 (l zy) (l KQ)))) (b 44 (b 42 (l LO) (b 43 (l OR) (l ((zk)/2)))) (b 45 (l (zl/2)) (b 46 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (l ((zm+1)/2)))))))) (b 95 (b 47 (b 23 (b 11 (b 5 (b 2 (b 1 (l (q (a KKM KAE))) (l (q (a (a KKZ KAu) KAG)))) (b 3 (l (q (a KLe KBE))) (b 4 (l (q (a KAv KBG))) KCS))) (b 8 (b 6 (l (q (a KtY lX))) (b 7 (l (o KQt (q (a KtZ KAY)))) (l (q (a KKd KB1))))) (b 9 (l (q (a KAi KB5))) (b 10 (l (q (a (a KFK KCe) KJN))) (l (q (a (a (a K3S KFo) KAY) KAb))))))) (b 17 (b 14 (b 12 (l (o (q (a Kdx KIQ)) (q (a (a (a (a KFJ KC7) KCp) lX) KEb)))) (b 13 (l (q (a (a KFK KCf) KAY))) (l (q (a KCf KC7))))) (b 15 (l (o (q (a (a KBw KCg) lX)) (q (a KCg KCe)))) (b 16 (l (o (q KEu) KFf)) KBK))) (b 20 (b 18 KKa (b 19 (l (q (a (a KCD KAr) KIh))) (l (q (a KBV KJ8))))) (b 21 (l (q (a KDG KEZ))) (b 22 (l (q (a KBd KTS))) (l (q (a Kdu KSk)))))))) (b 35 (b 29 (b 26 (b 24 Kuq (b 25 (l (q (a (a KCD KAr) KG9))) (l (q (a (a Kh3 KAo) KHC))))) (b 27 Kd1 (b 28 Kwr Kws))) (b 32 (b 30 K1q (b 31 K08 KCR)) (b 33 (l (q KMW)) (b 34 (l (q (a (a (a lX KAb) KOg) KAm))) (l (q (a (a (a KAY KEb) KOl) KAj))))))) (b 41 (b 38 (b 36 (l (q (a (a KAT KAM) KCE))) (b 37 (l (q (a Kcx KCI))) KJX)) (b 39 (l (q (a KAv KJx))) (b 40 (l (q (a Ke0 KDs))) Kd9))) (b 44 (b 42 (l (q KP4)) (b 43 KHt (l (q (a (a KAI KCk) KA6))))) (b 45 (l (q (a (a KAM KFl) KA2))) (b 46 (l (q (a KFn KCL))) (l (q (a KCo KCP))))))))) (b 71 (b 59 (b 53 (b 50 (b 48 (l (o (q (a K6R KEJ)) (q (a (a (a KGY KAv) KAY) KCr)))) (b 49 (l (q (a (a (a (a (a KAM KEf) lX) KAq) KB0) KCm))) Ktg)) (b 51 (l (q (a KBC KA3))) (b 52 Kbx (l (q (a KAj KAF)))))) (b 56 (b 54 (l (q (a KAm KAB))) (b 55 KOD (l (o KDX (q (a KaM KDs)))))) (b 57 (l (q (a KKm KDs))) (b 58 (l (o KEt KKO)) (l (q (a (a (a KC6 KEO) KC8) KC5))))))) (b 65 (b 62 (b 60 (l (q (a (a (a KDA KDs) KDB) KDC))) (b 61 (l (q (a (a (a (a (a KDE KAM) KCE) KBQ) KC8) KC5))) (l (q (a (a (a (a (a KDF KAI) KCI) KBk) KDB) KDC))))) (b 63 (l (q (a (a (a (a (a KDG KAM) KCE) KAx) lX) KCs))) (b 64 (l (q (a (a (a (a (a KDH KAI) KCI) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KAM) KEf) KAr) lX) KAq)))))) (b 68 (b 66 (l (q (a (a (a (a (a KDI KAI) KCD) KAo) KAY) KAt))) (b 67 KDQ KDS)) (b 69 KDT (b 70 KDW (l (q (a KCD KEN)))))))) (b 83 (b 77 (b 74 (b 72 (l (q (a KEf KCK))) (b 73 (l (q (a KAj KA6))) KdY)) (b 75 (l (q (a (a KBk KJZ) KAM))) (b 76 (l (o KKY (q (a (a KBQ KKL) KAI)))) KdZ))) (b 80 (b 78 Kda (b 79 (l (q (a (a (a (a (a (a KLp (m 15 KDs)) Kdb) KC8) KDd) KOl) KDe))) (l (q (a (a KEf KAo) KIg))))) (b 81 (l (q (a KDN KJ9))) (b 82 (l (q (a KDH KEY))) (l (q (a KDI KSk))))))) (b 89 (b 86 (b 84 KvM (b 85 (l (q (a KG9 KAd))) (l (q (a K1L KB7))))) (b 87 (l (o (q (a (a KDq KB7) KBW)) (q (a (a KIJ KB7) KBW)))) (b 88 (l (q (a (a (a (a (a (a (a (a (a Ktw (m 10 KDs)) (m (-7) KBQ)) KAR) KC8) KcP) (m (-7) KAI)) Kgn) (m 10 KAo)) KYX))) (l (q (a (a (a (a (a (a (a (a Kee KlM) KBk) (m (-3) KAQ)) KAY) KFl) KD2) (m 6 KAo)) KRg)))))) (b 92 (b 90 (l (q (a (a (a (a (a (a (a (k 44) (m 13 KDs)) Kdb) KC8) KPe) KIB) (m 16 KAo)) (m 8 KAd)))) (b 91 (l (q (a (a (a (a (a (a (a (a (a (a KwD (m 9 KDs)) (m (-6) KBQ)) KKL) K2D) K5E) KNV) Kgn) (m 27 KAo)) KRg) KwX))) (l (q (a (a (a (a (a (a (a (a (k 66) (m 23 KDs)) (m (-17) KBQ)) KeN) (m 90 yO)) (m (-51) KAI)) (m 14 KBI)) (m 161 KAo)) (m 10 KAd)))))) (b 93 (l (q (a (a (a (a (a (a KJ3 K5Z) KFs) K5G) KXo) KPO) (m 14 KBI)))) (b 94 KRS KJ7))))))) (b 143 (b 119 (b 107 (b 101 (b 98 (b 96 KLz (b 97 (l (o (q Kp1) (q Kh6))) KK3)) (b 99 KF3 (b 100 Ka2 KfH))) (b 104 (b 102 Kwv (b 103 KLJ (l (o (q (a KFQ KHM)) (q (a KBw KBq)))))) (b 105 KEn (b 106 K2e K5d)))) (b 113 (b 110 (b 108 (l (o (q (a KCN KHO)) (q (a KF1 KIJ)))) (b 109 (l (o (q (a KP3 KHM)) (q (a KP2 KBq)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a KPy KAt) KAw) KFl) KBI) KBm) KIe) KMx) KBo) KCI) KlM) KAI) KRo) KAW) KAo)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a KPz KAq) KAx) KCk) KFG) KBW) KIc) KOF) KBp) KCE) KaR) KAM) KT1) KAT) KAr)))))) (b 111 KIW (b 112 Kn2 (l (o (q (a KLK KHG)) (q K1L)))))) (b 116 (b 114 (l (o (q (a (a KZI KAo) KHC)) (q (a (a KZJ KAr) KG9)))) (b 115 KEe KL4)) (b 117 KXc (b 118 Kww (l (o (q (a KFE KHM)) (q (a KFF KBq))))))))) (b 131 (b 125 (b 122 (b 120 KSB (b 121 KFL KJL)) (b 123 (l (o (q (a KdH KEJ)) (q (a KXV KBD)))) (b 124 KfG KFI))) (b 128 (b 126 (l (o (q (a KdH KAW)) (q (a KXV KAT)))) (b 127 Kwn (l (o (q (a (a Kh4 KAo) KHC)) (q (a (a (a KFK KCD) KAr) KG9)))))) (b 129 (l (o (q KJT) (q KAI))) (b 130 KvQ KGF)))) (b 137 (b 134 (b 132 KvR (b 133 Kef KwA)) (b 135 (l (o (q (a KY9 KAS)) (q (a KLs KAD)))) (b 136 KpO (l (o (q (a (k 36) KDN)) (q (a K5L KBV))))))) (b 140 (b 138 (l (o (q (a Kvg KAx)) (q (a (k 37) KAw)))) (b 139 (l (o (q (a KuI KCn)) (q (a Kvd KCm)))) Kw2)) (b 141 (l (o (q (a KBj KDt)) (q (a KSM KBe)))) (b 142 K5i K6O)))))) (b 167 (b 155 (b 149 (b 146 (b 144 K6L (b 145 (l (o (q (a KLu KEO)) (q (a Kvc KDs)))) (l (o (q (a (k 69) KBk)) (q (a (k (-70)) KBQ)))))) (b 147 (l (o (q (a KdH KEf)) (q (a KXV KCD)))) (b 148 Kw5 (l (o (q (a (a KEC KAv) KBG)) (q (a KAu KBE))))))) (b 152 (b 150 (l (o (q (a KfB KEJ)) (q (a Kvl KBD)))) (b 151 (l (o (q (a KLG KEN)) (q (a KLH KCK)))) (l (o (q (a (a (a (a KEj KB3) KEf) KCK) KAo)) (q (a (a (a (a KEi KBt) KCD) KEN) KAr)))))) (b 153 (l (q (a KDs KTl))) (b 154 (l (q (a KEO KLh))) (l (q (a (a KBQ KA6) KDb))))))) (b 161 (b 158 (b 156 (l (q (a (a KBk KA2) KDa))) (b 157 KJd (l (o KDX (o (q KKM) (q (a (a KAY KAu) KCd))))))) (b 159 (l (o KDX (o (q KKM) (q (a KKM KKH))))) (b 160 (l (q (a KKn KAv))) (l (o (q (a KBk KFJ)) (q (a (a (a KBk KFJ) KCp) KAW))))))) (b 164 (b 162 (l (o (q (a K6R KGw)) (q (a (a (a K6R KEC) KAY) KCr)))) (b 163 (l (o (q (a KL7 KBA)) (o (q (a (a KBw KIQ) KBA)) (q (a (a (a (a lX KEb) KFJ) KCp) KBA))))) (l (o KKY (o (q (a (a KRo KA9) KuG)) (q (a (a KRo KA6) KA7))))))) (b 165 (l (o KDX (q (a KnW KAA)))) (b 166 (l (o KL8 (o (q KL9) (q (a KnW KAA))))) (l (o KEt (q (a KAj KEC))))))))) (b 179 (b 173 (b 170 (b 168 (l (o (q (a KCD KEC)) KLZ)) (b 169 KDM KO6)) (b 171 KFx (b 172 KEk KQD))) (b 176 (b 174 KVC (b 175 (l (o (q (a (a (a (a (a (a KIZ KcY) KpL) KiM) KlM) KCZ) (m (-5) KAI))) (q (a (a (a (a (a (a KIY Ko0) KV8) KiK) KaR) KCb) (m 5 KAI))))) (l (o (q (a (a (a (a KBN KB3) KEf) KCK) KAo)) (q (a (a (a (a KIf KBt) KCD) KEN) KAr)))))) (b 177 (l (o (q (a KBT KEJ)) (q (a KNc KBD)))) (b 178 (l (o (q (a KCv KCn)) (q (a (a KEM KA0) KCm)))) KSO)))) (b 185 (b 182 (b 180 (l (o (q (a KAL KAz)) (q (a KEK KA0)))) (b 181 KKD KzA)) (b 183 (l (o (q (a KCO KBN)) (q (a KWO KEi)))) (b 184 (l (o (q (a KAM KBI)) (q (a KLa KFG)))) KE4))) (b 188 (b 186 (l (o (q (a (a (a (a (a (a KBj KcY) KpL) KiM) KlM) KCZ) (m (-5) KAI))) (q (a (a (a (a (a (a KSM Ko0) KV8) KiK) KaR) KCb) (m 5 KAI))))) (b 187 (l (o (q (a (a (a KGK KES) KCD) KAI)) (q (a (a (a KGM KB0) KEf) KAM)))) KGX)) (b 189 (l (o (q (a KD3 KFG)) (q (a (a KEC KEA) KBI)))) (b 190 (l (o (q (a (a (a (a K3b KAY) KES) KCD) KAI)) (q (a (a (a (a (a KQI KAq) lX) KB0) KEf) KAM)))) (l (o (q (a KAz KCG)) (q (a KSD KBT)))))))))))) (d 174 (s 7 9 2 0x2a2dc) (d 167 (d 57 (s 7 8 2 0xedb9) (d 171 (s 7 9 4 0x81b5d2ab9) (d 166 (s 8 9 2 0x201a6) (d 165 (d 173 (d 163 (d 168 (s 7 12 14 0x105600603a5850140b30030e40278638138040e390) (d 124 (s 6 10 13 0x8890626ec50186e02905816084117183) (d 169 (s 6 12 18 0x600300603a26b1f151501a0660260218160060ba02b4614114fe50) (s 6 12 16 0x60030482671f05140120660430018160c20224604104f550)))) (d 160 (d 172 (d 124 (d 69 (s 6 10 13 0x802158181063ecdc2619803118b709e9) (d 67 (d 168 (s 5 10 15 _hJ) (d 190 (s 6 10 16 0x83c40210822210346deb41cc2411022084d308e9) (d 169 (s 7 11 12 0xa288050090b5aa6050120210280112293) (d 163 (d 182 (d 170 (d 181 (s 5 11 16 0x60f01c2451f73e124c6201084e08810323426c8c71a3) (s 7 11 15 0x102a0215540c81080a061010310120110223d08883)) (s 5 12 16 0x80b88118134991f4df0294083431045020810cf358400191)) (s 5 10 18 0x4414847f9f1308680a0150982408ad80a018862f24623)) (s 7 11 15 0x1451010802022256710010a6050210010280112293))))) (s 6 11 15 0x14150008983ee7c2908380280a01111106604d0983))) (d 69 (s 6 11 17 _hK) (d 168 (s 5 10 14 _hL) (d 67 (d 169 (s 6 11 18 (KB _hK 155 0x101003c0681)) (d 190 (d 163 (d 162 N9 (d 162 (d 164 (s 5 9 18 0x3228361a00402540109b65f15b090441adc0ab110) (s 7 12 21 _hM)) (s 7 12 19 _hN))) (d 162 (s 7 11 15 0x183c80a036082004310268ec1480c9510b00a4c390) (d 164 (d 162 (s 6 11 18 0x300303e00700e08a3d3e145c0846c08c00c0e0638a8082c510) (s 5 11 20 0x905801819c01c03992f31f0a2705b3604600607030e5404a1c78350)) (d 162 (s 7 12 21 (KB _hM 19 0xc0000000000e60710700c00c60030a0100007)) (s 6 11 17 _hO))))) (d 163 (d 162 (s 6 9 14 _hP) (d 164 (d 162 (s 7 11 15 0x14510190110022165a0220c6050210012684d47a03) (s 6 9 16 _hQ)) (s 7 9 6 0x2328a6aa752293))) (s 6 10 16 0xa51051255c4c480114c1410801050043c5450890)))) (s 5 10 15 (KB _hL 70 0xa0f0302cd5604ec9dfcd)))))) (s 7 9 5 0x10542a15a0c9)) (d 124 (d 164 (s 5 10 16 _hR) (d 66 (s 5 11 17 0x40650650d0fd5f0e6c144204209ac099294004208196212) (d 121 (s 6 10 16 0x41d8060ce3e091c14d0180c841310140502414e3) (d 6 K3 P5)))) (d 164 (s 5 10 16 0x8184320d1f27c3346d02484c3200210b5014b0c3) (d 66 (s 5 11 17 0x40650650d0f91f0e6c144204209ac09929400420b500b30) (d 161 (s 5 11 16 0x80c9084018008487c8f873636c09929000420b500b30) (d 177 (d 67 (d 178 (s 6 11 18 0x8188280c80c81a021384cd020964049148004109820100a50) (d 121 (s 6 9 17 _hS) (d 6 K3 (d 175 Lx M5)))) (d 121 (d 178 (d 190 (d 176 (s 5 9 18 _hT) (d 183 (d 186 (s 7 10 17 _hU) (d 184 (d 185 (d 189 (s 7 11 20 _hV) (s 6 9 17 (KB _hS 46 0xc0fcbc171f323617d19954265))) (s 6 9 17 (KB _hS 46 0x13d6c171f323617d19954265))) (s 7 10 15 0x20021a012260333d07815042088d80a0528102))) (s 5 11 15 0x7118698318c67d0e035804218200ca40282867993))) (s 6 10 17 _hW)) (s 6 9 17 _hS)) (d 6 K3 (d 175 Lx M5)))) (s 6 9 13 _hX)))))))) (s 7 10 7 0x2073711b40986204a0)) (d 165 (s 8 9 2 0x30b1f) (d 160 (d 172 (d 168 (d 124 (s 5 10 15 _hJ) (s 5 10 14 _hL)) (d 67 (d 190 (d 163 (s 7 11 14 0x307905609029a3b0540306e0148610220087390) (d 69 (d 162 (s 6 10 17 0x31560204225bb12d8780a068010a216029184113dd0) (d 162 (s 6 11 18 0x302b0218220d9f893804c198018a18b00a2304108033180b90) (s 6 11 17 _hY))) (d 163 (d 162 N9 (d 162 (s 7 12 21 (KB _hM 192 0x1001)) (s 7 12 18 0xa0f201603502101080085200302547502202101b1b802a87090710))) (d 162 (s 7 11 15 0x183c80a036082004310268ec1480c9510b00a4c390) (d 162 (s 7 12 21 (KB _hM 19 0x2002000000c0000000000e60710700c00c60030a0100007)) (s 6 11 17 (KB _hO 143 0x801))))))) (s 7 9 6 0x2308b6aa752293)) (d 124 (s 5 10 16 (KB _hJ 80 0xc0a85310dc101ec4dc8d)) (s 5 10 15 (KB _hL 70 0xa0f0302cd5604ec9dfcd))))) (s 7 9 5 0x10542a15a0c9)) (d 66 (s 7 11 16 0x205015c21834a70148208211b00a0188130623100b90) (d 67 (s 6 12 18 0x80550428343f0d360410010408208d60264528004104010c401550) (d 69 (d 162 (s 6 11 17 (KB _hY 29 0x800001)) (d 162 (d 161 (s 7 13 16 0x181401520620030004090a6c1b60132148000810400831002a90) (d 121 (d 190 (d 178 (d 183 (d 176 (s 5 9 18 _hT) (d 184 (d 189 (d 186 (s 7 10 17 _hU) (d 185 (s 7 11 20 _hV) (s 6 10 18 0x4010882b845992841f8180d843088b40782e1552e3502))) (s 6 10 16 0x43888610e64c18180c8413901609c53004113dd0)) (s 6 10 18 0xe1e01423845992841f8180d843088940501e0b8558102))) (s 6 11 15 0x71181848308318cfa32804218200ca40282867993)) (s 6 10 18 0x80d08a11474792841f8180d843088940501e0b8554b90)) (s 6 10 17 (KB _hW 150 0x407))) (d 6 K3 (d 124 (d 164 (s 5 10 15 (MH zI 110 0xc03304c3 16 0x7)) P5) (d 164 (s 5 9 17 0x10611a0d3ec24e0ce370280b0ca081a410084e3) (d 177 (d 175 Lx M5) (s 6 9 13 _hX))))))) (s 6 11 17 _hY))) (s 7 12 18 0x10280530418365340220110220209040250518010110008c401390)))))))))) (d 188 (d 173 (d 163 (s 7 11 12 0x40ac0e23091402c6d8230160a239c6303) (d 166 (d 124 (d 165 (d 160 (d 168 (s 6 10 13 0x300a0684a8f9f14e0b60187c1a09204a0) (d 69 (d 171 (d 121 (d 66 P6 (s 6 10 16 0x415016a3824705340600608836010461d014052c)) (d 6 K3 (s 6 11 18 0x200c84147c088e093804c198018460881a0304013820041043))) (s 5 10 16 0xc162410d9fe7c5380986600c462e02898210b592)) (d 67 (s 5 9 17 0x1215447fbe33814050502411360901810847903) (d 121 (s 6 10 19 0x80c1c48c7f824ca00c0502c090c40504105816084117183) (d 6 K3 (s 5 10 19 0x1872221f7091c0cc42805028089010841305002708020903)))))) (d 164 (d 168 (s 6 12 15 0x3003c13c05032a339f05320b1801878062082801c11e0) (d 171 (d 121 (d 66 P6 (s 6 12 18 (KB _hc 97 0x115255b4f2a7068540c039828a03a1))) (d 6 K3 (s 6 10 15 0x201a004348f8247053851068118326c80209c3))) (s 5 10 16 _hR))) (d 66 (s 7 11 14 _hZ) (d 121 (s 6 10 16 0x219c260ce64c18180c8413101405883004113dd0) (d 6 K3 (s 6 11 18 AWq)))))) (d 165 (s 8 9 2 0x30b1f) (d 66 (d 160 (d 170 (s 6 10 13 0x302e0200aa39f14f858110243786a161f) (d 168 (s 6 10 12 AVL) (d 67 (d 69 (d 190 (d 162 (d 163 (d 95 (s 7 12 17 AVM) (s 6 11 19 0xc54c024410a80cdc40209661d0120640042842a09082135009d0)) (s 6 10 15 0x315601c3200896ec4b61501654858244113dd0)) (d 162 (d 121 (s 6 10 19 0x10520381b084169930e06004190020448105014078675390) (d 6 K3 LI)) (d 163 (s 7 11 14 0x8348160240082c4e8048060dc06204204c7b90) (s 7 12 13 0x206701601080081355101795085806503090710)))) (s 7 9 6 0x2308b6aa752293)) (s 5 9 16 AV6)) (s 6 10 13 (O5 AVL 10 0 0xfa1807a060ac4e1f))))) (s 6 10 14 0x21a01710e3ece0521042119068184130e1f)) (d 121 (d 160 (d 170 (s 6 12 17 0x30d08390204062c43280320410c40140618118204104f04c183) (d 168 (s 6 10 12 AVL) (s 6 12 18 (KB _hc 97 0x115255b4f2a7068540c039828a03a1)))) (s 6 10 16 0x219c1610e64c18180c8413101405883004113dd0)) (d 6 K3 (d 160 (d 168 (d 69 (d 162 M8 (d 162 LI M9)) (d 67 (s 5 9 16 AV6) (s 6 12 21 AXp))) (d 67 (d 69 (d 162 M8 (d 162 LI M9)) (s 5 9 16 AV6)) (d 69 (d 162 M8 (d 162 LI M9)) (s 6 12 21 (KB AXp 176 0xd))))) (d 164 (s 6 10 15 0x2016004348f82470538510682083a5c8020843) (s 6 11 18 AWq)))))))) (d 170 (s 6 9 8 0x813a9669b449049e50) (d 160 (d 168 (s 7 11 12 0x20700700206aae82d80307c0c83047390) (d 177 (s 7 12 13 0x60210340250620734f500c13c0560050c08e390) (d 121 (d 163 (d 95 (d 162 (s 7 12 17 AVM) (d 162 (s 7 12 18 0x206883180181140c0f60160230181460680460408108018e70c603) (s 7 12 17 (MH AVM 144 0x585583042940883 32 0x2000001)))) (d 67 (d 190 (d 162 (d 172 N9 (s 7 12 15 0x60f10180330408008150320140134730220211d41b390)) (d 162 (d 164 (d 169 (s 5 11 22 0x1801802450002010523ee730102e20420483302604320629090420b580ab0) MM) (s 5 9 14 AbW)) (d 172 (s 7 12 19 _hN) (d 164 (s 6 11 17 0x31180660c40040082a0c80a0137612cc110213a82c279d0) (s 6 11 17 0x21180640c40040082a0c80a0127612c8110213a82c279d0))))) (d 169 (s 6 10 13 0x29443d5c4721b30502408424914040490) (d 162 (s 6 9 14 _hP) (d 164 (d 162 MM (s 6 9 16 _hQ)) (s 7 9 6 0x2328a6aa752293))))) (d 190 (s 5 9 17 0x1158041986834d972042b43c110c40274650310) (s 5 9 16 0x4a9004c4341170b91b43100b021161010230)))) (s 6 11 18 0x1411031022008060221257c97201203c2821407202e050db90)) (d 6 K3 (d 187 (s 6 9 13 0x113404a605304da188093442010443) (d 163 (d 162 (s 6 11 19 0x4308338020440082c2225700900b9b708c05a009371020041343) (d 162 (d 164 (d 169 (s 5 9 24 0x4010204c0201953f424e0ba048183209042812c114453c410084c3) MM) (s 5 9 14 AbW)) (s 5 9 20 0xc11008b1f616705d0240c6e04c160a818450a43018523))) (d 162 (s 6 11 18 0x8330040440032a8245c80587b0508b0184011399040081083) (d 162 (d 164 (s 6 10 18 0x60101100802958247051405952160460893a2080209c3) (s 6 10 13 0x1c260040104a327c51205d51160625210)) (s 6 10 19 0x87c088029582cb90165485809016054060890a218060a43))))))))) (d 164 (d 121 (d 168 (d 66 (d 165 (s 7 12 13 0x8013020805833c309f180187a0b18339238c183) (d 165 (s 8 9 2 0x30b1f) (s 7 11 14 Adl))) (s 6 10 19 0x103c048080943899308060321847c090140604b0e12e32c3)) (s 6 10 18 0x40f012020250e264c20182847c090140604b0e12e32c3)) (d 6 K3 (s 6 10 15 0x20210d236091c14e1441a0460c92a2080209c3))) (d 66 (d 165 (s 7 11 14 _hZ) (d 165 (s 8 9 2 0x30b1f) (s 7 11 14 Adl))) (d 121 (s 6 10 16 0x219c260ce64c18180c8413101405883004113dd0) (d 6 K3 (s 6 11 18 (MH AWq 151 0x5 33 0x881f))))))))) (s 8 9 2 0x201a6))) (s 7 10 7 0x2057791b424812009f)) (s 7 11 8 0x4293798db0930260047110)))) ⟨⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR1 r5⟩⟩,⟨OR1 r6,⟨OR1 r7,OR1 r7⟩⟩⟩⟩,⟨⟨⟨OR1 r8,⟨OR1 r8,OR1 r9⟩⟩,⟨OR1 NG,⟨OR1 NZ,OR1 OZ⟩⟩⟩,⟨⟨OR1 Pc,⟨OR1 OP,OR1 LQ⟩⟩,⟨OR1 LQ,⟨OR1 Oc,OR1 Oc⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Ot,⟨OR1 PM,OR1 Oo⟩⟩,⟨OR1 Pr,⟨OR1 Qo,OR1 My⟩⟩⟩,⟨⟨OR1 My,⟨OR1 NA,OR1 Vo⟩⟩,⟨OR1 VH,⟨OR1 Sl,OR1 PZ⟩⟩⟩⟩,⟨⟨⟨OR1 PZ,⟨OR1 Oe,OR1 Oe⟩⟩,⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩⟩,⟨⟨OR1 TM,⟨OR1 St,OR1 St⟩⟩,⟨OR1 Sx,⟨OR1 Sx,OR1 Vh⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Vh,⟨OR1 Ux,OR1 Ux⟩⟩,⟨OR1 r57,⟨OR1 ZF,OR1 Wi⟩⟩⟩,⟨⟨OR1 Wi,⟨OR1 r61,OR1 lS⟩⟩,⟨OR1 r64,⟨OR1 r66,OR1 yU⟩⟩⟩⟩,⟨⟨⟨OR1 iW,⟨OR1 kQ,OR1 lG⟩⟩,⟨OR1 r77,⟨OR1 r79,OR1 zO⟩⟩⟩,⟨⟨OR1 r83,⟨OR1 r98,OR1 r99⟩⟩,⟨OR1 no,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR1 Aqj,⟨OR1 Aqj,OR1 BC6⟩⟩⟩⟩,⟨⟨⟨OR1 BC6,⟨OR1 Bu5,OR1 C6k⟩⟩,⟨OR1 C6k,⟨OR0,OR1 cpL⟩⟩⟩,⟨⟨OR1 BXF,⟨OR1 Ajo,OR1 sc⟩⟩,⟨OR1 BXE,⟨OR1 BXE,OR1 AIn⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 AIn,⟨(by unfold K4 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K4 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
