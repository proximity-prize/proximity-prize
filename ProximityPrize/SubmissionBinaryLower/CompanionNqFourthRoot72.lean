import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionNqFourthRoot72
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGAD3,jGbO,jGAD4,jGAD5,jGAD6,jGO0,jGAD7,jGO1,jGAEA,jGJH,jGBG,jGAEB,jGbR,jGAEC,jGAED,jGAEE,jGAEF,jGAEG,jGAEH,jGAEJ,jGF6,jGO2,jGAEK,jGJG,jGbQ,jGJI,jGD9,jGO3,jGAEL,jGAEM,jGAEN,jGO4,jGAEO,jGF5,jGAEP,jGAEQ,jGAER,jGO5,jGAES,jGAET,jGAEU,jGbS,jGbT,jGJJ,jGbU,jGAEV,jGAEW,jGAEX,jGAEY,jGbN,jGAD8,jGbV,jGAD9,jGAEZ,jGAEa,jGAEb,jGAEc,jGAEd,jGAEe,jGAEf,jGAEg,jGAEI,jGbW,jGAEh,jGAEi,jGO6,jGAEj,jGAEk].getD i jGAD3) (fun i=>[(wUJ),((fun t=>jD (t%268435456) (t >>> 28))),(wMc),(wGp),(wZE),(wHz),(wQP),(wJ8),(wGZ),(wJB),(wNS),(wC0),(wNq),(wWT),(wN9),(wIU),(wGB),(wKC),(wJn),(wbg),(wGY),(wCu),(wSt),(wCG),(wLa),(wAk),(wHu),(wHt),(wEF),(wSw),(wMN),(wJ6),(wJE),(wAT),(wTJ),(wLk),(wAW),(wKn),(wUC),(wU),(wbw),(waB),(wbM),(wB8),(wJq),(wMZ),(wLV),(wLS),(wOg),(wUX),(wBf),(wN5),(wLU),(wEp),(wBg),(wM1),(wbO),(wDH),(wK1),(wAl),(wTe),(wNw),(wP6),(waL),(wJt),(wWB),(wGO),(wMU),(wVD),(wGU),(wUT),(wXE),(wVC),(wIh),(wJC),(wU8),(wJa),(wBC)].getD i (wUJ)) (wUJ) 6 7 7
set_option maxHeartbeats 140000000 in
private theorem uDwf {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE Pay rem67 exc:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:bZAT o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (h9:0<= y)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:bZBk a o i y)
 (a1:0<= zd)
 (q:0<= -d+P)
 (x:0<= d+P)
 (b0:bZAa i R g P a o m y)
 (r:0<= k+3*i+T)
 (d3:bZBl R e π₀)
 (b8:bZAh T π₀)
 (a8:bZN a i m π₀ e)
 (c1:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:bZAF g a d i e m g₁)
 (s8:bZBc T m)
 (R4:bZA0 d g₁ P)
 (T6:0<= -k-d-R-T-P\/0<= -2+k+d+R+T+P)
 (ubc:bZC a e i m k z)
 (u76:bZEy a z)
 (ubT:0<= 1-i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (uch:bZDB R T)
 (udT:bZK3 R T rem67)
 (pluseq67b18:0<= 0-(P+d)\/0<= (P+d)-(2))
 (pluslocal67:bZg e i a m y o d)
 (uds:bZEu k)
 (pluspolar62:bZM o g m i a R)
 (plusrcap:0<= Pay-R+T+rem67)
 (plusrhi:0<= 4-rem67)
 (plusrlo:0<= rem67)
 (plusrr8:0<= Pay-(8)\/0<= (4)-R+T):
 0<=4*k-5*s+4*a+6*d-4*z+18*i+7*b+6*P+1*R+8*H+3*T+1*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebi k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE Pay rem67 exc)
   jFC5
  (jP 28 (jP 31 (bKA 0x1e506cda7585530cc6037db4b69b92f001bc11c7cb63a9dc631dbd563e28626037c340de9608090a4096cc33189e14f89160ab9cff8dcc49413c03100846328aa1a05f089a49229047b31d0e558a05bae72c9e5cdea9119d3e4b140a13d10744e5d037c0300e443503c6a31ac2d148944339b366562b4ca5803b6063932be382e0be409af37c9314ce8716d65e39483e7287649819e1b84e48404053db2328ca3ce3e361a3a9d18714a4c23e407663891b019e1b03e190ad698e9e4781e029e418d14e54e65fbf17f8385be7538e0da6df3dc23c660f827cc8033c4105c504040a75b865e39795869d4e507630bd01d17292b033c0280e4c3503c504040a75b265e39795869d4e507630bc41d492b033c2c01c2a11540d048140239) (jP 41 (jP 29 (bKA 0xd9b50653ac10c0041d3fb150b3b0b0310c8302f9b6b2acf012e8864d0bd09f6fc80dc693a9cfac1b807e91709c8700af00c23940e80f133980a741e5aa4472633d19f94045c774ea74fa983dc05731863941aec0af0f84778692ebcad6150999301be988e2a615029fa45c5ea74ffd09e394098047aa09f8e60878c6a840578842b998c07f84806f1f96c21ce9ff03c7e03008f40f8f826a8a0578642794ca031cc1c289650a3115f4a635ce9f785c8a013d7c398287406f86c1b9a7279012e213196799483132e9851648673ead6763e4027afc341a103263033c3e11ccb38a94280968007af54881d807d0a74cdfa98ccec7600fc99121d81bc0310a4c3d03e8325558c2f0525d795a0c4d30444440d30ce2881a9d4fa611402005410260b1d42e0fc525d2c954a22b) (jP 37 (bKA 0xd9b5064f2b445538f30626d1030245138a206a753e9845008078898c8130522a1707f38f246201cec2451167510d4ea74c8a040f44d9098b1815e01807201981f9e033cf7220a2b3f46e334ea71f2fa323d44a9bc1f83d181381be01c47261e01e693ad69c7155e7e025d45ccbe857a84fedfe9be33e7539fd782fc03f322b84f973a015e1d8ef9e029e32792164c985fa6e309d4e7d609c057261398cd815e188de2010b405468930b8600c757e821142536108ce659c34303025c8de500826027b880fd6c48ec739254921981be1780f42b2a30b99c04ba15629f2248188b45fd378b33a9fe470b805f4fa8e057868278a842d0150a2cc2e18031d5fa0985094d84233954a223) (bKA 0x25446cda8326780a7c4faf25695b02c9f82a5b9d7fe4655d274bc9d1827380cf0d4efe7c04b813f3b9761f876df805cbfade75f971cb9a9f584f27c0cf0d4df32ad562d9b509ccaa54a952a54a98c74205e1182629a5e1f8480d810757f308c030cd330932179cead91215266c053c13eac98c759f2fd370c757c05218319e3be829cc019e199becc6029c82f2773300aef1f96c063abe6106060314f0e4e8cc6624019e1c9af59866a406c041500b02fc4dc164ea7fc06a1300c7706014e18643233e029449c80a7d15b2c23402be89999f51675ba9990f65021d1633a033c3531d2b594387a903789763e1fc088773abf3c0b8103031db0ae19c3321797e363029c85ea602bcdfc38eceb7b8c8181c1ae999992019e1780f5998c053a111c057477f2d8479d4ef0d0498180d264f651ccc50033c360dcc2d0151a24c2e18031d5fa02020005a6c2119eb54a952a544ea652a91361814e444405769be112d9d5e78f8260301c293251299200cf0ccb7361814e444405769be9b1f1d4e7844260301c293251299200cf0ccb72068a40300bb1b1223140340cf1453abf6090042d886190b8af7959cdc04bc2e8119818481596fe9bc749d4e7e9c1fe61792384f037c3529cd28d44d064f2b4e6c3029c427a4c26027a6df0716c2e75bc6030bc0d4e53299100cf0d49f39b809786b04f0a2a4a302bedfd378ef3a9cfd3817cf24748e13c0df0e097148a6a029e408179b1776c5457bbe7c299d8ea011d78b6578767006786c47aaacc3d4854e02e8813217e26e09a753e7c5845d29c3062ea1690ef05285463651c98404041387c5a013aff112a64b750907f40944fa51))) (bKA 0x366ccac4e81807847807a82021929869835827f84400df046273fed86985191d873804f844643f49c4e116016a4809ee94bc21829f8e7f0c8045e0be4e7fdb0d1f5c6032e297c0c7864644449de2ad2683406ffd2e0f346f6df4c33a9cde903d64184c8c196f845d780af0e11f691a06810f70830591745be986753fa903701a05dcabc22eabc0af0d91754f2f0f014ebe5fe2a379017f7fe57c6f9d4eef3c01fd38ff3ee27cafb2015e1e92e2c2580b52a0afac40941530df86a0539d4fac9163d004f0b281dc350d96a1e21ec1753306cb61b014ee16fc2090ba6952493bf2e0c38759cff73994ed24027a7c45cb8067882838c063e2fc0467dfe113b89ce7fcc2c9dc49646139c06785a7f98581a902f971cf09e1fc301b81d3a7fc29c59278270cc85c5feb180a717ed600f9e9efec371d3a7ea70179e1e4ec0338051149868078c983014f07ab361c08b250feb7109d6f780cfc273006785c7baf5721b))) (jP 29 (bKA 0x3e8141b369ccac5958580a781b219d562f8505f91c8538b29d3e33017c8e244ce240ee6006787ab39b6c59d80a73cc47a2ba4392fc2f8605f93053881d3e8f76127013e3e040ee4f2067880b38b3b014fc2be59c13a7744f38504dfaa706a74fc9d85804f4f2ee78067874538b3b012e2a2b02467a02a2532bf220a71a73afec0bf8be8c000ee06f8703b966cd8096200b88c107700f81525357e88539a73af8bc03e5f0c980077037808214a08807895b2d9b50653ac3c11322033eb803f5b41615a26451f35c3e8ea7526441236e041448e15f0ac2c80df10857461a3531828f8b290201220fd063f0b2607dcea7e9868c8e203fe065c0c8059c38d91115f36bcacd53497670d3d014e96e946945ad1890c29648cefac33b1f40d7611b98b29606787053bcacd5348c025c50395b4e81dbcc1a76382a023b524c06784eab996832adc00fe025b288bc3e27807f92f797f4946f2d4ea64f7008cfd3f384f500ce01c652a2181ecd79588ce3012e90ba825c167c104a247da3f225c1f7100cea7262a3007e5812f24bc4a059cba033c4b53c5285169b81604b9accc3b0649927cc32c82f77c9314cec75601f9309d090ec0df0f54728b66d42732b14b02ab86ba9c825f9ccb019625832fc1b80bf879014f0323a7f4ec6b80879fb072f09de1e43c951253fc2c0d4017d078b0df0fe100dc049cff9e68d298e7081bf50bcbfc05b0e47e4300ba1c42a46d3f706e099cff010c4d8749dc06700e22920e40f508b5594910757e2589e6e6019f06d373699e029d17d8d717c228934feb70c9d7f8600fd32799ca20678627f8c5a2ca8565466c053a54e29502ea8d1265f940dc593a9cfa6015d794e51d015e1a9bfcf80a7425dcf8bd176fcff28378ca753a75c033cf28ef815e18a5ecd64d02cb14a251) (jP 31 (bKA 0x3ca0d9b4e9839b14b0406586025c00ce90288d93f46e22ce7f17c3e951f026c9c0df00e23910dc0f55089a491e914823518d6168a44a219cc9b36b132b60a41d6eb842a19995a9600eb85ba15a8502814e595cbd93cb9bc96293a9c98584f1c114e92c0cf0c0b7540d04815b3608e1040a68a36c806ca449fb4ecfa0236a54033804014805807814023b) (jP 41 (jP 32 (bKA 0x449529b366541801f80a793f7154aa403fa7e115b9d7f89a9f2797a740277019c0308a503b03ccac983014f079432843042f9f27e58373afc9b7697d209cc019e191beb5589f5b36a13991c9738e2780aef9d8ef9c65981e73006780511c70500792210c6011fced78fcb006782ec3f3e025e1bf32c1330631d7fc931bc413aff83f886c09e06f860bfba681c5c5c04ba1bf28c484f0828dc7fcc86f104ebff54293a409e06f86abbba562d9b509cc9e09c067a7807e9693d8f84f23675fc8881fc3f2762544d84f22606f80709c887a07b95a7a029d35db8625391a96cc8ef861c33b1f40e77130c594d033c3431de56262025fd9c4c4c8bdbbbf13f1a3abdf50846c672da1d578480df0d0a734a35134195619b014e92827a5da36fc910dc7d3a9cf9461a928e68504e500cf0d0df66bcac663014f74a04d4d6d8afe2411b1d5ec727d035529538959a0682637019e1dade2942a04a235) (bKA 0x28366d399568981dab104b11ea3c6f80b0b608ce7fe322880a84f0a61b21537ef254aa952a54a952a18651142583c2c046753ec04408000005132228d850dbab4663014e846b92380aef1f868760473a9de04712303018a3e9ec91ccc50033c3e5bf0c50e12c1e160233a9f60221000211146c226bd2aa112101019f2015e4fc2474757985b0870898704848c80df0b9a727019e8c05746cfa36359d4e3c231244284d3d08c2324c0df00c13910e00f3e9380cf4602ba367d1b1acea71e6488451a269e8461192606f80609c887007b954b5a54aa952a54a89d4ce4c180a7895e5540b8557c87d9f8226e75bb388f7573911273006786ccfa44611806a20925702009f8241373abf7021406438120c824e14643365c6c3029c893928958f6fa6c667539e111480c0655ac944a648033c3563cfa71529e7e025c9437062003f806811b49fe8df1189d7fe03fe1fd080013e06f80921c9882078f1f1f012e4a1383027c0083408da4ff46f88c4ebf0fc03f1fc38880013e06f80921ca08c07895b235)) (jP 27 jGAEW (jP 27 jGAEX (jP 25 (wMN 0x19306029e0f566c392270fe586e213adef019c84e600cf) (jP 39 jGAEY (jP 44 (bKA 0x102142853151016d301fcbf364675b22c026583825a981bc0284a3c2d03c6860605380fd12a403f50f958d821d3e44827098f643320033c0280e503a03ea54a952a54a90dc12a52b4994c26029c001fce24794fca01171649cfe37d3809ec8784fb1818e40033c3d8fde1c8e07024fa1a8bfa6f1d273fc952082cc70070d44809e06f862279d66416018f072ba93905737aa471cfe8e171409c8ae98033c2b3de44854c48100a7838934ea4e415cdea91c74fc2e34a7515d3006785f1bbc9829081264d49f8d92ceb621693b1801305a4c0de01845221701f2204039f29004ecd95f29299d3d1395126d5a6b700de01885241981f5ceefe2e43205c2f098981db320b00c78395d49c877aa471cfe8e171409b5c4574c019e159ee959864c180a7c017dabf2fc1d2dc433abdd8a44e1f3c498209ce019e1a45eb42c0b029cd007eed27d7cdf050d30ece9f265783e4b84f17d764d019e1d04ea8d9360d80a7b12144c5335eca22df83e4b0e75bc6602397e0f026c9265173619202bc4475d1923046029db24d5268bd98231f8434bee753891b0c047de07c208cd159cb634e02bc4589de4c80a220201cfc5296362bd2914ce9f41b0715094b26ab806f85d0fd73aff9790c8170bbf4800053832a403fcde216889d6e922e02248033c2783de42850950a4a90a406fce5b89e1ddea7cee1259d7e5298554f08d83b47560df2d1dbc05788103c651846033c253467186298fc94e1f73a9db270403fb00f737780814059e9be05788503aa7cab9570ae03ffda45b91e32afe1bfca679d4fd0964c88dd7db0a366c1cb6036fa74e05788cffbd47cbe1f014fa19b809e4f6ff7ff141df82f9d6fb72b5578d9cc27e74033c3b47e2601241014f8bc04fcf3f978d9d0fb476506ca13380cf0a9f798c063a25f808cfbfc63b9d0f804f871a270e802728819e16bdee031ca1896526e023f7250683a1c73369512e1bb76444944a019e01c07221e01f0a14298f1b32b30b3014f7e3036b814fff1ee9b3f37e13ae753ff91b3938907ff380170b805c1cdf80cf12de75490a4095125360d873e13067c07a18b3aff213ab80c02d04980bc2c61491aaa1f3bf795e1780a74b676bba42e50737f83a4d3e753b6483807ecf83c5f71d8bbe52d66f815e233ae40a0114c0ad2b14a70cf0e0229d7fc10992b70211887321739e34303029cc6f6601fedfc50ecebff97c58d83c993019e16b8e55) (bKA 0x4c850a13c5e2a912254a8182a54a952a54a90d56aa612709c075101126435d1bf89bc17273fe4a52b0209f80e0d004f0a321b32f84c06a42f8bf87f0207706e73ffc5bc119df0d09813863217cde2006410702284f00134e87e2ca010384001276134cf0182be606040a01001be2008e411f4a1e8ed12a9cfe2dec9912006439200400054d080af0fa5f82be596180df00239fb3f46e21cec7c0641e8087c8683f03a49e802bc0388e483b03dc8e07014f5009f706900662ae5fd378473a7d6e27abf5f2389013cd4d602bc3e95c72e1c06f9008e7f67f46f10f3b1f80ec9dd0fc86c1fc0ec0027d002bc040ce484003e54a109010053b0c2c004f7a67a8a1074ff208d1d208312c6ec0af0ca1f109010053b0c0047a67a67a8a1074ff208c1d208312c6ec0af0ca1f3260c07fe43a5097e9b8ca74f918c282767d3f140027a8c0af0ca2f72381c053f802f9cddc8c5fc305bcebf594d3e2f08713018279f00cf0e24f7eacac2c053d0afd376e6beefc149a70ee75bc79754f860ee6806786863bc814941405ba8047262f040be6414c669d3f8b8a461008ca01d81be1a18e2244408810f5b41615a26451f35c3e8ea7528d82baee041448e5585901be1e48f1923046029f18a3e02f881223f463f2c987dcea7a688c32b7107fcb2059ce3019e210ae33))))))))))
  (_zz8 (_zz6 L V F c2 j b2) (_zz6 d9 a0 h3 e2 a9 h) (_zz6 p e7 h9 I a5 A) (_zz7 a1 q x b0 r d3 b8) (_zz6 a8 c1 c c0 D s8) (_zz6 R4 T6 ubc u76 ubT ucX) (_zz6 ubg ubZ uch udT pluseq67b18 pluslocal67) (_zz7 uds pluspolar62 plusrcap plusrhi plusrlo plusrr8 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBq (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1→i=0->H=0->0<a->1<=exc)
 (Pay:ℤ) (even4:(R-T)%4=0) (rootLoc:R-T-(R-T)%8<=Pay)
 (common67:bZOs d g g₁ P)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1)
 (pole66:e=1→i=0→a=1->h=0→m<=1):
 0<=4*k-5*s+4*a+6*d-4*(a%2)+18*i+7*b+6*P+1*R+8*H+3*T+1*Pay:=by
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
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine uDwf (Pay:=Pay) (rem67:=((R-T)%8)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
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
 .clear * - r15 r18;omega
 .clear * - r13;omega
 .clear * - r13;omega
 .clear * - r28;omega
 .clear * - r6 r7;omega
 .clear * - r17;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r46 r7 r8;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r25;omega
 .clear * - r18 r19 r41 r8;omega
 .clear * - r18 r19 r42;omega
 .clear * - ;omega
 .clear * - r45;omega
 .clear * - na r32 r45;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - r29 r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - common67;omega
 .clear * - even4 rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 .clear * - even4 rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 .clear * - r45;omega
 .clear * - strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
 .clear * - r32;omega
 .clear * - r20 r8;omega
 .clear * - rootLoc;omega
 .clear * - rootLoc even4 na;omega
 .clear * - rootLoc;omega
 .clear * - rootLoc even4 na;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNqFourthRoot72
section ProofsCompanionNrRoot70
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun _=>jGAEl) (fun i=>[(wBD),(wLi),(wBf),(wGB),(wZK),(wLZ),(wCH),(wAC),(wAl),(wST),(wAc),(wAQ),(wAd),(wCV),(wB9),(wAU),(wEZ),(wCO),(wAs),(wIg),((fun t=>jD (t%268435456) (t >>> 28))),(wDU),(wE7),(wE4),(wDT),(wHJ)].getD i (wBD)) (wBD) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDu1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZH0 a i m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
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
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubg:bZb e g₁ o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB)
   jFC6
  (bKB 0xd9b6a716ae0e157490787ccc060680c300270006805cd3c04733f5cd512037d86acf389af95bb70046064e70da6ace256684700470138e6359cd7dc08bc51e87837c1208e67fa0562f001c65acea4820241e06fc62cfc58113705923458144083a600144d304733ed482681eba901e06fc32c768d216d70e5808108ea28a0cce6fd638151e09e824bf18b776762e06800009c78b91809186739bf06c151d6f8601af0cadf3b0f2d000001709e83c9810139cdfa23c0d47c1be82aaf70ab9f8245e640201c12646171680009e026733fd46d42606fb0cdfcecc52897f2aa4c0100f99b2e03425408a3028c120e4040d4fa0fb405907383bdfce6fe2d66cb5d05040d8149206fc06a52545ea7d8d2634389be08b8f8787885d682887d0dd4c4b86bce678f8339857017c1f81f82481af1027f00b8a0f0530286e3b84b696392c3201914ed11e9ce67d412b4a24b605b85b829c0df8872fb15bdf610976398a676b898d19f190edce67ac0f73001ca27c13c1ae06f035e1fc7a5f2afb0060219c48d660b309b08d9062206c0b31dd0984a7c1d9739bfb7bd6606d412185d00df89d0f0e81c0c04042040202440044e33e480b9399f00457920809c11741ab3f0aba483c3e6603034063b00b808740004f399f6e0ab8e037d864fee1573d048243e6603044c93c24122081d03013ce6ff08d289c0df61b33b9503580ceee2d5ec1387e9e713789d0c0608fc241e3239d8a02819f8086f272be4eae7f5080ae06fc3e6fc57072d8041e1f3301812070d809c0c2363014f145395fae321649bec35673cb370183e1f98802004e0303c89088473e261395faf1e82e0224dfb0e15e552112c88c0287038b484e64001b858c2c36672bdccdc040339aac08e06fc3d5f1e578262f9940500e09391bc5601592c02904f8a14e57ebc8e00a6dfb0e55d8214276ba705bc0e4f388597e010361d9880200560202c490cc0506037712a9cafc18dd42f029ec3a479426691ca2423ca246450dc0dc36c17c879c4f8640130e0870196b3395f5acc22d1a0bf81bf037e269f9d5c20bc6c4cb41414044192d9974c0261bcb79cafc66d7d1c0ec0df8706fa8f8a1c3c7282108c44e5e030401439f39bfb3c93ec292f1f2079d42104c01e1270e0e1608020e0cf8aace57e1f24fb0c09f5309bab131101160c7a4980010b0300b9cdfcfc9fd8523f82d165d806058962280a28076478241b828e2c7395f7722845f14fd8682e7089694071388c064e10de137818e12010185003f805e757fbf88cf61c07e56082e78063e01e13c500782716e72bf59151bd8500e41)
  (_zz8 (_zz7 M U d0 a4 a0 j d1) (_zz7 N d4 a9 Q w e2 b9) (_zz7 b0 b1 b3 a1 n x rowX63) (_zz7 p L d6 a3 b8 c1 c) (_zz7 A c7 b7 b2 B J a8) (_zz7 c8 r c4 a2 C K c0) (_zz7 F e0 c9 e1 h5 g5 n4) (_zz7 j6 score61 score62 ubU ubW ubg bad62))
  (by decide +kernel)
private def bKC:=tree85 jP (fun _=>jGAEm) (fun i=>[(wBD),(wJ5),(wAc),(wN9),((fun t=>jD (t%268435456) (t >>> 28))),(wLZ),(wEZ),(wAs),(wBj),(wAx),(wC8),(wT),(wK),(wDz),(wCE),(wEV),(wV9),(wCH),(wDb),(wL2)].getD i (wBD)) (wBD) 6 1 5
set_option maxHeartbeats 14000000 in
private theorem uDu2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:0<= -g)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB)
   jFC7
  (bKC 0x32659a434a671c51c03609d948620d9e8637e1d5e807a08fa700d9492721aaca960c5834070f80e6ffb93c287c9f403ef819f1727c62e2e97003049944c40676b1a35d51808c08f0919c00ca297211b94585eee08c39bf26ded74eb806be067c5697957ae1d0bed8b60d0f49d0accb21901fee10c48b71391e2e19cef8da590b3025d2dc0cf8847f30e218e600c021b200882b046415905fc030240d309210806a19cefb1f9200880cd498067c487760c070ef9e4e260622520220448fe70705f022737d89f073b0b53f0a6063c398f876b44504444c4e87787673bd6604f0d4f03818f0a21cfa160087e4f8ce2381e4389ee2738b8fa0982fe2873a1fe0612f53dc34e063c3f3f3219dae4233643d0a458027dd0624f4938dcb5019c39673be766c4f4063a5f819f108fe61c631cc03010d1221106c132015b05fc060091398521100d4339df63f250440cd5300cf88efe710c73006010d900441582320ac82fe018120698490840350ce77d8fc4a090066a4c033e243bc8bdfe37f253805d43e34df522011030c24dedae28b0b38a7fc08812aa733e37cd4d47ea29f033e25b7dab8d2509691e296543e4c44ebd0f0d2820825a0c89d812817b810b0c6e733db39c1041421f02af308087c0cf8a4cf672d3182f2abcc100a35c378f321222c3d81305dce67a9cd401c04cf7a8905e033e21afc36200c06da0033a0634e1d4aa01542d1c001973b1556139c4a8b815408c54e67aa4e66580cb4c0e9bbc15780cf8b6af29a327cc63737084565e3709e1e42079320e8071a19061e80324843b00d2c3f1f00f0c3f5f399f93ba1a0f0f01bbe41e103c3c0cf80d224c0da4e64f318d9b08454b8d84f0e42072641a01c50c821d0155101d807847f1e3faf399f93b4283c380dde47860787033e030692e3193d1ae465004939ecc3c93900f811c3aa8d79ecc15a18fa980d3d811c399229a05c4905498e61b8f4499ccfbd8f46ca08e1ec914c0cf80f4a4b0e24e486c607181902d28280927cabc411f0043024068120113bf848083008e1788b99ccfd537aa2a7f033e1c23993e4233643d0a458027dd0624f4938dcb5019c39633b399f3b3627a031d2fc0cf8847e97c8180865123d982cc26c2360121c18881b02cc77426121f0765c76f4e67d7ded981b5574033e271be63e1870f14a484231139780c10050a7ce77ecf24f90a4bfec3ea025e41301e49ce39620218cf9ab399e1c0cf27033c0388e443627cd73c54784e103d7d1c1c49f04c4202be838183097ce778bc9014e6b033c381f60c20b6591301c09438600e04ce77e32143c06e0240fc1acb820da0018f80784f0c0ce73bfb9151b01f80a01cdcb22c0302c5b1140504bc801d9060c00a0b828e1c7399f7722a89f90d85d8308f22603812870c01c09863399f6c850f01b80903f1f041b40031f00f09e1819c3b9ccfd64546c07e0280723d)
  (_zz8 (_zz6 M U a4 a0 j N) (_zz7 d4 a9 Q w e2 b9 b0) (_zz6 b1 b3 a1 n x rowX63) (_zz7 p L d6 a3 b8 c1 c) (_zz6 b4 A c7 b7 b2 B) (_zz7 J a8 c8 r c4 a2 C) (_zz7 q K c0 F e0 c9 e1) (_zz7 n4 j6 score61 score62 ubU ubW bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDu3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P:ℤ}
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e1:0<= -1-d)
 (score61:bZt k l s a d o z i b P R v yy)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (eba k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P)
   jFC8
  (jP 38 (wAg 0x6b800022010767f26) (jP 38 (jP 19 (jD 1061779 0x3992d6fc20e9cd83008f88de0de18e08106100fe05e7bb8cc09f) (jP 19 (wU7 0x1e64393859e0201fc4711981660b30ab818800a053827cf779809f) (jP 28 (jP 40 (wSo 0xcd2bc83082187008b02c19300d044ecf823cd03813f) (jP 29 (jP 18 (wTF 0x76e7a7371707230b320201bb3b83b877b7037837881d8fe3e011dc1c0238fc1bc097) (jP 18 (wE1 0x7b80009f5f92) (wMV 0x666eb9d3362c1910a70221d83b0eed81b83700763f1e011d83008e3e06c097))) (wW9 0xf324cb8636019c4cecc808241c1c4cb065861db016609f103b1f002bb804f0ac09f))) (jP 40 (jD 1463445 0x1fcc8dc7e0b5b02a0e3a0da0683632c102c105ef10451c80adc09fc0c3b1e1376f4053813f) (wNU 0x2e63ac9c2598111d467b330182a271266099848ed8042c0ef141d8fe00be7008e18c09f))))) (wN 0x5111098c4e)))
  (_zz8 (_zz5 U d0 a4 a0 j) (_zz5 d4 a9 Q e2 b9) (_zz5 b1 a1 n rowX63 p) (_zz6 L d6 b8 c1 c A) (_zz5 c7 b7 b2 B J) (_zz5 c8 r c4 C q) (_zz5 K c0 F e1 score61) (_zz6 ubT ubU ubg ucI ubZ bad62))
  (by decide +kernel)
private def bKD:=tree85 jP (fun i=>[jGbX,jGbY,jGAEn,jGO7].getD i jGbX) (fun i=>[((fun t=>jD (t%268435456) (t >>> 28))),(wLb),(wAe),(wHW),(wDT),(wAr),(wLj),(wWU),(wUD),(wBe),(wCS),(wC2),(wAD),(wWA),(wLM),(wBU),(wJm),(wNz),(wHQ),(wIO),(wWC),(wIg),(wHN),(wAU),(wbV),(wDe),(wMT),(wC),(wCY),(wFT),(wC4),(wBY),(wA),(wAY),(wAR),(wB2),(wbU),(wOa)].getD i ((fun t=>jD (t%268435456) (t >>> 28)))) ((fun t=>jD (t%268435456) (t >>> 28))) 6 2 6
set_option maxHeartbeats 14000000 in
private theorem uDu4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:0<= -xr+yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:0<= d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZFI k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB)
   jFC9
  (jP 34 (bKD 0x23306192f58793a5c4e1179780c1a210900805702580807e22110d8fc50f0a1cffa7f0be8de063c471bb2ac4af70580ae021910e1069b3e289850e41900641225872c044fa7486ede23207ed4e6fe39da567227c90c065f031e2e0bd2025e49448c18c8102a0808258230206e64645d245ed459cdf179001fe818047104f031c48079483c0990a04280396187162c885b28ce6fb7c814603c0c7860275160c320beb0f93d2f15c3f09c1f02c1b21806016e04b80c02fadc7b00c31f85073fe97e13c3e937c0c789a1fad6e70551388b430e10502e805802e40500287dc0b20af128985c03617e70110cb99cdf7cf64c3c6821d362031e2c85d912025e49448c18c8102a0808258230206e64645d245ed459cdf179001fe811808e209e0638920f290cb09a11c0718073c0712c6184b485b28ce6fb6d3c05c1607818f00a14980f80ea217) (bKD 0x306193546160f5afb90840e3011508b111da772604448fc48c12315ec0ea0c0c60b182d56b26e4e36b1cce31d546cb01df0300ae258c0c719a5f2b6624d04504000e800058d70b6029ccf8a3ea8f031e1649f75b7db69b88684f8dce709c3b4380e04dcf665795d730cc36f160e679cb57033daf031c478fd8ad18f6706a362361c627e01a01a20210400412a60e41fc50cc44044351c0507319cdfa8ecd4f8d5ec063c518be8d1b366cd9b366c3d3c20c4b1bc0f13c0f01c1324c13094191b1dde16f971ce4f9dc4ee2df5d21ea3f818f11e1fb9b343343600d0734d0ec26131978187c260b4391ddcc30e51e72fc9c13c0dd713e9f018f0e9ff8306091011f8e08a0800920887a2c216ca7397f0160d89683d47818f0c98e2c91492c7b14663502c0b045e31006e7b04ee2a79c9f88260680a7093c7c997f020bdda791998189818096020b88985f620216e5ece4f9314e0741b8a73a86a3e063c3f77952cac34741454140804840445cdfbd0d32e6727e8558d35a02af54bc0c78785fa83470f030b030103100001709eddc103b9cbfe0ee640c6ca7f01939f0321521b0096f9807f971c783160c083200043ef0b70833ce4f9713e2dd4580f7d47c0c7876d7601ff871e0c583020c80001e27d62dc21cbffc4f1dd5067d4f818f0d99f8306091011f8e08a0800920887a2c216ca7393e58c2d89683d47818f0c98ec9c1b018ec5e190180c1e2173b0538b79c9fb0db84d8e267f0192fda61199818981808090808b8dbbb0b72be727e84b8b71a340a76a3e063c3a2feac047f1e0c583020c80002ef970ee1077395e783e3bb27d4f818f0d04e298898b042850474e7aa0c1595672bf04e2daa050a4f031e182df50d393360c5830202e90200fcc4dcaf9caf1e0445baa8d47c0c78668f1a44cf81985c1858582805d1011b8791895ca3ce57f00889baf4b48f818f0f15faa3404ba48a4801a0004d638ec8ec43b395f2de801fa015de063862a7d9b366cd9b3647b921502a11d128a5742444e57d39413c15f8061246858073a58f839b838b8381809d20200df18185bc07465ce4ff00f937b33f51f818f0f92e74b273707170703013a40401ba11b19050b780e8c99c9f201f26f667ea3f031e2021cde1001515c38e4fd2020afc174f9d2c9cdc1c5c1c0c04e901006e84242c7c4de03a326727e807c9bd99fa8fc0c7880873a58f839b838b8381809d20200de39385bc07465ce4fb00f937b33f51f818f0f92e34e4cd83160c080ba40803f313702272fef80f26eaa351f031e19a3ce964e6e0e2e0e060274808037421216320a16f293393e3a03e4deccfd47e063c4043f498dbc1cc5e0e170b82c164201019e0bd1c060af080c39caff137b13c3a4fc0c78847fad185ece0b316c203344c4b7097c42b083000c0d7c14f05bc40b39bc2ed7029065fe737e02ea2d0294f6f562c063c5917e0c18174d04504004d313e1c365339bfb18c8a9e063c263bdd34114100120002c4f671d81476737f6319153c0c78566f3b3bb04617b14a0cf00a00a0133098a35acfa006c82571432737f7984a11ba01a93878118cfa341ddcdc1c5c1c0ca0000dc4f9bf7e02e1bc106b9cbfe1de2c6c0cfd4fc0c78785fc944c105ca40404000cb819c0587b397fac3584f2293780b8ae39dc7e2f0d8000003709f5f0678b79cbf9d0ef0f0da6ff01793e33210f7c0273d16848644306009c882a0503ec10e28753da10c7165db39bfdb59031cd72c087818f1346eb5e134304300f30389d5e90ecb6737f6a04e70a0e0f031e1791f5169c2682282000e8001383a43b028ece579cb6a04f53c0c78040a4b86e0736bf0cc5c30e1c02c320000fe0fa60c15c20af395e3c9baa02f1a4f818f0ec7ea25f))
  (_zz8 (_zz7 M U d0 a4 a0 j N) (_zz7 d4 a9 Q w e2 b9 b0) (_zz7 b1 a1 n x rowX63 p L) (_zz7 d6 a3 b8 c b4 A c7) (_zz7 B J a8 c8 r c4 a2) (_zz7 C q K F e0 c9 e1) (_zz7 h5 g5 n4 j6 score61 score62 ubc) (_zz7 ubU ubW ucX ubg ubZ pluslocal67 bad62))
  (by decide +kernel)
private def bKE:=tree85 jP (fun i=>[jGAEo,jGAEp,jGbZ,jGAEq,jGba,jGAEr,jGbb,jGAEs,jGAEt,jGAEu].getD i jGAEo) (fun i=>[(wPK),(wHs),(wDr),(wLZ),(wHN),((fun t=>jD (t%268435456) (t >>> 28))),(wPi),(wAQ),(wFr),(wFc),(wLX),(wEv),(wWd),(wC),(wA),(wDq),(wA4),(wD3),(wB4),(wCA),(wDs),(wUb),(wAM),(wHh),(wJE),(wVm),(wKv),(wCH),(wDy),(wGL),(wFe),(wEs),(wCn),(wV),(wJm),(wB5),(wNz),(wAK)].getD i (wPK)) (wPK) 6 4 6
set_option maxHeartbeats 14000000 in
private theorem uDu5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:0<= yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (c9:0<= yy+v-g+zz+rB)
 (e1:0<= d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZFI k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB)
   jFDA
  (jP 26 (jP 52 (wPK 0x13a38c8061b018a4816a02e0e0f08220e02dc507397f59e487a) (wHs 0x62ab1a26002e323c023e0608b1400b0270239bf97937a)) (jP 26 (jP 52 (wDr 0x268202128045a4d105c46621717030202a0b18a0ce5fd8f267a) (wLZ 0x3e58717189e84231139780c10050e7ce77ecf24fa)) (jP 44 (bKE 0x1a360babad1d1a221391d065b430182a47679ccdde28397fc33300fcc023cc606b87cc766d3695b262a46fb88d30f10b6e7cb0094e4271a3080c208be603b043d4c90a34362f81e83d759c9f27ac709f6d19b96a4c80957035e302fc998aa57b82c057010c8870034d9f144c48720c80320912c3960227e3a4376f11903f6a72ff1ced2b3113c089f2430197c0d78c0b74656ed930c0379f5a9718e28680005d1fc5ee25c435ce471e9be58f8c02b9f035c3957ba3c2171b03842e440200bc5c662f053c02218f391fe0705bdacb3fd070a76c3f43eb29c930be7080103f43667c1d827f1681b69c8fac19867fe4d2580bf035e20a7c441201811124149c20c406062524e47c020b5e49802606bc304bdcd993264e4312820ce3134b1e78a59c8f900a861878b1127a0a51fc3870e1c38703b844c1308d5b16dd101ce5ff6a8981c82df00a148e0ac5ed9e6dd8441f0bc470a04e0383f29d473e2e538ff5b015817c38e1472c21c03be83f439d0c8ac4138bacb78e795b38fe5c080a8c3786e93e04c0d78607fd5aa1aa1c0063b8aca23072bee421416f8040a448342f2e023b4a6c9a122168306364001f9fb775ae71f812707621c93d6023cdc0d70f8afa3790e4fd6905be00409120b0bf03a1621c00937dc0476826d9342442d060c6d8a9b977076764e3f4124e61c93817e6e06b876674f409cc6614c62060183382e298c78f0164e4ffd60900e61af87c511c4cfa0f4beb808ed29b2684885a0c18d9010a7eddd6b9c7e7649cc3927ac0479b81ae1d95fb8482075b1b8920e77e98160b7c1b279ae3d473ff4c16f81e476c482db64c349e148460e5d038b41a2234502813e6cba1c72fb391e00451e7533ea940c606bc401f93b0505b6c99fa00fc06aa56d3a888613a2c127921400a00af695fd6507283235528cf5ad5b393fce38c7a1ed8304e804f28028381ae300dcfd007e03552b69d444309d16093c90a0050057b4afeb28394191aa9467ad6ad9c9fe71c63d0f6c18221809e500507035c611baffbbe56f5c57328be0a2fa0a2104400bf5517c883b120ec4753018fd270bbfe524f9c9f28bc5cdf6287dd45f9081780d780d324b8d22f1a51c0c018d056c902455283055583397672feb60eacaa0d81af0d04e49) (bKE 0xb9a256c6d31cade6e473b89c5e440202c5e270ba53c0872ffc35ea6172fa8c07e06bc3a979eb3cb20b6c78310d440807a810b8e784397e5c73eea005c0d7867273cb264e4108109cac26992c864a239f399e5236ee86b49f81581af0da3eccc5d61c9a1909c1878b090400009c064300bca86970ddc28e6fd2b828f8351b81af1062ebac39343213830f1612080001380c86017950d2e1bb851cdfa57051f027a37035e2145ed36137809e1a0e13892fa25f039897a11f9b06c06ce4fbc12fdbd572c2f3f07ce9cbfe5f87fc127810e12e247c0d701663981845e8ec94da63808fe8bc71e5d10208e9fa5e57ee53ca0ca7279f3bf1707eaf1c027b07e06b87eff2e8190a378b6358262b10e0380de4f1302c4bbc440a29c9f2b8cbde655a9004b81af1121e5284cc104116a28424a5b10226c2d9431e8cbbe727f60e1dce34295587a035e1fc1e61c047f45e38f23e98a0411d3f49ca7ace78327b9c9e7cefc5c353e380577e06b880ff7011ee8bc38b979189010474fd2729e99cf183dce4ff1dfac0d7c1780aefc0d7101eeda586d686c4cfbcb7203007e491207a207c8194050b805c023f93dd8207d51a884b01e47c399fbd3bde1e7010e71079781ae2d3bc5d0f5b57e4300b6fe012990c8377f01bbe01fc41110fc2c06a255740117204576e8a7310e67870ae0fc380825810e20170402f035c0818e587117b63dc03b8380f8f79778039bb937a150150163931f1dea3ea2e535e4c83114e5fc0fa0618e1de021cec1cfc0d7161ce8cad9a1d6d30d7772f0717071722020379e4e29e28194e4f9f1deac27d7a981f81af0ddbe2e865b4b0ecd0e8bc077d05193319423c80802fa13e2bb737781a98b9c9e3b307ac0812d2015d4e06b888d7de6b087c833642603e591d784faf0de942a3d5249f5d19f5267d526c3e1c5161c1bd1813272793eb00fc84813d10448727d7015f7b80d71b99e39))))
  (_zz8 (_zz7 M U d0 a4 a0 j d1) (_zz7 N d4 a9 Q w e2 b9) (_zz7 b0 b1 b3 a1 n x rowX63) (_zz8 p L d6 a3 b8 c b4 A) (_zz7 b7 b2 B J a8 c8 r) (_zz7 c4 a2 C q c0 F c9) (_zz7 e1 h5 g5 n4 j6 score61 score62) (_zz8 ubc ubU ubW ucX ubZ ucR pluslocal67 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDu6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:0<= d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZFI k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 obtain c4|c4:=c4
 .exact uDu4 M U d0 a4 a0 j N d4 a9 Q w e2 b9 b0 b1 a1 n x rowX63 p L d6 a3 b8 c b4 A c7 B J a8 c8 r c4 a2 C q K F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubU ubW ucX ubg ubZ pluslocal67 bad62
 .exact uDu5 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c b4 A b7 b2 B J a8 c8 r c4 a2 C q c0 F c9 e1 h5 g5 n4 j6 score61 score62 ubc ubU ubW ucX ubZ ucR pluslocal67 bad62
private def bKF:=tree85 jP (fun i=>[jGAEv,jGAEw,jGAEx,jGAG,jGAEy].getD i jGAEv) (fun i=>[(wBD),(wJ5),(wBf),(wLt),(wZK),(wLZ),(wAo),(wFT),(wBg),(wNr),(wOk),(wAY),(wAU),(wMI),(wBq),(wFe),(wBU),(wEs),(wLw),(wX),(wE7),(wV9),(wCH),(wIg),(wLO),(wAG),(wC2),(wIa),(wMJ),((fun t=>jD (t%268435456) (t >>> 28))),(wCY),(wGi),(wAd),(wKm),(wAs)].getD i (wBD)) (wBD) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDu7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:0<= d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZCq k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB)
   jFDB
  (jP 27 (bKF 0x386431a42700fce7938e0d82307e98d088116047cd1b8b731031cdab9cafd9ef1016eabc0df11c3ed1a446d122603812871401c099cafc652c780dd0480fc4ad1820da0018f80784f140ce72bfb9559b01fa0a00e1c85985e1b00c0b16c45014600ec8f04837051c58e71feee55593f61a05da349b22603812871401c098a338ff6ca58f01ba0901f9b820da0018f80784f140ce2dce3feb2ab3603f41401c20f) (bKF 0x6dc2674714300e49e4c03ff898d1400038300038905148e79c8f61c6e4fd6005c0df870b7b91d6472344211ce31eca60181511ccf1cc6ef0a0e3ff83337324ea3181bf0f62fe49e2c416cc0c31a540401e50105c39e0871fe5c39df8392005f61ac3c712789894d61a140000e2a05060161cf011c7f970e78f24b80bec3583ff891be27f014c5a7005ca1f2488022030c8d70a2c1670e7fc24438df26f0caac4fca29fd89277a183a30391f638837400d10c7244712871063037328dc00dc0cb90101050f12930a9328df1bf6f052c38ff4443385dc249e238463a9d580df8d8ff8dc90f239065392e27886068c21100402b813c7e678e2387828727ea6e13dc2751bc0df88c5fe593074c5c8626ecc4c2c0c240c500005c27bf704391fc0dcc818f8394fec327b926cc58a48a08885c1e36723ce1709b413c353c0df8544f937924504401d4001ea08a1ec0a71fce3d600786a781bf00814970d5df1d9b3a6c226ce70c2890a0420073ce3b391f3876138c0c78329fb0b5cf91be64c58312016a24048a0567c50b703a71ff0d7137b8751f037e1b37e7323777e29c99185858a81940003a39139d70438ffc37d4989f8602f47c0df87ad7113a54588300d488b63860043d282942c0260490b8d28eb0d863dcf391f661e9d5610c22294182aac01bf1559f11b3de15c5126008104729e64c6986391fcc2a8cb09f43f61831c643775f13726462606220658081ec5733701d393f1e23e63629eec2d43e06fc3f5fb46839379f47271303112901102247f78382f891391ec57a585a9f853035e1cade4d98944504444c4e87887672bd6b4c353c0e06bc28578d0c84648c540c41158f13212b0505e54737e2684a9f0dc0d7864a76cce9d8fa3653780c5f3bc7329004031cbe2785e5d8e7e0e0c9ce27bc0471c7811ffa9de06fc454fe0c52db0402106228c58211713b869ba8711ec08fba531de595a49c7fbfb61f304e9e2a3f1037e2525e84e70e8e33e27cf917870f480005727e4bc57ccf122104e2f9f1dec5c39d7875303f037e218fd238097e8bc71e67db140823a7e9394f59cf064f738bcf9df8b8600fcf8e017df81be21a3e7387a0c6e171f99c1e3b2a0100ce5e2b0da67c601a2717cfc77dfcee12f9703f81bf1050e938097745e1c5cfccc480823a7e9394f4ce78c1ee717f8efd60600ffc1780befc0df10cfe5ff1dfc053169c017287c92200880c3235c28b059c39ff091012aa717e4de18df89f9453fb124efd28769114e28b0a5bc104e2021408198aa713f0b6f3b1fb0a8df83139e02e3b09906c1002e0e1bb0f2378a99c4fb0b19b8189e53bd86667fa165b8062f9de2780ceac0301072f88be25f5d8f7e04d1939c4f7810e38f6fabea7781bf124be5e5c89052ac51214084226187062c3d88e717f00e0dbe0ca7ec2e2bc829562890a0421132c1807243d88e717e701c1b7c194fd85e57c580a058a48a0888589d0e278d94ce3feda09e1a9e06fc2a27e450c82b8002c467a6de1ce2a38bf80d6620451bd852473a18f878b938b838980baa0204756165e3de57ce2f9f0221bd9a387a9f81bf0f87e810f17e004180900d012087f0487008e0fc44e6717e807563129ff61b8df81f2438b8e524211889cbc060802873e72bf67c27d8522f1f3879d4a104c01e1270e0e1608020e0cf8aace3fe1f84fb0c04e57))
  (_zz8 (_zz7 M U d0 a4 a0 j d1) (_zz8 N d4 a9 Q w e2 b9 b0) (_zz7 b1 b3 a1 n x rowX63 p) (_zz8 L d6 a3 b8 c1 c b4 A) (_zz7 c7 b7 b2 B J a8 c8) (_zz8 r c4 a2 C q K c0 F) (_zz8 e0 c9 e1 h5 g5 n4 j6 score61) (_zz8 score62 ubc ubU ubW ubg ubZ ucR bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDu8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:0<= d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 obtain j6|j6:=j6
 .exact uDu6 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubU ubW ucX ubg ubZ ucR pluslocal67 bad62
 .exact uDu7 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubU ubW ubg ubZ ucR bad62
set_option maxHeartbeats 14000000 in
private theorem uDu9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:bZFm a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:bZAs a o R T g uu)
 (a8:bZBJ a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:bZF3 a o yy R g zz)
 (c4:bZAR xr yr)
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 obtain e1|e1:=e1
 .exact uDu3 U d0 a4 a0 j d4 a9 Q e2 b9 b1 a1 n rowX63 p L d6 b8 c1 c A c7 b7 b2 B J c8 r c4 C q K c0 F e1 score61 ubT ubU ubg ucI ubZ bad62
 .exact uDu8 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubU ubW ucX ubg ubZ ucR pluslocal67 bad62
set_option maxHeartbeats 14000000 in
private theorem uDvA {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rB:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZEV i e m π₀)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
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
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:bZg e i a m y o d)
 (bad62:3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v<0) : False:=by
 rcases A with A|A
 .exact uDu2 M U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 n4 j6 score61 score62 ubU ubW bad62
 .exact uDu9 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubT ubU ubW ucX ubg ucI ubZ ucR pluslocal67 bad62
set_option maxHeartbeats 140000000 in
private theorem uDu0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0<= i)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:bZAT o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:bZBk a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (p:0<= k+3*i+T)
 (L:bZAh T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:bZAK a i R m)
 (c1:bZBj b a k i m)
 (c:bZG s R zd T g₁)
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
 (a2:bZAZ uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:bZFx yy v g zz)
 (c0:bZFv yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e0:0<= 1-rB)
 (c9:0<= yy+v-g+zz+rB)
 (e1:bZAB d)
 (h5:bZAY a z)
 (g5:bZEN k o i T)
 (n4:bZFi k a d rB)
 (j6:bZDX k a g₁ rB)
 (score61:bZt k l s a d o z i b P R v yy)
 (score62:bZX k l s a d o z i b yy P R T v)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucX:bZAl e g y)
 (ubg:bZb e g₁ o d)
 (ucI:0<= 1+o)
 (ubZ:bZi P d g g₁)
 (ucR:bZLN d R P)
 (pluslocal67:0<= -e\/0<= i-1\/0<= -a\/0<= a-2\/0<= 1-m\/0<= -y\/0<= o-2*d-1\/0<= o-m):
 0<=3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v:=by
 by_contra! bad62
 obtain d6|d6:=d6
 .exact uDu1 M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c A c7 b7 b2 B J a8 c8 r c4 a2 C K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubU ubW ubg bad62
 .exact uDvA M U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 c b4 A c7 b7 b2 B J a8 c8 r c4 a2 C q K c0 F e0 c9 e1 h5 g5 n4 j6 score61 score62 ubc ubT ubU ubW ucX ubg ucI ubZ ucR pluslocal67 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem u2m (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4<=Pay)
 (common67:bZOs d g g₁ P)
 (strong67:e=1→i=0→a=1->∀ j:ℤ,h=4*j->2*j<m→m<=1):
 0<=3*k-1*l-4*s+1*a+2*d+1*o-1*(a%2)+18*i-7*b+2*yy+2*P-1*R+5*H+1*v:=by
 have score61:=u2t r pr
 have score62:=row62r r pr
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
 refine uDu0 (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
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
 .clear * - r15 r18;omega
 .clear * - r13;omega
 .clear * - r28;omega
 .clear * - r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - yr0;omega
 .clear * - r43;omega
 .clear * - r44;omega
 .clear * - r38;omega
 .clear * - r24;omega
 .clear * - r23 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33 r5;omega
 .clear * - r18 r25;omega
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
 .clear * - tu;omega
 .clear * - tw;omega
 .clear * - ext₀;omega
 .clear * - nc;omega
 .clear * - nd;omega
 .clear * - nonzero;omega
 .clear * - ;omega
 .clear * - nc;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - eu ex nb;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .simp only[ue7] at score61;linarith only[score61]
 .clear * - score62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - r29 r18 r0;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - common67;omega
 .clear * - rootLoc r32 r30 r18 r45 na nb;omega
 .clear * - strong67 r7 r18 r15 r13 r0;by_contra! bad;have b67:=strong67 (by omega) (by omega) (by omega) d (by omega) (by omega);omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionNrRoot70
