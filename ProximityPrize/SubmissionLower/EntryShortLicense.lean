import ProximityPrize.SubmissionLower.EntryStripLicense
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Contact.Entry.Auto

section
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace Chord
open Aster71.Census Aster71.Tests Aster71.Layers

/-- Packed entries store an abscissa, a weight and a rounded upper bound.
The query is used only after checking both endpoints enclose the given degree.
All used entries are validated against the original occupancy formula. -/
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
def elem (i : ℕ) := Nat.shiftRight 0x92aa82b916cd255505722d9a4aaa0ae45b3490041cc668491aa82bc5ddb2201073e598242aa0afeabec80041d2d18f8faa82c2fe351e01075861363aaa0b195e1c70041d96ad98daa82c9b6f31a01077325ce32aa0b3471fc60041e0345e8baa82d088271601078eaf762aaa0b4fe7c450041e7303689aa82d771d9120107ab06ca22aa0b6bbf8440041ee609a87aa82de74090e0107c834ee1aaa0b87f93c30041f5c7e385aa82e58eb50b4905de215e14020fcc871c2554174929a840083fad11f075505d983a20c02100a79e4155417832438200840a8a87035505e81aa60402104a5804055417bde1a8000841ac1a2ff5505f6e24dfc02108c38b3f55417f96147e00842b7c68fb550605da69f40210d0349be5541835a247c00843cc138f755061502c1ec0211166603d5541872a3d7a9f8322f39af401089d2db9e6aa0c48b63bcd2818e50ab79008457ba3af155062c1935e2860c9dc543c004230824777aa8319f198ef49064b6929dc0211a9db43b55418eee4376a78323d2faec0108e82411d6aa0c873573acf819c8edb7500847dd73ee955064b882dd2780cfe14aba004243e3c673aa8329c0b0e73c0687d4b5cc021247903b9554196e191729b834db2e4e40109385bddc6aa0cc72da38cd01aac207710084a6a664e155066bb2f9c2780d451ccb8004258a7556faa8339ed58df3706b6d779bc0212f0a033755419f037b6e8f037cde3adc01098e67c9b6aa0d0899436ce81b09d606d938377730eda0109a4e721b2aa0d192d8364981bed4ed6c0084dde884d7550694ec3dae460e1991535804274ca1e6aaa834ea684d528070ac131a80213d5e11b4d541a96e476992838e4328d2010a032c79a2aa0d5c60cb44981c918086800850defcacf5506b6b2d59e7a0de69eab3c601d4e08c6700851a86accd5506bf405d9a8a0dd02bab34a81cbae62660085275cb0cb5506c7d8f596480e92accb2c1c1e61f596500853473b2c95506d07c89923a0ecee0d320042a0e6d563aa836c9588c74e06ebbd6d8e2e0f0728bb18042a7b64e62aa8370f23ac5360736e4758a480ed3a82b14381ea4c0d6200855d52a4c35506eaa8ad869a0e0114cb0ce01ced34d619703abf184c31b078f12d1840215ae07d305541bcddeb60a203918244c12b076b3891820e0fad709b00042bcfe6b5faa837e28aebf2a0778f7a57df8100af662f8042c462d65eaa83829adabd3c074dc3f17a480f2c5462f45c1ef92c25e7b84116bfcbc010b2fbde576aa0e1c4942ecf01d5f38f5d9503c7647abb1e07b436297608100dd812e8042d3a5a15caa838b8f0ab939076b1a55724a0f532deae4841ed93745c8d83e4bf70b9050810e5e5700216dc3532dd541c808805b9b83bdd460b72d079b480d6e3e0f90bfbadc581f973e95b788430b574b6010b8e4fd16aaa0e5260aad5301d11f065a9903cb0ebeb51e07d773796a280ff1a4dad3e82144e975a0085d79e04b35507324905666c0f27b7daccbc1eaadaf598e83f35ce8b3150801ea5165fa10a9fa0acb982297d96590085e872b6b155073b6bf9627a0f0f1a8ac4b01eff015588d83fcd354b111081c67fd621a1054deaac39022f4674580085f9a93aaf55074499255e660f667322bca01f62b63578d8402f112af11082948cd5e141084b45abb9023354e55700860b44eaad55074dd07d5a780f3f26cab4bc1f2f779569103fca58ead13082efe995a0e10b5a462b39c23498135600861d494eab55075711ed566c0f7d4eb2acb41f78470559104029e34ab0d0852263d560610ef42a2ab682453ead5500862fba16a95507605d6552680fa1105aa4b01fb400d54920404f880a91e081ff1c952261091d0c2a41821e90fe54740477941aa8010c8536454eaa0ed365b29cbc1fb63c05393840566d2a726080e7e514e36106f25e29c502148a7a538284461a4ea6fa08b792e54db01280f4aa980432af83f52aa83b9891aa53e07c299454a5a100094c294942078993528f841a7066a515085b5e314a04114cd24a93e8231aa3c526784bc0ec2a4010cd37cd546aa0ef8f6d28d281e89e2b5197040407e0a325082a2c85463610a1bd428c4021f165a517f0462ae00a2f908d9fff945b812a7e47a880433f04ae50aa83c2f732a14407c1f01d42680ff9c0a2849020e8a4b508e042cd39ea1140879afdd4218113478ba841022ed11b507b8478ef46a0e5093f02c141b612d4d7628334269e4a850008692d6029f55078f6b193e6c1000f8727c942109abd4f8f042f2d189f14088705b13e1c113fad327c2422d2fa64f80046d6eac9ef808fd3c6d3de212374b427ba0250c9464f6384eb32d49e010d5052913aaa0f31e2ea75341ed679c4e99040d92fa9d25084ea2fd3a3810e67fc2745422410684e878454bcf29d0708cb97d939ee1222beaa73bc24d3c604e6e04c56a8a9ccd09cf922538021af821626d541e8a0594d9f83fa055c9b34081eb4e93660105d11ea6c8c218c7e24d8d84422bda9b1608996da5362011661a4a6c202356f634d818475db489af1093c815935d212c24fda6b50270bcfe4d63050277f89a010da8f14d32aa0f5835c264f4201a3ce4c9984170be49930083a2a55325010b5ac22648821cf2b24c8d8448b222991308b3d895321611ade5b2640c23eab034c7e848aecf498f20948798531cc130178226350275ab504c60051bb69c98010dd6ffd12eaa0f6b7ba25cc421070344b96042b2d9c9727086b3e012e32114e6cba5c48231805d4b850474eb229704090524812df6125d85f25bbc259d9074b7604baddde96e609929e112dbc137300525b08290f7374b0087032428955507bf6a292a681082088254ac219a4e94a94843786d095200895c7992a2a118cc9425448234f9154a85047c30d095030918e1b929f41286d52253dc25471744a7404cd62f894da09e07945298614aa4e1a500438db5e049aa83e48fec9335084861a9265010ff459a4c7822ae354498a846a0f24930b090253f526081246bb824be4256186f497c04aea1f092eb099da5c125be13b4d05a4b3428dd890495b0557fda292010e68bac922aa0fa5bd9244e0211d14248978436c52a912a08833fc52242115643aa4464233dd04488704815bd291060928f141220812653d4243ec257afec487a04c0da3290f10990d8e921c413bbc8ba435c285e7854865052e6cb890ba0ab2fe5120021d3800a23d541f729bc47a683fe11748f2c0886b2911e4411670c423c6c234eca34789847ca2088f0a092489951e0212a1b4523bd82621815477904ce75e68eea09c68b191dc213ec4f823b64288464e4766853135a48ebd0abab1f11c021da16e1235541f99e0f469d042abf508d30088118f91a48116e7c3a346c2384ab1468a847edf368d0d09249f451a0a1298c0c233fc25ab05f467f04b7eebc8cf309a8e96519da13914f92339427ce7da466d851522e48cd20a5c3ba5197a15a5c00230043c1bbb045aa83f8294e8b36087263a116541150aec22c7823817b8458a048854b28b0d0933546d160a12b7a0b22bfc25eb16a457d84c7d8328af309ba2c3115d013ebdfda2b90283022a456c8524da948acc0a9412cd157815e2605a2ab42d2556a4500879f5c14895507fa3601128e1068271224c422527504494045f13d4892508cc458d12341202657a244024cba2d448404ade29288fb09a035e911f01360b63a23d826ecc39447804ee044688ed09eca3dd11cc1427b43a2390287cae84470051afa1c88db0a52b25d11aa14eb18a223202b08e52445e8582087c88b10b4c844d10021ef049f21d542010896439b0444e2c6872b08bca2d50e52118c2b7a1c88239e980438e048283fe8711093c62010e1c1297a0121c0c26166fb437e04d5b05286f309dd0ab10ddc13f24f821ba0286d77143728516546e86e00a49bfd10da6152da8621b1c2b7e463435e0591a14c86ae0b7a49690c021f668fe2155420385e442a284291936852a08cdf12d0a4811d606c2148423e7133428d048e63068510095030290a1212ea55e214042681b44427c04e92c9a84ef0a05929509d0145c9102137c298ebfd426b854a0bd484cd0ad1b4a9098816141c7212dc2d7259e425505d7f98284010ff034f106aa10302b3a0cbc2309cb24192847992568320090c1f750636124b0f0a0c48255163b418584bcddec830309a5818905fe13779e420bec27498de417b04f77fce82ee0a1da6e505d01482aad20b7c29dfb02416b0557db0482cd0ae8962905861651c1c20af42d3fa67415c85b50ba682ac0bbfcaf90402205e02220554208871a409c0451e1ea812a08e74935024012332cc2046c24cd9aa408c04a18d4a8110096dc595021a12fc24aa0420266668f407e84ebe34680f50a065f2d01d61484718203a429399ac40730530663080e20a79901d01ba1531c5f2035c2afbf924069856c592c80c70b271c9d017c16c60fd202a82faa06840008837e1627f55082c2be4fe9210c1bdc9fcc023590a33f93048420227f1d0936cad8fe321297ea51fc542585b023f8604c969147f0a099e01e8fe0013ae2c61fbe028188183f78051b30cc7ee70a6e1834fdc4151b5d59fb742ab6d6d3f6d056090cc7ed30aef0580fd8e167ed2d1fb042da14e13f5f85bb07627eb50bbb4f88fd52181eca81f80442ca4783eaa841b22027d45087df268fa6411b168a9f4ac23ef0f73e94048588a47d22092a2da0fa36129eada9f45425bfc7c3e8684ce42527d0609c48fc4f9fa13f2f981f3d428a79603e7a051804d27cef0a4f0ab8f9cc15102d61f3882a87c743e6e0564a5507cd60af14ac8f99e16417d29f31c2d5fbd93e6285b2f0b67cbb0bac6494f96217e7fe79f29c30f175f3e00887bc3e27b55084064b4f65c11f26351ec98248a1eb3d8f04a68e1a7b18096de144f62a12fd1319ec40266ad4a3d8684d5eda87b0909c30320f60613ccbe29ebf028425103d7b051aca167aef0a61b3d0f5cc1537de41eb782b445713d6c057ce3c87ad10b2a1e70f59216c4de39eb0c2e3570f3d5b85f25ff87aaf0c1fef80f544190255b1e80444fafdf3caa842546f07954084f052cf25a1215f769e49424d457e3c8e84b03d647915098d32b4f21813824101e42c271c0473c8284f55ccc790309f6ce80f20413f9c2c9e3ec28a00e03c7a052a1d8478f10a67834cf1d6151d58f9e39c2aa4e1b3c6e85768d0c78d70b16d850f1aa1649d8b9e33c2d3e8a33c6385c4d28e78c50b985388f17a17a76af9e2c8309b7453c58061b11e078ac0c54cfd0f14c190625b1e00446215783baa842a5fc0773c08cb1560ee5e121a7e89dc8c253552d3b8f04b4757c771a097f5f2cee2c132c5819dc3c26fbacf3b8384f76a0a76ff0a2031d0edf0149933a1dbcc29b410f3b77054701de76e60ac40520edc415bf2751db702c2661a3b6885ac5a1076cb0b84efe4ed8c1754b2b1dafc2f7e0c63b5a8616710c76af0c5bfdc8ed52191707d9da7033cdf463b0088ea34dc7555085ef97cea7a11a39641d4c824286c23a9284a7edae7522096076c8ea3a12f928b9d46026650023a8784e7249e75030a17ef48e9fe14627dc1d3e82945b5b3a7c052f3c2e74f00a939e3ce9ce15a29169d3802c0a7523a6b05a590cc74d20b68cbc8e9921759b959d30c2f6cd313a6085f5688474bc0c122db8e96e1873fbc9d2cc31688f33a580639346874a10ced64d8e802244637e9cd5421a4ef239a2045d39987331091be360e652128e5421cc8025e61c0398d84cb260e731609b3a550e61613ec9999cc0c28a280f397f052471c472f90a69c86ce5f014e0e049cbd02a2d41d3976855dab2a72e40afaf07ce5ba165bb369cb682d1035e396985bc5ea072cd0ba6dc6ce594177c7dc9cb182f77011396185facf0e72c10c05a378e57a184bded1cad031bf0b63958864458f072a90ccbde30e5381a755209c80449d23f238aa8439c32a7136090dc278e24e12bf1f21c480261ddf8388d04d54b4c711609c27b20e21e13da7901c41828980e5387e8530708870f60a9023d4e1e2156566e9c3b42b3b58438708592ed1470de0b3c37f4e1b216c41331c34c2e41394386605e3bdfc70c40c0812b4e1841830ee39c2f03128cf4385a0646df5270ac0cd28868e1481a30b851c27c3511b183800896475766f55087dd910de9411661991bccc24a8dc2379504adfcb46f2509786c94de38135a4581bc58274586337868504bafe6f090a230fa0de0414a1c5d9bbec2a002b237788562e2506eed0ae272dcddca163a5cb1bb742d67018376c85bc5cea6ed30ba80b2cdd9a17b0c0a1bb1c3026cf03763060902426ec30c2b1f70dd7e1899eb29bae43201d8b375b8648e8f06eb40cac070cdd5819e5b159ba9c347ee71374f06b8be746e01132055dcdaaa111067c9b508239af7d369784a678066d2509860de4da3a136b0089b460274fe69368805030b1a6d0c0a1fc838da101473d381b4142937347367e854209686cf30aca80d0d9da15ec58e1b39c2c8baf0367105a4852e6cdd0b6feb24d9b2171f22b9b3542ebecf2366905e40f646cce0be918f0d99418151971b31430d416e366106276cbe6cbe0c71ad44d96c19713bd9b2c033bb805365386a0e25e6c9f0d8cbb6cd80226f5f819ad54224a5b335a6045f7e186b34093dc41cd64a13277991ac6c2740b15358a84fad8d66b0c0a2fd0acd6101494c019ac0c29b0e2f357d05557fa66af30add82a8d5d416415d19ab882d7a222356d05cf370c6ad30bd8069cd598182660e1ab2430b414a3561063530d46abc0ca028d8d57019893109aad43380df73557868c17e06aac0d34835cd5481b021fb1aa6037d8ae6350089ec861c6955089d01b0d26e127317e9a4b425c92a6349384cac32c691e09cc1dbcd23013e36ce9a440289593e3486051ff5be69040a7661c4d1fa154f3e71a3e02b2ee5a347985784f2e68ec0b25a088d1c616d84e81a3782e5206d346d85d68fee68d80bc60c3cd19a18481a71a32031408a734630631006868be0caacb24d178197aa121a2e4336554f345b067ad09268b30d12326cd1601a5e0df9a2ac357e8b4344f86eb6cac688d0e8ea7e8d002287571619d54229dd2033a5046f9eb8673d0924974cce6812add2319cb825e63d5339204daae04671e09da84a8ce30140158b99c58283679333870521480a67050a806bc8ce06151d03c19c002a8f7e6337e0560679666f70ae5b5e4cde815f87ed19bb42cc80c9337385b0b76066e30b81be48cdba176689c19b6c2f10401336c05eec2c266d30c08ac2ccd98188d32399b14321923c336106510e8866bf0cbe4244cd7619c88b399ae034048f63359069de2c266b00d4f929ccd581aef17419a90372388e334f86fe49c6668d0ebad50ccc0229406f79955422c7bcb32a6046ff53865310974fcf0ca5813252431949426f4672328c0507d8e065110a3e34e4ca1214ea650194142a45cc7327f855e66b464f90ae95a6cc9ea160f787993b42d18b48327205c7954264df0bb90088c9ba1793fec993642fb1c2b326b060355ac64ce0c4e4a70c990190b3a01931832617073261065f279464be0ce4dce8c9741a1806e192d434f719e325886b31d0c64ad0d8f3b0cc9541b5caa819280386012c3244078fa9e864011509c3ecc6aa1178e3518d0024af655319704c9e708632809b858f4c64013d543998c5828b071e31888526fed263050aa28e04c5fc15ac30218be42befc7b317c0581cf8062f60b131494c5e41664dd518bb02d8a3f6317185d6a65462dd0be0dcf0c5b01819d5a18b5030c3847316906218d0862cb0c8427d8c58a197b00618b0433922be315e86861d9262ba0d2a6ae4c5661ae476718ac0364658d315686d8a3bc62a90ddc0b9cc54c1bf8fa798a783951d06314587961e30620115779ca4c2aa118df7c984e82567784309984c1723e612909bfca08c24213e5156184682882074308b851a5558610f0a6bd27cc212152d20e984082b27e92307f857044b660f50b2e1648c1e4168c275983c02d590a9307685b7698660e40bbaa3a0c1c217a94401836c3026e90306a8620295660ce0c81f25cc1921964374983043405a6c305e86950d1460bb0d3eb474c16e1ad0d86982c436a10df305686e9d31460ab0de99544c14e1c2bd789827839ef6873047079bb1b8600115ea0684beaa11a31b917ce025c7b212f9784d409ee5f2909cd7018be4613e7b1b17c7c283837e2f8c851b25fe5f110a6dc0bcbe1615317ee17c182af61db2f81056dcc245efb0b119f18bde8169301697bb42e0d39c2f7585ca17925ee70bb66ec8bdbe17f9e3117b503189a972f68863f82ba5ecd0ca5cb50bd98195f33b17b1833ad9b22f5f069edae25ebb0d5d55ecbd6e1b104a617ac836fab962f558706740a5ea20e749134bd321dbedb497a303dfa2132f3e0823c1be5e0116614c00baaa11b84e9974d42641d832e9484ed912c5d210a0f4a3cba36146f70c9745829693902e870549b2d65d090ab83744ba0815bbe15973f82c31c482e7d05961b165cf80b3c5508b9dc171eb931739c2f2fe102e7185f7c70e5cdd0c264430b9b018aa3729734432628d52e67065b24fe5cca0cde7eb8b98a1a23af1972f8356f1f42e5c06ce89345cb00df6de08b9541c7879b9729439dd5732e4f875fde685c990f09ab28b90e1fde612970045b76f812daa847364305b3609971ea0b65213d1c1596c802891f902d8e051fe97e5b150a70f138b61e1538ca996c1c2b6170f2d808583754a5aff0b16bf08b5f0169ed3416bd42da140b2d7885c50d385ae90bcfc2c8b5c2183093a16b6c31428d32d69864f3b8e5acf0cc69024b59819ca54016b20343ab5b2d6286972d005ac10d594f14b5781b205bd96ae036f413e2d5986fb200a5aad0e3ca6b4b5541cc119696a843b3bdef2d4e078701505a970f4e3190b512200e7f0168045d7ed2b2caa8478b8785939099174e8b262138635c164a427daabe2c9085161f6a591f0a39f784b23414b9b8f164542a027c42c8a0543f09a59110a9ddf1cb21215b44b1164182bc58462c810588741e58f90b5a3970b1e6171a026163c82e567ba2c7705dc43f458e40c130454b1ba18aa630963603217cab2c6886662c9258ce0ceb4d7cb18e1a6acbc163103557dd32c6106b5f9e658c00d8228d0b17c1b312d3962e03774db12c588717ea1058ae0e541390b1501d3c272962943b0f4822c5207684158589b0f451b28b1221f96c9f161f8435677d2c008bf3c804575508fc20ecae8a12ac21495cbc277493d2b940505968c571f0a48b584ae3214e68ad95c542a416fd2b88055ac62c570e0ac4b01cae1215d66e115c102c4af112b7f859da40e56fa0b64e314adea171f2ba95bc42eca3742b7505f8c50456e60c1695b0adbc18c61f715b6432521b22b698668d14856cd0d10b510ad8c1ab9b0d15b0836267682b5f06dba90856b90df1c818ad661c73cfd95ab43a10c6b2b540761e04e56a10f1f3ac4ad361edfcd915a404023a6b2b42085b38da56011875b920aaaa120db091550025fe83f2a9804f1fe5a552c09fe4ea4aa4a145b3f69548429259df2a8f052f4d7255190a82a798aa2a15404f79543c2b362e12a860572623a55070b0c4714aa081648f57953f42d79c722a7b85c8ed3854f40bac2cf4a9d817e8ea31539830b2f102a6f063d53de54d60ccc03e8a9a619d6e3915340342d8cf2a6586a0e52254c80d632468a98a1b0a1299530036faff62a5d86fd020e54b70e2a9098a9681c9f4a8952c03a07f0f2a540774e162549e0f71426ca926201af809522042c253f2a3f08a4ea0c5401190aa2eca6aa12232de94d4024b6686299c04dec694533009f15278a650144e52d14c882943df4298f85332c8253190a9217d0a626157e65c94c402b591e429850582c44e53040b364b88a60016af57a14be82e2c580297b85d2b5aa52f20bd243cca5de17db85594bb03026d51297486130eee52e30c605a60a5be191084194b7832497d7296d065db25e52d30d0566bca5a41a206b914b34351ca54296486ba1d9c52c60d96b1b0a5801bbab4e94aec3868274295a8732890852b20e8b8120a55e1d651cc14ab43b33be4295407880c7a529c0fb858a4a528205be27949f44655ea929360956b5d6520119a6cb98a2aa1238b9c144f026c3629289a04f21e6c512d0a12e418a24c148665d14484299b0cf288d8549538851170ab0ac90a228158f3451443c2bba7dc28860583441a51090b1ed2dca20416b212f143f42e0fea4287c05d80cd450f50bcb2820a1e217dfdd31439c313e09d28708645bbcc50db0cc97b0ca1ae19e802b1434c347e040286786a6001a50cd0d62a190a1921b2157394310372ed64286106f1e61250be0e14cc98a1701cc0cea142c83aba58728570772156e50ac0eff668ca1461efb44d942783f19834284888460fb45085114d0f0ca0d825ee4dd14004692af7827aa849394fc4f4e094f6d709e6e13bb2c013cc02830777279585172e7e4f250a589e389e4614cdfc393c8429d60fe278e054d3e1c4f190ab121e09e2815af5ac13c442bbd2ff2787857fa06e4f080b3876d49e0216e7c1a13bf02e7ee9e277b85e666e44ef40be874a89dd8186902713b903210476276f066116044ed70d0d62989da41a8a01d13b40356ed39276706b9566c4ecb0d95a2109d8e1b8a68513b1037a6772275d872d5f9a4eb90e74b3249d641da3dbd93aac3ccbdc4275387b614164e9f0fe264d09d32207ce9093a4842b5f70274208cb60e64e76128ced7c9c0235ee2571355424c7f8c269c84eea9584d3509f7c4609a5a145c8c19349029b937a26908542288e4d1c0aa9c7409a301590edf1344c2bbf00226880583ea504d080b49fcac9a0816d8540933fc2e5fd68267c85e713004cf30c06326099d8189418f1339c31f0d7e2670865d2d684cd70d26e5fc99a81a9174f9333436682f5266406eb1ed24cc60deed38499801c74bde132e03a8d9de26588781c0844cac0f4a9f6499481f81a2a1327040f2278264b084e7e5a4c8d11337bd498e42639210930046eb1cc925aa849e6cbe4b4f09600650967c1392c9b92cbc28b817f25930537191c4b220a8bb1c4963e154474e12c6c2b03574258b85700d0a4b130b000c5496201630eeb92c282d2a144258405adc99c4b030b870d1c95fe17556fc12bec2f3ccc0257b85fa42724af10c2e20ec95d818bf60592ba032218fe2571865e51284ade0cf272ec95ae1a8116312b50358c217256806c9006c4ac90de7008895861c659df92ae83aa784f255b876987044ab20f19628c955c1ea66f392aa03eb2933255187fcd6244aa01029009c952c2199be212a3c4514c07254388ea20b44a7e127bf294940238d734b12554251eef1249f04eae9b049330a1fbad0925a1493a5b9249829f279d249085510810491b0ad05504923015d010c1243c2cc6044248385baf9d649000bb46bc091f217eadf1123d83048741247806267f8848ea0c89ff5091ca197d0b69238433a6c56246d8696388c48d50d71aed4919a1ba42a6123103911ba124618728c51848bd0ea1f1b4916e1deae56922bc3da746b245587d31ea248a60ff3ec989138212d65912260436a886244608d8216c487f12a807b090023a6ab0911d54254a94023a084e74ea847340a2615f88e5c14a0ef491c9c2a0e7d92390855880e4471b0adfe12c8e2616419ff11c402ce7a5d238585b2588247050b99a5d88dfc17b38bc11be43024c9223798621fc9646ea0ca02bb48dc419ece3191b7c345f9ad236906d827fc46cc0dfaf8788d8a1cab82f11afc3a9b8a0235b079350bc46af0f8f46248d561f9a7a511a9440b4fb82351082f54464695113ffff48d1a23a7e6591a0c4a5b84e233a89dcc3d646011e0a949c8aaa12bb2a4114f027f0e8522968532c4e045250aa131dc8a44157077f114802b1f367228d8577bd0e45110b42311c8a1416fdd81913fc2f8db54227c06136b0444f10c6d1df489ce19adad39139433b3184226d06b5383e44cf0df12f6089861d1f14c112f43b8e14a225a87ac68b644ac0fe47a18894a20ae1c791284426be00224f08678cae449b1104457c891e23c7475912044bf904f22398a17eeb444011eec522886aa12d118290d2c269930c219a05205880432d0a7374b48646157eb5490c642c3e0d2218805adcb0643040bc74f4c85f01875cd190bc432092362171868d524642e00d3d121085a81b9b32c10b143a4bdfc215f8773ceda42b80f4ed0c8855e1fb5ea290ab0402e83621520849383e42a110c6f00c853222b0a7110a4447c74f82142097e98e64276143604b884023fb76611055425ce27220a584d8f7b841330a554550824c156d802104602c9f2be208505d114d440fe0c13541481e818f02a9103bc32b354e2072868db6fe40d70dc2b074819e1c52d16903103afff1f205e8792f06640b70f813ce481621fc107a102b4408939e2053084d028440a210e124f0812a23ad76c10244489bbb620448967138a40831351a54c80e229f69301018c598e7612000906cfeba3f55097e8e347e80140d7b98fcbc2a017381f94055ae0c63f220ae52f487e3a161be090fc3c2e19aa71f8685cc38283f030bf5d1d07de81919dae0fbb43361a6d1f6d86d56c8a3ece0e5337247d861ddbb430fad83ed2b8e1f56082d5d5c3ea410e887d07d3e228aec90fa5847d64051f460963a2803e85136347d87cfe27de6d68f9b456d513a1f2f0ba95e523e0121e8a1a07aaa13133288f500284ce3b1e91057a20f03d150b620b447a161778a250f4142fd476a1e7a864b96623ce50d4a7b0879b41ba242d8f350387b9431e670737f72e3cc10f2ba5f879781ef139f0f2b8417eac91e53886e400e3c9e1186f3c0792624cf5548f2284cb7b401e408a00f6003c7714fe264c78da2c17d838f1a05a646371e009184a0543b550994aaec76a01368df40eccc29f74421d910581afd83b0e0bb2004875f818c419c8eb9035b8bd21d6c86fc07483ad30e47c30075961d6ec588eb183c01cdd1d61079e6aa83ab70fec52b4755221c353f0ea8046377181d4a8938b04a3a8e130cb2dc751426d2b140ea184f23aff1d3f8a3bb6d63a7515812d9474ce2e2ba0c8e80490f6d3f1caa84cfe18e39360a74dab0724a15f37960e43c2ee822d1c8006263ba038fe0c610a4871dc1a1eeb90e3b0349a4631c7006dbf47438cb0ed52e0871881e7c7420e3043db3bb31c5c07ffc22e38aa10f89460713624475c10e2344d7559a1c428a109b16387f14bca11070ec2b681328e1b85a7ac4e1c320beba928380125881c906eaa1355c388dcd42a272261b9205887ab4370f0bcb59186e0c18457818dbf032271421b7c065a6e1a36e20db752446dac1cab3488db343b561da1b6287a7463236ba10014e806d5e2187de78dab443a4b101b5308b8280c369612c3ce806d1827603920da145186fcc1b400a7396e03676160346506cd02f728578d9406c3b18a1b00937572aa355509b606d86a82147c8650d4a42bd9a0a1a8c05c4771c35130bb6e9746a1817f35da8d3fc31f6bdc1a7a86757de434e20dcfe17869a41d534b28d31c3d3b55f1a5e87f8b77e34b210b39a94694a2360e1c0d2804864a4b1a4c8959b244348c13eb9634690e28dab850d1fc55249c21a360bca2108346917f9c9d068be32bb8000d004a1a372019aa84e0992233330ab461286650161aa688cc602e65273198785f7114033010c7bf35865b61c8c8780cb403b8e292196487a7479a32ba10485374657220b41b90cab8449b77b195388d9a054329a12cf41ec6518284f19b0ca28517163919408aab0f2e32771684a81464d6302b00b0c94c6ee2a5119009502a0ce315509cc6400628814833330c4882d3e6451884861dcf8c30e40de6f0d461a21de2d9d8c2f04121763185508d033ee309d12bbe560612227c0b478c22053472a218400add100a30751717a41c60e22f400928c1646d0ccf4180095e1ef102f5509d79bf85e521644a380bc4c2fa776c178086515b062edf0e4301485d941ef8a340baf041ae7091753890581f22e99134da5785d2427fe5418ba0c569691d173c8b71bd2c2e7217d559345cbc35d5b7d8b9187d9431d170096d491ac2d5509e2da205a7e14ff76c8b46c2eb976e16848630228e2cf80d1c758859ca1c14e3f8b3203ef180d165a8889fc702ca71237474459442550e528b24c5074ca316420ae5eee22c7d16abfc3858e630128108b19c677b133162e8dca32622c4320d04aa458025f74a0b8ad5427b879a159185ba671c2b120c160b6855de1b3f64d8ab543c27d501560882b49f02ab1118b7aa4554825513b90aa54507def415468a7f74062a7f16b43aa054e830776c68a9b065db680152e8e0a23da2a4122203ef0540263fb45b0a55427e5a31149085cb40b429010cdd4d9c51e21b398698a33c3e17ca5145a08ba8bb4289913eaf7cc511e2a027b20a22057568b2143e0bb42e8628761846474050d434627940a160766a7ef141d1270593a2801347a96404eaa140972489c902e29c6d137b06ba01b026d50f425ce44d8620eb4cb89ad845ca3e4134f09cde9a826881617d2ec4d022e06794899c4659f6c713308e24f83e263a25f5a6a44c026e746e28955428403df129685a4665e250d0c7ec7f449d81c172f58933c3f071611256892ef4b8249514c6e4ec48f63058c7b891a06d8ba0b121994b086f624013a47919446aa1436d7708c1433a7fbb116e0785e3d422be111a63b4456c237f00288aac4addb80114b8a6256ca2283174da00c44ec3295015089747896e0c111517125dac22013db0474c42aa144d9ba0850c2ab5782107a86e0c19020d50f97c2e4418c214317f082b04b2bf0f104e8a2798b2208a169bad9040ee32eea75881647ea3801101398a0c494200141855c683eaa14646b687cec2bec2ef0f858665c4281eeb0e5feec43d7e229a93787a884fdf7910f4b8a99e5401e90161168743d023059845879b46ea9b3c0f2e8f9c45221e352cc875ec3c4869a1ace07805177159c0eaa851ed1aa1d070d0c3f0839ae1f5e5c4072f846170cf0e508a224e241c7a19a0060838c03e0344b870f0abfd10d0e139aca37461c2636228d34384271da20c070052b4354a0daa85248b521b150c8115b835d01d777c006b0445aa7c00d5589b3a9301a8617fb879c34ce3ba0f29068ecb2bbff20d169a1d894e1a2a360cf7b834506e975268689cdfb42fa0d131c47caf81a2439d771a4344674f8d1b86888ec875680d109de3c7b81a015086e66432aa14a91f2864a02f3f0450c6e07c96ae818ac1379b3b0310e303622e060d8c2af58d0c1a18ea36921833326cd228305e69d40b6860b0db92c2c0c159bc9708e182a38439bfc305073589d50609ce99021d0c131d8ee81418253bd978f03002ae5d02505d5429803870b9705d2d71c16ef0e845e242d6625e64f8858d4cb3fd570b199a0ca7ca162f36d574582c5c6f1ab38058ace72a51b0b151d48669c16293b5a89b02c02be11c438555429ae48a0a8b864f77e414e60f24cdb029702543c3485274562576f0a3c8d943dae143335d0aacc285c7334387050b0ecf5a990a00b4388b3613550a771bac266a170311684b64406741509378ed6e1c2123436cdfb3c246470b7817848bceb5c45e0900b9f5137011550a82aa98225018198a4040f0ca8466d081b9b16a3fa103636f168fc206672bbf1a040c4ec61c4d0800c11bdf040f550a8e3ee41dba201472f838d4e5bd81a0700ca45ccba0d550a99d88018726f6885683006b37e528 (Nat.mul i 47)
def key (i : ℕ) := elem i  /ₙ  1073741824  %ₙ  131072
def cx (i : ℕ) := key i  %ₙ  512
def cy (i : ℕ) := key i  /ₙ  512
def lim (i : ℕ) := elem i  %ₙ  1073741824  *ₙ  3000000000000
def origin (u : ℕ) := (Nat.shiftRight 0x1df3bd778eeddd3b9770edddb3b5768ecdd93b0f5febbd6facf57eabd4fa8f4fe9bd2ba3f44e83cfb9df38e6bccb97f2ce53c9b9171fe39c678b713e1fc2f83f04e01bef7aef0dd9b9b706d9da5b2f61ebbd67aaf51e9ad21a1b3e66fcc595723636c4f863055f9bd3762e3db1b3b62abad5fa914be8c4fc9c7326564938ed1661fc217faf79df39e6fcd81a031b5f4b59572884c29010c9f93b46f8d298b2e456ca212e22e400758db1962e45489a11a2083b06a0b81401f02d04205c078070060000000000000000000 (11 *ₙ u)) %ₙ 2048
def jump (v i d : ℕ) := bif Nat.ble (i +ₙ d) 1919 && Nat.ble (key (i +ₙ d)) v then i +ₙ d else i
def search (b u : ℕ) :=
 let j:=jump (512 *ₙ u +ₙ b)
 j (j (j (j (j (j (origin u) 32) 16) 8) 4) 2) 1
def pairOK (b u i : ℕ) : Prop :=
 i +ₙ 1<1920∧cy i=u∧cy (i +ₙ 1)=u∧cx i≤b∧b<cx (i +ₙ 1)
instance {b u i : ℕ}:Decidable (pairOK b u i):=by unfold pairOK;infer_instance
def interpolate (b i : ℕ) :=
 ((cx (i +ₙ 1) -ₙ b) *ₙ lim i +ₙ (b -ₙ cx i) *ₙ lim (i +ₙ 1)) /ₙ (cx (i +ₙ 1) -ₙ cx i)
def estimate (b u r t : ℕ) :=
 let i:=search (b +ₙ r) (u +ₙ t)
 if pairOK (b +ₙ r) (u +ₙ t) i then interpolate (b +ₙ r) i else occI 144500 63000 b u r t 0
def dawn (l u : ℕ):= 6≤l∧18≤u ∨ 39≤l∧12≤u ∨ 35≤l∧13≤u ∨ 30≤l∧14≤u ∨ 60≤l∧3≤u ∨ 55≤l∧6≤u ∨ 48≤l∧9≤u ∨ 46≤l∧10≤u
instance {l u : ℕ}:Decidable (dawn l u):=by unfold dawn;infer_instance
def pointOK (i : ℕ) :=
 decide (0<cx i ∧ 0<cy i ∧ occI 144500 63000 (cx i) (cy i) 0 0 0 ≤ lim i)
private theorem grid₀ : check pointOK 640 = true := by decide +kernel
private theorem grid₁ : check (fun i => pointOK (i+640)) 640 = true := by decide +kernel
private theorem grid₂ : check (fun i => pointOK (i+1280)) 640 = true := by decide +kernel
private theorem chain_ok (f : ℕ → Bool)
   (g₀:check f 640=true)
   (g₁:check (fun i=>f (i+640)) 640=true)
   (g₂:check (fun i=>f (i+1280)) 640=true)
   {i:ℕ} (hi:i<1920) : f i=true := by
 by_cases h:i<640
 · exact checked g₀ h
 by_cases h':i<1280
 · have e := checked g₁ (show i-640<640 by omega)
   change f (i-640+640)=true at e
   rwa [Nat.sub_add_cancel (by omega)] at e
 have e := checked g₂ (show i-1280<640 by omega)
 change f (i-1280+1280)=true at e
 rwa [Nat.sub_add_cancel (by omega)] at e
theorem verified {i : ℕ} (hi : i<1920) :
  0<cx i ∧ 0<cy i ∧ occI 144500 63000 (cx i) (cy i) 0 0 0 ≤ lim i :=
 of_decide_eq_true (chain_ok pointOK grid₀ grid₁ grid₂ hi)
private theorem ordinate {l b h u M N:ℕ}
    (hl : 0<l) (hu : 0<u) (hb : l≤b) (hh : b<h)
    (hm : occI 144500 63000 l u 0 0 0 ≤ M)
    (hn : occI 144500 63000 h u 0 0 0 ≤ N) :
    occI 144500 63000 b u 0 0 0 ≤ ((h-b)*M+(b-l)*N)/(h-l) := by
 have he : 0<h-l := by omega
 have hd : (0:ℚ)<((h-l:ℕ):ℚ) := by exact_mod_cast he
 have hx : ((0:ℚ) ≤ ((h-b:ℕ):ℚ)/((h-l:ℕ):ℚ)) := div_nonneg (Nat.cast_nonneg _) hd.le
 have hy : ((0:ℚ) ≤ ((b-l:ℕ):ℚ)/((h-l:ℕ):ℚ)) := div_nonneg (Nat.cast_nonneg _) hd.le
 have hs : ((h-b:ℕ):ℚ)/((h-l:ℕ):ℚ) + ((b-l:ℕ):ℚ)/((h-l:ℕ):ℚ) = 1 := by
  rw [←add_div,div_eq_iff hd.ne',one_mul,←Nat.cast_add]
  exact congrArg Nat.cast (show (h-b)+(b-l)=h-l by omega)
 have hv : (b:ℚ)=((h-b:ℕ):ℚ)/((h-l:ℕ):ℚ)*l+((b-l:ℕ):ℚ)/((h-l:ℕ):ℚ)*h := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff hd.ne',
   Nat.cast_sub hh.le,Nat.cast_sub hb,Nat.cast_sub (hb.trans hh.le)]
  ring
 have hw := occupancy_blend hx hy hs hv 144500 63000 u 0 0 0 144500
 have hoc (v:ℕ) (hp:0<v) := occI_eq hp hu (show 0*v≤144500 by simp) (show 0*u≤63000 by simp) 0 0
 rw [←hoc b (hl.trans_le hb),←hoc l hl,←hoc h (by omega)] at hw
 have hc := hw.trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hx)
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hy))
 rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,le_div_iff₀ hd] at hc
 exact (Nat.le_div_iff_mul_le he).mpr (by exact_mod_cast hc)

theorem estimate_ok (b u r t : ℕ) :
    occI 144500 63000 b u r t 0 ≤ estimate b u r t := by
 unfold estimate
 dsimp only
 split
 · rename_i h
   obtain ⟨hi,ha,hc,hb,hh⟩:= h
   obtain ⟨h₁,h₂,h₃⟩:=verified (Nat.lt_of_succ_lt hi)
   obtain ⟨_,_,h₄⟩:=verified hi
   rw [ha] at h₂ h₃
   rw [hc] at h₄
   have hEq : occI 144500 63000 b u r t 0=occI 144500 63000 (b+r) (u+t) 0 0 0 := by
    simp only [occI,floorN,headI,Nat.add_zero,Nat.zero_mul,Nat.zero_le,if_pos,totalN]
   rw [hEq]
   exact ordinate h₁ h₂ hb hh h₃ h₄
 exact le_rfl

private theorem dawn_le {l u b v : ℕ} (h:coupledLight l u 0 0 0)
    (hb:l≤b) (hv:u≤v) : coupledLight b v 0 0 0 := by
 simp only [coupledLight,ite_self] at h ⊢
 have hb' := h.1.trans_le hb
 have hv' := h.2.1.trans_le hv
 refine ⟨hb',hv',lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) h.2.2⟩
 rw [occI_eq hb' hv' (by simp) (by simp),occI_eq h.1 h.2.1 (by simp) (by simp)]
 unfold occupancy roomAt
 refine Finset.sum_le_sum fun i _ => debit_order ?_ ?_
 · simpa using Nat.mul_le_mul_left (i+1) hb
 simpa using Nat.mul_le_mul_left (i+1) hv

theorem dawn_ok {b v : ℕ} (h : dawn b v) : coupledLight b v 0 0 0 := by
 rcases h with ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩ | ⟨hl,hu⟩
 · exact dawn_le (by decide +kernel : coupledLight 6 18 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 39 12 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 35 13 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 30 14 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 60 3 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 55 6 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 48 9 0 0 0) hl hu
 · exact dawn_le (by decide +kernel : coupledLight 46 10 0 0 0) hl hu
def natFourthP (k x : ℕ) :=
 Nat.add (Nat.mul 6 (Nat.pow x 5)) (Nat.mul (Nat.mul 10 (Nat.pow k 2)) (Nat.pow x 3))
def natFourthM (k x : ℕ) :=
 Nat.add (Nat.mul (Nat.mul 15 k) (Nat.pow x 4)) (Nat.mul (Nat.pow k 4) x)
def natFourth (z k n : ℕ) :=
 let x := Nat.add z k
 let y := Nat.sub x (Nat.mul (Nat.sub n (Nat.sub n (Nat.add (Nat.div z k) 1))) k)
 Nat.div (Nat.sub (Nat.add (natFourthP k x) (natFourthM k y))
  (Nat.add (natFourthM k x) (natFourthP k y))) (Nat.mul 30 k)
def insideB (a h k c z d f n t e : ℕ) :=
 let v := Nat.mul (Nat.mul 24 720) (Nat.pow h 2)
 let y := Nat.div (Nat.mul (natFourth z (Nat.add k (Nat.mul e c)) n) f)
   (Nat.mul v (Nat.add (Nat.mul c f) (Nat.mul e d)))
 Nat.ble (Nat.mul d (Nat.add a 1)) (Nat.add (Nat.mul d (Nat.mul e y))
  (Nat.mul (Nat.mul (Nat.mul (Nat.mul t c) e) (Nat.sub e 1)) f))

variable {a b c d e f h i j k l m n p q r s t u v z A B U κ ε L₀ price code shift:ℕ}

theorem raw_true (hk : 0<k) : natFourth z k n = powerI z k n 4 := by
 unfold powerI
 dsimp only
 rw [if_pos ⟨rfl,hk⟩]
 rfl

theorem inside_true (hk : 0<k) (hi : insideB a h k c z d f n t e = true) :
    insideI a h k c z d f n t e := by
 unfold insideB at hi
 dsimp only at hi
 rw [raw_true (show 0<Nat.add k (Nat.mul e c) from Nat.lt_add_right _ hk)] at hi
 exact Nat.le_of_ble_eq_true hi

def fastfourthPos(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def fastfourthNeg(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def fastthirdPos(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def fastthirdNeg(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def fastpowerI(z k n m:ℕ):=
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
  (fastfourthPos k x +ₙ fastfourthNeg k y -ₙ (fastfourthNeg k x +ₙ fastfourthPos k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
  (fastthirdPos k x +ₙ fastthirdNeg k y -ₙ (fastthirdNeg k x +ₙ fastthirdPos k y)) /ₙ (4 *ₙ k)
 else
  let g:=series (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
  g.1 -ₙ g.2
def fastnormI(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def fastgrossI(h z k n:ℕ):=fastpowerI z k n 4 /ₙ fastnormI h
def fastrawI(h z k f q n:ℕ):=
 fastpowerI z k n 4 *ₙ f /ₙ (fastnormI h *ₙ q)
def fastcenterI(h z k f q n:ℕ):=
 fastpowerI (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (fastnormI h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def fastpremI(h z k n:ℕ):=
 (z *ₙ fastpowerI z k n 3 -ₙ fastpowerI z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
def fastvRate(u:ℕ):=2 *ₙ u -ₙ 5
def fastReachhv(b u s:ℕ):=
 let v:=ReachvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def fastReachmv(b u s a w:ℕ):=
 let v:=ReachvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
def fastThinhv(b u s:ℕ):=
 let v:=ThinvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def fastThinmv(b u s a w:ℕ):=
 let v:=ThinvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
def fasthv(b u s:ℕ):=
 let v:=fastvRate u
 (120 *ₙ b *ₙ v +ₙ 18 *ₙ u *ₙ s -ₙ 220 *ₙ u *ₙ v) *ₙ v ^ₙ 2
def fastmv(b u s a w:ℕ):=
 let v:=fastvRate u
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ u *ₙ a +ₙ 6 *ₙ w *ₙ b) +ₙ 12 *ₙ u *ₙ w *ₙ s -ₙ 220 *ₙ u *ₙ w *ₙ v)
def fastportPay(A a κ d f B:ℕ):=(B -ₙ A -ₙ a -ₙ 2) *ₙ d /ₙ (κ *ₙ f)
def fastnear(n:ℕ):=
 let x:=2 ^ₙ ((n.log2 +ₙ 2) /ₙ 2)
 let y:=(x +ₙ n /ₙ x) /ₙ 2
 let z:=(y +ₙ n /ₙ y) /ₙ 2
 let u:=(z +ₙ n /ₙ z) /ₙ 2
 let v:=(u +ₙ n /ₙ u) /ₙ 2
 let w:=(v +ₙ n /ₙ v) /ₙ 2
 (w +ₙ n /ₙ w) /ₙ 2
def fastroot(n d:ℕ):=fastnear ((n -ₙ 1) /ₙ d) +ₙ 1
def fastgate(l h u n code i j:ℕ):Port:=
 let v:=if code=4 then 123 else fastvRate u
 let q:=code %ₙ 5
 let s:=if q=4 then 5920 else max ((if q=1 then 40 else if q=2 then 46 else 33) *ₙ v)
  (40 *ₙ ((if q=3 then h else l) -ₙ 1))
 let w:=if q=4 then s else max s (40 *ₙ (h -ₙ 1))
 let k:=if code=4 then fastThinmv h u w h u else fastmv h u w h u
 let y:=if code=4 then fastThinmv h u w 144503 63003 else fastmv h u w 144503 63003
 let f:=if code=4 then 6160000000 else if code<4 then 7729500000 else 117768 ^ₙ 2
 let curve:=if code=4 then 194000 else 117768
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let e:=fastroot (curve *ₙ y *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ k *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ k *ₙ f)) (f *ₙ (s *ₙ v *ₙ 6 *ₙ f))
 ⟨(if code=4 then 2 else if code<4 then 1 else 0),⟨l,h,s,w,e,i,j⟩⟩
def fastextgate(l h u n code i j:ℕ):Port:=
 if code=9 then
  let s:=6040
  let v:=127
  let k:=fastReachmv h u s h u
  let y:=fastReachmv h u s 144503 63003
  let f:=6112100000
  let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
  let e:=fastroot (190000 *ₙ y *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ k *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ k *ₙ f)) (f *ₙ (s *ₙ v *ₙ 6 *ₙ f))
  ⟨3,⟨l,h,s,s,e,i,j⟩⟩
 else fastgate l h u n code i j
def fastpayBudget(price:ℕ):=price *ₙ coupledBudget /ₙ 1000000
def fastpayVolume(l u a c d:ℕ):=(a *ₙ l +ₙ c *ₙ u -ₙ d) *ₙ 1000000000000
def fastbill(l h u n code:ℕ):=fastextgate l h u n (code %ₙ 10) (code /ₙ 10 %ₙ 512) (code /ₙ 5120)
def fastscanKind(z:ℕ):=
 let k:=z /ₙ 512 %ₙ 16
 if k<10 then k else z /ₙ 8192 %ₙ 2097152
def fastscanNext(z:ℕ):=if z /ₙ 512 %ₙ 16<10 then z /ₙ 8192 else z /ₙ 17179869184

def centerB (A h k c z d f κ n B : ℕ) :=
 let g:=k +ₙ c
 let q:=c *ₙ f +ₙ d
 let b:=fastcenterI h z g f q n
 let p:=fastpremI h z g n
 let t:=fastportPay A b κ d f B
 Nat.ble (A +ₙ b +ₙ 2) B && (Nat.ble p t || Nat.ble (p ^ₙ 2 *ₙ q) (4 *ₙ b *ₙ t *ₙ d))

def splitB (A h k c z d f κ n m l B:ℕ) :=
 let b:=fastrawI h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 let t:=fastportPay A b κ d f B
 Nat.blt 0 c && Nat.ble 2 m && Nat.ble (A +ₙ b +ₙ 2) B &&
  check (fun i=>insideB b h k c z d f n t (i +ₙ 2)) (m -ₙ 2) &&
  (Nat.blt l m || Nat.ble (d *ₙ (fastgrossI h z (k +ₙ c) n +ₙ 1)) (d *ₙ fastgrossI h z (k +ₙ m *ₙ c) n +ₙ t *ₙ c *ₙ (c *ₙ f +ₙ d) *ₙ m *ₙ (m -ₙ 1)))

def dueB (A h k c z d f κ n m B j:ℕ) :=
 Nat.blt 0 h && Nat.blt 0 k && Nat.blt 0 d && Nat.blt 0 f &&
  if j≤2 then centerB A h k c z d f κ n B
  else splitB A h k c z d f κ n (j -ₙ 2) m B

def slotB (K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
 (H : ℕ → ℕ → ℕ → ℕ) (v y x σ b u r t n m L₀ s f κ ε p q B j:ℕ) :=
 let k:=K b u s b u
 let c:=K b u s r t
 let z:=K b u s 144503 63003
 Nat.blt 0 b && Nat.blt 0 u && Nat.ble (33 *ₙ v) s && Nat.ble x (s +ₙ σ) && Nat.ble k κ &&
  Nat.blt 0 q && Nat.ble (144503 *ₙ 20 *ₙ q) (p *ₙ s) && Nat.ble (63003 *ₙ q) (p *ₙ v) &&
  Nat.ble (y *ₙ z *ₙ p *ₙ min (6 *ₙ (720 *ₙ n) +ₙ 3 *ₙ κ *ₙ f) (12 *ₙ (720 *ₙ n) +ₙ κ *ₙ f)) (ε ^ₙ 2 *ₙ f *ₙ (q *ₙ 6 *ₙ f)) &&
  dueB (estimate b u r t) (H b u s) k c (z +ₙ ε) (720 *ₙ n) f κ
    (depthBound 144500 r 0 L₀) m B j

def windowB (K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
 (H : ℕ → ℕ → ℕ → ℕ) (v y:ℕ) (x:ℕ→ℕ) (σ : ℕ) (D : Window) (u r t n f B:ℕ):=
 let κ:=max (K D.lo u D.left D.lo u) (K D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let p:=max (144503 *ₙ 20 *ₙ v) (63003 *ₙ s)
 let q:=s *ₙ v
 Nat.ble D.hi 292 && Nat.blt 0 D.eps &&
  slotB K H v y (x D.lo) σ D.lo u r t n D.hi D.lo D.left f κ D.eps p q B D.first &&
  slotB K H v y (x D.hi) σ D.hi u r t n D.hi D.lo D.right f κ D.eps p q B D.last

def grantB(P:Port)(u r t n B:ℕ) :=
 let D:=P.win
 if P.kind=3 then decide (dawn D.lo u) &&
  windowB fastReachmv fastReachhv (ReachvRate u) 190000 (fun _=>6040) 0 D u r t n 6112100000 B
 else if P.kind=0 then windowB fastmv fasthv (fastvRate u) 117768 (fun b=>40 *ₙ b) 40 D u r t n (117768 ^ₙ 2) B
 else decide (dawn D.lo u) &&
  if P.kind=1 then windowB fastmv fasthv (fastvRate u) 117768 (fun b=>40 *ₙ b) 40 D u r t n 7729500000 B
  else Nat.ble u 102 && windowB fastThinmv fastThinhv (ThinvRate u) 194000 (fun _=>5920) 0 D u r t n 6160000000 B

def weighB(l h u r t price a c d code:ℕ) :=
 let n:=fastpayVolume l u a c d
 Nat.ble 3 u && Nat.blt 0 n && Nat.ble price 1000000 &&
  grantB (fastbill l h u n code) u r t n (fastpayBudget price)

def testB(U r t price p q u l h shift z:ℕ) :=
 decide (shift=3→U<u) &&
 decide (shift %ₙ 3<1→exempt U p q u l h 1) &&
 decide (shift %ₙ 3<2→exempt U p q u l h 2) &&
 (if shift=3 then true else weighB l h u r t price p q (q *ₙ (shift %ₙ 3)) z)
private theorem check_ok {f g:ℕ→Bool} (hc : check f n=true)
 (hg : ∀i, f i=true → g i=true) : check g n=true := by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [check,Bool.and_eq_true] at hc ⊢
  exact ⟨hg n hc.1,ih hc.2⟩

private theorem up_pay {A' : ℕ} (ha:A≤A') :
    portPay A' b κ d f B ≤ portPay A b κ d f B :=
 Nat.div_le_div_right (Nat.mul_le_mul_right _
   (Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_left ha _) _) _))

theorem due_ok {A' : ℕ} (ha:A≤A')
    (hp : dueB A' h k c z d f κ n m B j=true) :
    portValidI 0 A h k c z d f κ n m B j := by
 simp only [dueB,Bool.and_eq_true,Nat.blt_eq,and_assoc] at hp
 obtain ⟨hh,hk,hd,hf,hq⟩ := hp
 refine ⟨hh,hk,hd,hf,?_⟩
 rw [if_neg (by decide:¬(0:ℕ)=2),if_pos rfl,portEndpointI]
 split at hq
 · rename_i hj
   rw [if_pos hj]
   simp only [centerB,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hq
   obtain ⟨hb,hp⟩:= hq
   refine ⟨Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _) hb,?_⟩
   rcases hp with ht|ht
   · exact Or.inl (Nat.le_trans ht (up_pay ha))
   exact Or.inr (Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (up_pay ha))))
 rename_i hj
 rw [if_neg hj]
 simp only [splitB,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,and_assoc] at hq
 obtain ⟨hc,hm,hb,hi,ho⟩:=hq
 refine ⟨hc,hm,Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ha _) _) hb,
  check_ok hi ?_,?_⟩
 · intro i h
   apply decide_eq_true
   apply le_trans (inside_true hk h)
   exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (up_pay ha))))) _
 intro hs
 apply le_trans (ho.resolve_left (not_lt.mpr hs))
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (up_pay ha))))) _


variable {D:Window}
theorem small_ok
    (hw:windowB mv hv (vRate u) 117768 (fun b=>40*b) 40 D u r t n f B=true) :
    portSmallWindowI 0 D u r t n f B := by
 simp only [windowB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at hw
 obtain ⟨hh,he,h₁,h₂⟩:=hw
 simp only [slotB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at h₁ h₂
 refine ⟨hh,he,?_,?_⟩
 · obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₁
   exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩
 obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₂
 exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩

theorem reach_ok
    (hw:windowB Reachmv Reachhv (ReachvRate u) 190000 (fun _=>6040) 0 D u r t n f B=true) :
    portReachWindowI 0 D u r t n f B := by
 simp only [windowB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at hw
 obtain ⟨hh,he,h₁,h₂⟩:=hw
 simp only [slotB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at h₁ h₂
 refine ⟨hh,he,?_,?_⟩
 · obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₁
   exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩
 obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₂
 exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩

theorem thin_ok
    (hw:windowB Thinmv Thinhv (ThinvRate u) 194000 (fun _=>5920) 0 D u r t n f B=true) :
    portThinWindowI 0 D u r t n f B := by
 simp only [windowB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at hw
 obtain ⟨hh,he,h₁,h₂⟩:=hw
 simp only [slotB,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,and_assoc] at h₁ h₂
 refine ⟨hh,he,?_,?_⟩
 · obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₁
   exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩
 obtain ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,hv⟩:=h₂
 exact ⟨h₀,hb,hc,hd,hk,hq,hx,hy,hz,due_ok (estimate_ok ..) hv⟩

theorem grant_ok {P:Port} (hc:grantB P u r t n B=true) : P.extValid0 u r t n B := by
 unfold grantB at hc
 dsimp only at hc
 unfold Port.extValid0
 split at hc
 · rename_i h;rw[if_pos h]
   rw[Bool.and_eq_true,decide_eq_true_eq] at hc
   exact ⟨dawn_ok hc.1,reach_ok hc.2⟩
 rename_i h₀
 rw[if_neg h₀,Port.valid]
 split at hc
 · rename_i h;rw[if_pos h];exact small_ok hc
 rename_i h₁
 rw[if_neg h₁]
 rw[Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain ⟨hl,hp⟩:=hc
 refine ⟨dawn_ok hl,?_⟩
 split at hp
 · rename_i h;rw[if_pos h];exact small_ok hp
 rename_i h
 rw[if_neg h]
 rw[Bool.and_eq_true,Nat.ble_eq] at hp
 exact ⟨hp.1,thin_ok hp.2⟩

theorem weigh_ok (hc:weighB l h u r t price a c d code=true):Pay 0 l h u r t price a c d code:=by
 simp only [weighB,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,and_assoc] at hc
 obtain ⟨hu,hn,hp,hc⟩:=hc
 refine ⟨hu,hn,hp,?_⟩
 rw [if_pos rfl]
 exact grant_ok hc

theorem test_ok (hc:testB U r t price p q u l h shift z=true):Phase U r t price p q u l h shift z:=by
 simp only [testB,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hc
 refine ⟨hc.1,hc.2.1,hc.2.2.1,fun h=>weigh_ok ?_⟩
 exact (if_neg h).symm.trans hc.2.2.2

def rowCheck(A U r t price p q u:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  testB U r t price p q u l (z %ₙ 512) (z /ₙ 512 %ₙ 4) (fastscanKind (z /ₙ 4)) &&
   (decide (A≤z %ₙ 512) || rowCheck A U r t price p q u i (z %ₙ 512 +ₙ 1) (fastscanNext (z /ₙ 4)))

theorem row_ok (hc:rowCheck A U r t price p q u i l z=true):
 phaseScan A U r t price p q u i l z=true:=by
 induction i generalizing l z with
 | zero=>contradiction
 | succ i ih=>
  rw[rowCheck,Bool.and_eq_true,Bool.or_eq_true] at hc
  rw[phaseScan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨test_ok hc.1,hc.2.imp_right (fun h=>ih h)⟩

def tableCheck(A U r t price p q:ℕ):ℕ→ List ℕ→Bool
 | i,[]=>decide (min (min (U+2) 128) (3*A)< i)
 | i,z::xs=>
  rowCheck (min A 292) U r t price p q i 292 ((i+2)/3) z &&
  tableCheck A U r t price p q (i+1) xs

theorem correct {zs:List ℕ} (hc:tableCheck A U r t price p q l zs=true):
    StripAll A U r t price p q l zs:=by
 unfold StripAll
 induction zs generalizing l with
 | nil=>exact hc
 | cons z xs ih=>
  rw[tableCheck,Bool.and_eq_true] at hc
  rw[across,Bool.and_eq_true]
  exact ⟨row_ok hc.1,ih hc.2⟩

def line(h u r t price p q d:ℕ):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | i+1,l,z=>
  weighB l (z %ₙ 512) u r t price p q d (fastscanKind z) &&
   (decide (h≤z %ₙ 512) || line h u r t price p q d i (z %ₙ 512 +ₙ 1) (fastscanNext z))

private theorem line_ok (hc:line h u r t price p q d i l z=true):
 scan 0 h u r t price p q d i l z=true:=by
 induction i generalizing l z with
 | zero=>contradiction
 | succ i ih=>
  rw[line,Bool.and_eq_true,Bool.or_eq_true] at hc
  rw[scan,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  exact ⟨weigh_ok hc.1,hc.2.imp_right (fun h=>ih h)⟩

def lineTest(l h u r t price p q z : ℕ) := line h u r t price p q 0 292 l z

theorem lineTest_ok (hc:lineTest l h u r t price p q z=true):
    Range 0 l h u r t price p q 0 z := line_ok hc

end Chord
end


end Aster71.Contact.Entry.Auto
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests
open JointSeed.Ordinary
open scoped Pointwise

namespace Auto
variable {b A U r t u l price p q j A' U' r' t' l' price' p' q' : ℕ}
  {zs : List ℕ}

def shortLo (u : ℕ) := if u < 6 then 48 else 41

def shortAcross (A U r t price p q : ℕ) : ℕ → List ℕ → Bool
  | i, [] => decide (min U 14 < i)
  | i, z::xs =>
      (decide (A < shortLo i) || Chord.lineTest (shortLo i) A i r t price p q z) &&
      shortAcross A U r t price p q (i+1) xs

def ShortAll (A U r t price p q : ℕ) (zs : List ℕ) : Prop :=
  shortAcross A U r t price p q 3 zs = true

instance : Decidable (ShortAll A U r t price p q zs) := by
  unfold ShortAll;infer_instance

theorem short_at (h : shortAcross A U r t price p q l zs = true)
    (hA : shortLo u ≤ A) (hl : l ≤ u) (hu : u ≤ min U 14) :
    ∃ z, Range 0 (shortLo u) A u r t price p q 0 z := by
  induction zs generalizing l with
  | nil =>
    rw [shortAcross,decide_eq_true_eq] at h
    exact False.elim ((not_le.mpr h) (hl.trans hu))
  | cons z xs ih =>
    rw [shortAcross,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases hl.eq_or_lt with he|he
    · subst u;exact ⟨z,Chord.lineTest_ok (h.1.resolve_left (not_lt.mpr hA))⟩
    exact ih h.2 he

def backs (A U r t price p q A' U' r' t' price' p' q' : ℕ) : Prop :=
  A ≤ A' ∧ U ≤ U' ∧ r' ≤ r ∧ t' ≤ t ∧ price' ≤ price ∧
    (p' ≤ p ∧ 41*p'+14*q' ≤ 41*p+14*q ∨
      q' ≤ q ∧ p'*A+q'*3 ≤ p*A+q*3)

instance : Decidable (backs A U r t price p q A' U' r' t' price' p' q') := by
  unfold backs;infer_instance

def ShortLicense (A U r t price p q : ℕ) : Prop :=
  ∃ A' U' r' t' price' p' q' zs, ShortAll A' U' r' t' price' p' q' zs ∧
    backs A U r t price p q A' U' r' t' price' p' q'

theorem ShortAll.license (hc : ShortAll A' U' r' t' price' p' q' zs)
    (hs : backs A U r t price p q A' U' r' t' price' p' q') :
    ShortLicense A U r t price p q :=
  ⟨_,_,_,_,_,_,_,_,hc,hs⟩

local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {D : Form k} {f : Family} {T : Finset K}
  {R : MvPolynomial Coord E} {σ : ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable {g : MidConcrete k f (fieldJet E ρ f)}

theorem ShortLicense.deny (hc : ShortLicense A U r t price p q)
    (w : Bundle (k:=k) (E:=E) g D σ) (ready : ReadyFactor k f jets R b u T)
    (hb : b ≤ A) (hu : u ≤ U) (hl : 48 ≤ b ∨ 41 ≤ b ∧ 6 ≤ u)
    (hlo : 3 ≤ u) (hhi : u < 15)
    (hr : r ≤ D.totalDegree) (ht : t ≤ Raw.index D)
    (hD : ∀ x ∈ T, eval (jets x) (toE D) ≠ 0)
    (hz : σ*1000000 ≤ (↑(1000000-price:ℕ))*midLongSum)
    (hn : (p*b+q*u)*1000000000000 < T.card) : False := by
  obtain ⟨A',U',r',t',price',p',q',zs,hs,ha,hu',hr',ht',hx,hcmp⟩ := hc
  have h₁ : shortLo u ≤ b := by unfold shortLo;split <;> omega
  obtain ⟨z,hc⟩ := short_at (show shortAcross A' U' r' t' price' p' q' 3 zs = true from hs)
    (h₁.trans (hb.trans ha)) hlo (le_min (hu.trans hu') (by omega))
  have he : p'*b + q'*u ≤ p*b + q*u := by
    rcases hcmp with ⟨hp,h⟩|⟨hq,h⟩
    · rcases le_total q' q with hq|hq
      · exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hq)
      have h₂ : 41 ≤ b := by omega
      have h₃ : u ≤ 14 := by omega
      nlinarith only [h,hp,hq,h₂,h₃]
    rcases le_total p' p with hp|hp
    · exact Nat.add_le_add (Nat.mul_le_mul_right _ hp) (Nat.mul_le_mul_right _ hq)
    nlinarith only [h,hp,hq,hb,hlo]
  have hz' : σ*1000000 ≤ (↑(1000000-price':ℕ))*midLongSum :=
    hz.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le_sub_left hx 1000000))
      ((Nat.cast_nonneg _).trans coupledBudget_lt.le))
  exact hc.deny w ready h₁ (hb.trans ha) (hr'.trans hr) (ht'.trans ht) hD hz'
    (by simpa using lt_of_le_of_lt (Nat.mul_le_mul_right 1000000000000 he) hn)

end Auto
end Aster71.Contact.Entry
end
