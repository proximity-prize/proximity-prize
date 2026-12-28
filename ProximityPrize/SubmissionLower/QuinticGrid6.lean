import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan6 : Page := ⟨88021,28892,510000,7,7,37760596,1038,46438,2910,40,3,372,305,17605⟩
private theorem pq6_0 : plan6.DiagAudit 0 21320 204068028292060616652965565 :=
  Page.packT101_ok 820 [
    [(820,0x76db6db608924924924924844208205041125125228a4e5fba4)],
    [(1450,0xedb6db6d8141041041040a04924924845028928a44b2e47b9f),(1640,0x3b6db6db044940924924904924925025044a2522594e47b9f)],
    [(1450,0x3b6db6db608924924924844208140a05108a0c24516e33b9a),(2460,0xedb6db6c0a08208208124208205044228228a28b2e2fb9a)],
    [(1450,0xedb6db6c4a0504102812812422422422512514524e17b94),(3280,0x3b6db6db22490892484084492484494114186516e17b94)],
    [(1450,0x3b6db6db208844921108208125024928241148a4dfbb8e),(4100,0xedb6db624940a04920a05024a04a08944a4516dfbb8e)],
    [(1450,0xedb6db6c492494092492110820504114122594ddbb87),(4920,0x3b6db6d8a0820882110884104104494512924ddbb87)],
    [(1450,0x3b6db6db205041028140921121108941228a4dbbb80),(5740,0xedb6db608908904924224844224a24a4522db7b80)],
    [(1450,0xedb6db641044224208140924844a08948a4d97b78),(6560,0x3b6db6d8924904a04924924924a0912922d93b78)],
    [(1450,0x3b6db6d8844924844840a0492494494586d6fb6f),(7380,0xedb6db124904a05025024924a09128b2d6bb6f)],
    [(1450,0xedb6db60892492492104092812894522d3fb65),(8200,0x3b6db6c4904a08140940924a08a28a4d3fb65)],
    [(1450,0x3b6db6d8924924924840a0494112914d0fb5a),(9020,0xedb6db024a05040940924a0832524d0bb59)],
    [(1450,0xedb6db044924924908128125048a4cd7b4d),(9840,0x3b6db6c1140940928124925128b2cd3b4d)],
    [(1450,0x3b6db6c4224924220940844a0916c9bb3f),(10660,0x1db6db04492492492422494896c97b3f)],
    [(1450,0x1db6db20884420812422112522c53b30),(11480,0x76db648221121041041128a4c4fb2f)],
    [(1450,0x76db6c4940a04908204944a2c03b1e),(12300,0x1db6d9124a0502492492914bffb1d)],
    [(1450,0x1db6db221124204921044a4babb09),(13120,0x76db648208841040a08a4ba7b09)],
    [(1450,0x76db6c8928044204844a2b43af2),(13940,0x1db6d894484484104186b3faf1)],
    [(1450,0x1db6db124a0110492114acfad7),(14760,0x76db62822420814114ac7ad6)],
    [(1450,0x3b6db608924145f7a20a2a43ab7),(14133,0x1db6d912814092494a3bab6)],
    [(1450,0x1db6db1281242011099fa92),(13313,0xedb660a0814094997a90)],
    [(1450,0xedb6c5024824848dfa64),(12493,0x3b6d9128124228d3a63)],
    [(1450,0x3b6db6d88240265b9cb),(11673,0xedb644924907e3a2c)],
    [(1995,0x1db6db6c08041b943),(10853,0xed8a40906b79e6)],
    [(2600,0x3b6db6c107887),(10033,0xe450453798b)],
    [(9213,0x71231f90f)],
    [(8393,0x851)]] (by decide +kernel)
private theorem pq6_1 : plan6.DiagAudit 21320 22622 0 :=
  Page.packT101_ok 1302 [
    [(7573,0x1)]] (by decide +kernel)
theorem audit6 : plan6.Audit 0 plan6.stop 204068028292060616652965565 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq6_0 pq6_1) (by decide +kernel)

def plan10 : Page := ⟨88021,28892,500000,11,11,37748996,1038,46438,2910,40,6,742,609,17605⟩
private theorem pq10_0 : plan10.DiagAudit 0 20900 254892518265155998977873366 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db6db124a04220921129169c6e63bb0)],
    [(1750,0x76db608844204840a0916a28e43baa),(2200,0x76db641108113e882822526a38e3fba9)],
    [(1750,0x1db6d8a04924124845169c6e1bba2),(3300,0x1db6d91248eae4844228a4e2ae1bba2)],
    [(1750,0x3b6db12882490492514db8df3b9a),(4400,0x76db1248bde812484834db8defb9a)],
    [(1750,0xedb641108108124a49c6dc3b91),(5500,0xedb64488be502484514dc8dbfb90)],
    [(1750,0x1db6d820812412494d46d8bb86),(6600,0x3b6d9054e4921108969c8d87b85)],
    [(1750,0x76db12812410822d3ad4fb79),(7700,0x76db016e5041024a463ad4bb79)],
    [(1750,0x1db644220840229b8d07b6b),(8800,0x3b6c904490504d48cffb6a)],
    [(1750,0x3b6d912412090d38cb3b5a),(9900,0xedb20884102d46cabb5a)],
    [(1750,0x76d91080463ba0928c53b47),(11000,0x1db645024848c8c4bb46)],
    [(1750,0x1db6c490412136bdfb2f),(12100,0x76cc9249252abd7b2e)],
    [(1750,0x76d9040120a6b57b13),(13200,0x1db14412526b4bb12)],
    [(1750,0xedb204950e494ab3af1),(14300,0x3b64492118aa7aef)],
    [(1750,0x1db6049297c229ebac6),(14593,0xed8a20969dbac4)],
    [(1750,0x76d88250f928f7a91),(13493,0x3b144128dfa8f)],
    [(1750,0x3b620007bfa4d),(12393,0x76c8827a3a4a)],
    [(1750,0x76d8896e417978),(11293,0x1d9026079f0)],
    [(2600,0x76c09f8b0),(10193,0xe03cb973)],
    [(9093,0x205f8b6)]] (by decide +kernel)
private theorem pq10_1 : plan10.DiagAudit 20900 22622 0 :=
  Page.packT101_ok 1722 [
    [(7993,0x1)]] (by decide +kernel)
theorem audit10 : plan10.Audit 0 plan10.stop 254892518265155998977873366 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq10_0 pq10_1) (by decide +kernel)

def plan15 : Page := ⟨88021,28892,370000,16,16,37734496,1038,46438,2910,55,12,779,640,17605⟩
private theorem pq15_0 : plan15.DiagAudit 0 18040 140145929148183583857991680 :=
  Page.packT101_ok 820 [
    [(820,0x3b6c102004e2f3ecd7b71)],
    [(1450,0x3b640925dc846ae3eca3b68),(1640,0x1db640112e5739322ddec97b67)],
    [(1450,0x76d890010dad1ec6bb5d),(2460,0x76c811dfc02e2cbec5fb5c)],
    [(1450,0x76c8904d7925abeec2fb52),(3280,0x76c80c9e46392dab7ec1fb51)],
    [(1450,0x1db1200092a9ebebb45),(4100,0x76d88a0e3cb90daa2ebdbb44)],
    [(1450,0x3b6c8000bab9fb37),(4920,0xed9074e32790628beb8fb35)],
    [(1450,0x1db3008bf2127aeb4fb27),(5740,0x1db043e273909271eb3bb26)],
    [(1450,0x76c48eee028af3b16),(6560,0x1db00de1af905255eadfb14)],
    [(1450,0x76c4123fc16a8fb03),(7380,0xed81af249aa77b00)],
    [(1450,0x1db00004a1faed),(8200,0x3b66028a07aea)],
    [(1450,0xed88bfe0c8f69a7ad4),(9020,0x76640898bad2)],
    [(1450,0x3b100b27491fab9),(9840,0x76c8068ffab6)],
    [(1450,0x1db117bc1a8e883a9a),(10660,0xecc8285fa96)],
    [(1450,0x3b123eb976e7d7a76),(11480,0x1d9107afa72)],
    [(1450,0x7606fc13fe717a4e),(12300,0x1d9906eba4a)],
    [(1450,0x76c1cb8ffe63ba20),(13120,0x1d98e9e607a1b)],
    [(1450,0x1d88b7e53f9eb),(13940,0x7605039e5)],
    [(1450,0x3b062e41b9ae),(14760,0x7643d79a6)],
    [(1450,0x76c2c7966),(14133,0xec27395d)],
    [(1450,0xec12b910),(13313,0x1c0c3905)],
    [(1450,0x3b0a7),(12493,0x709a)],
    [(1450,0x7000),(11673,0x7013)]] (by decide +kernel)
private theorem pq15_1 : plan15.DiagAudit 18040 22622 0 :=
  Page.packT101_ok 4582 [
    [(10853,0x7000)]] (by decide +kernel)
theorem audit15 : plan15.Audit 0 plan15.stop 140145929148183583857991680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq15_0 pq15_1) (by decide +kernel)

def plan26 : Page := ⟨88021,28892,350625,45,48,37641696,1038,46438,2910,101,24,943,1749,7792⟩
private theorem pq26_0 : plan26.DiagAudit 0 14400 244248011051647485280334400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6207ef06cb9ab37b28)],
    [(1800,0x3b60287902e59794a6bb01),(3600,0x7621bf8d4e4efaaa3fafd)],
    [(1800,0x76c44ef211cbbf2973ad0),(5400,0xed83271abca87893bacb)],
    [(1800,0x1d8897e44398de83ba91),(7200,0x3b60adc70747f3a8a)],
    [(1800,0x3b004e23b91ae6aba3f),(9000,0x1d90f1e64ba35)],
    [(10800,0x76441f9c3)],
    [(12600,0x1c10b924)],
    [(14400,0x832)]] (by decide +kernel)
private theorem pq26_1 : plan26.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq26_2 : plan26.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq26_3 : plan26.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit26 : plan26.Audit 0 plan26.stop 244248011051647485280334400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq26_0 pq26_1) (Page.DiagAudit.append pq26_2 pq26_3)) (by decide +kernel)

def plan31 : Page := ⟨88021,28892,413750,65,66,37589496,1038,46438,2910,120,24,737,1671,6366⟩
private theorem pq31_0 : plan31.DiagAudit 0 12600 332278620749677139120438400 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c081efc18fe777a8b43b1e)],
    [(1800,0x76d889ae3af93ee64f86a77af5),(3600,0x1db10cfc113e5af98a47af1)],
    [(1800,0x76c441f04eb80977ac1),(5400,0x76c1238a7e4238893fabb)],
    [(1800,0x3b6c1978cbe4d399fe837a7e),(7200,0x1db020e233927efa77)],
    [(9000,0x3b6024b90de63ba1c)],
    [(10800,0x7623f79a2)],
    [(12600,0x1c0b78f5)]] (by decide +kernel)
private theorem pq31_1 : plan31.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq31_2 : plan31.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq31_3 : plan31.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit31 : plan31.Audit 0 plan31.stop 332278620749677139120438400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq31_0 pq31_1) (Page.DiagAudit.append pq31_2 pq31_3)) (by decide +kernel)

def plan33 : Page := ⟨88021,28892,428750,69,70,37577896,1038,46438,2910,125,24,671,1561,6214⟩
private theorem pq33_0 : plan33.DiagAudit 0 12600 345972854795661157943764800 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d800407832bc24b33b19)],
    [(1800,0xed8814bc145e65f94a67aef),(3600,0xed8873e317919e5bfa8a37aea)],
    [(1800,0x1db0119c72727dccd72967aba),(5400,0x76c14b8aee433a492bab4)],
    [(1800,0x3b601b38cfe4d799de823a76),(7200,0x1db027e247827d7a6e)],
    [(9000,0x3b60233904e61fa12)],
    [(10800,0x7623d3995)],
    [(12600,0x20878e5)]] (by decide +kernel)
private theorem pq33_1 : plan33.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq33_2 : plan33.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq33_3 : plan33.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit33 : plan33.Audit 0 plan33.stop 345972854795661157943764800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq33_0 pq33_1) (Page.DiagAudit.append pq33_2 pq33_3)) (by decide +kernel)

def plan44 : Page := ⟨88021,28892,464231,81,90,49018430,1038,46438,2910,139,24,746,1881,5732⟩
private theorem pq44_0 : plan44.DiagAudit 0 12500 342954476311661866360538400 :=
  Page.packT101_ok 2500 [
    [(2100,0xedb10083f2a5c02a3fae0),(2500,0xedb03be06af249c26a13adb)],
    [(2100,0x3b6006a7255cc1708e7a97),(5000,0x76c0f7897e3df948aba90)],
    [(2100,0x76c0af88ee3cf95ae713a31),(7500,0xed8906bfa28)],
    [(10000,0x3b64407992)],
    [(12500,0x70a9)]] (by decide +kernel)
private theorem pq44_1 : plan44.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq44_2 : plan44.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq44_3 : plan44.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit44 : plan44.Audit 0 plan44.stop 342954476311661866360538400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq44_0 pq44_1) (Page.DiagAudit.append pq44_2 pq44_3)) (by decide +kernel)

def plan48 : Page := ⟨75000,24618,451597,3,3,39414844,1038,46438,2910,26,3,293,241,15001⟩
private theorem pq48_0 : plan48.DiagAudit 0 18600 104998068005443241514959280 :=
  Page.packT101_ok 620 [
    [(620,0xedb6d8860925024924221041125148a4934ebbbbd)],
    [(1240,0x3b6db208221108840928124941228b29a4eafbbb)],
    [(1200,0x76db624924a04924844208224a2c345a6ea3bb8),(1860,0xedb6c8221121104844208925148a65a4e9fbb8)],
    [(1200,0xedb6c0a0884420812492492892c96996e93bb5),(2480,0x1db6d9124a0492102492494494914d26e93bb5)],
    [(1200,0x1db6d822492812110820504184532934e83bb2),(2400,0x3b6db208208204221028224a28b4926e83bb2),(3100,0x76db128208844221028224a28b4926e83bb2)],
    [(1200,0x3b6db128141040924924224a28a4cb6e73bae),(2400,0x76db60892490492492112512924624e6fbae),(3720,0xedb62822492492492112512924624e6fbae)],
    [(1200,0x76db64112484422092502506194d26e5fbaa),(2400,0xedb6c8a04a0102502492830924936e5fbaa),(4340,0x3b6c112814102502492830924936e5fbaa)],
    [(1200,0xedb6c4924a04921105028928b2d26e4bba6),(2400,0x1db6c814421b5d10820502894524936e4bba6),(4960,0x76d892822110820502894524936e4bba6)],
    [(1200,0x1db6d8941040a04921108929165a6e37ba2),(2400,0x76db14422090890822120c349a4e33ba2),(5580,0xedb14112490890822120c349a4e33ba2)],
    [(1200,0x3b6d8944224204a363d124929165a6e1fb9d),(2400,0xedb60892092492422494522d36e1fb9d),(6200,0x1db64112492492422494522d36e1fb9d)],
    [(1200,0xedb608844921040924944a4cb6e07b98),(2400,0x1db6c4920928124908a0922d34e03b98),(6820,0x3b6d9124928124908a0922d34e03b98)],
    [(1200,0x1db6c8848121108124944a4936debb92),(7440,0x3b6d8920940924924944b29b4de7b92)],
    [(1200,0x3b6db124924908204928a45b4dcbb8c),(8060,0xedb620940940921208a4944dc7b8b)],
    [(1200,0x76db62492492102492894cb6dabb85),(8680,0xedb603dd125024921128965b6da7b84)],
    [(1200,0x1db6c8924921024924a4934d83b7d),(9300,0x3b6d910892492110914938d83b7c)],
    [(1200,0x3b6d904484412484496536d5bb74),(9920,0x76db241108840a08965a6d57b74)],
    [(1200,0x76db128208121040a45a6d2bb6a),(10540,0x1db644940940225065b4d27b6a)],
    [(1200,0x1db644924904924945a6cf7b5f),(11160,0x3b6c4a0890820512d26cf3b5f)],
    [(1200,0x3b6d8a08201104948b6cbbb52),(11780,0x76db144924908929a6cb7b52)],
    [(1200,0x76db208904920a0996c77b44),(12400,0x1db64492490892928c73b43)],
    [(1200,0x1db628908120944b4c27b33),(12219,0x3b6c504492104536c23b32)],
    [(1200,0x3b6d8a0810810924bcbb1f),(11599,0xed9141024928a6bc7b1f)],
    [(1200,0xedb224204824b2b5fb08),(10979,0x1db62510812524b57b07)],
    [(1200,0x1db68490402094aa3add),(10359,0x76c5140908a4ad3aea)],
    [(1200,0x76db6c480000843a54),(9739,0xedb22492114a33ac7)],
    [(1825,0x76db62848700ac72793a2b),(9119,0x76649242296ba9b)],
    [(2600,0x76c080019ee793a2c),(8499,0x4a081286ba62)],
    [(2600,0x3b6db051),(7879,0x1449070fa14)],
    [(7259,0x59051b9a3)],
    [(6639,0x161eb8eb)]] (by decide +kernel)
private theorem pq48_1 : plan48.DiagAudit 18600 19275 0 :=
  Page.packT101_ok 675 [
    [(6019,0x1)]] (by decide +kernel)
theorem audit48 : plan48.Audit 0 plan48.stop 104998068005443241514959280 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq48_0 pq48_1) (by decide +kernel)

def plan54 : Page := ⟨75000,24618,430295,9,9,39397444,1038,46438,2910,34,6,592,486,15001⟩
private theorem pq54_0 : plan54.DiagAudit 0 18040 101645580901429135572729264 :=
  Page.packT101_ok 820 [
    [(820,0xedb60502897740924b31c8e1fba7)],
    [(1450,0x3b6d8921104205231c8dffba1),(1640,0x1db628843d3a0812928997f8dfbba0)],
    [(1450,0x3b6c9040904921a51b4feddfb9a),(2460,0xedb12402484124ddaddbb9a)],
    [(1450,0xedb221040124a2dd8db7b93),(3280,0xedb241e790484496abadb3b93)],
    [(1450,0xedb224204824a6db36ed8fb8b),(4100,0x1db62440f24921169dad87b8a)],
    [(1450,0x1db628908a5f4092dcad5fb82),(4920,0x1db64157924841251b25ed5bb81)],
    [(1450,0x3b6c820893740229cad2bb78),(5740,0x76d811f28904a115ad23b77)],
    [(1450,0xedb14090102cdacefb6c),(6560,0x1db644924849d8ce7b6c)],
    [(1450,0x1db608820909bacabb5f),(7380,0x1db625024931aeeeca7b5f)],
    [(1450,0x1db644223bc921bac63b51),(8200,0x3b6c8a0422dad7ec5bb50)],
    [(1450,0x76d904004138c0bb40),(9020,0x1db144828cac03b3f)],
    [(1450,0x1db12402128babb2d),(9840,0x3b244908bab9fb2b)],
    [(1450,0x1db22486f2428b3bb16),(10660,0x76488251ab2fb15)],
    [(1450,0x3b62482dbd14ab7afc),(11480,0xec9104a8aabafa)],
    [(1450,0xed890014a1fadc),(12300,0x1d9920a6a0fada)],
    [(1450,0x1db1001096bab7),(12319,0x3b34024957ab4)],
    [(1450,0x1db2139c02897a89),(11499,0x76449087ba87)],
    [(1450,0x3b620177e78fa51),(10679,0x1d08076fa4e)],
    [(1450,0x76c17b8d4e5379ca),(9859,0x1cd10ae61fa06)],
    [(2175,0x1db063e39f96f),(9039,0xe046b9a8)],
    [(2600,0x3b040),(8219,0x220b926)],
    [(7399,0x85f)]] (by decide +kernel)
private theorem pq54_1 : plan54.DiagAudit 18040 19275 0 :=
  Page.packT101_ok 1235 [
    [(6579,0x1)]] (by decide +kernel)
theorem audit54 : plan54.Audit 0 plan54.stop 101645580901429135572729264 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq54_0 pq54_1) (by decide +kernel)

def plan59 : Page := ⟨75000,24618,349348,14,14,39382944,1038,46438,2910,43,6,594,488,15001⟩
private theorem pq59_0 : plan59.DiagAudit 0 16500 70307768804888392277301120 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb6c502804090892da8d6fb7e)],
    [(1750,0x3b6db12490804094946d2bb70),(2200,0x76db604a04924949bad27b6f)],
    [(1750,0x76db64104020110d38cdfb60),(3300,0x1db6c494414094946cd7b60)],
    [(1750,0x1db6d912092022538c87b4e),(4400,0x76db128824a09a8c7fb4e)],
    [(1750,0x76db220920828b6c1fb39),(5500,0xedb64492422538c17b38)],
    [(1750,0x1db64490412126ba7b20),(6600,0x3b6c514084526b9bb1f)],
    [(1750,0x3b6d9040804a6b1bb02),(7700,0xedb14482518b0fb01)],
    [(1750,0xedb04410096a73ade),(8800,0x3b64504034a63add)],
    [(1750,0x3b6c4820149abab3),(9900,0x76d8a0494997ab1)],
    [(1750,0xed9120008b7a7f),(11000,0x1db224848a3a7c)],
    [(1750,0x1db62000793a3e),(12100,0x766490777a3b)],
    [(1750,0x3b644126e6239ec),(12519,0x1d8906039e9)],
    [(1750,0x1db00453984),(11419,0x3b3242797f)],
    [(1750,0x76c1e78fa),(10319,0xec1ab8f4)],
    [(9219,0x3b02b)]] (by decide +kernel)
private theorem pq59_1 : plan59.DiagAudit 16500 19275 0 :=
  Page.packT101_ok 2775 [
    [(8119,0x1)]] (by decide +kernel)
theorem audit59 : plan59.Audit 0 plan59.stop 70307768804888392277301120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq59_0 pq59_1) (by decide +kernel)

def plan60 : Page := ⟨75000,24618,323786,15,16,39377144,1038,46438,2910,45,6,548,450,15001⟩
private theorem pq60_0 : plan60.DiagAudit 0 15580 62332446171189826727870064 :=
  Page.packT101_ok 820 [
    [(820,0x76db6c4a0490490512cc6d53b77)],
    [(1450,0x1db6d8208124124229a8d1fb6c),(1640,0x1db6d912464708140a2d38d17b6b)],
    [(1450,0x3b6db04420482484936ce3b60),(2460,0x76db2244df21024a2946cdbb5f)],
    [(1450,0x76db2210447ba04845a6c9fb52),(3280,0x1db6c8008124945aac9bb51)],
    [(1450,0x1db6d8204904141a6c57b43),(4100,0x1db6d819f24924225a8c4fb42)],
    [(1450,0x3b6db12482410926c03b31),(4920,0xedb648204928b8bfbb30)],
    [(1450,0x76db1409011d3e916ba7b1e),(5740,0x1db6c4a0812534b9bb1d)],
    [(1450,0x1db6c812402496b3fb08),(6560,0x3b6d9140924a8b33b06)],
    [(1450,0x3b6d912402106ac7aee),(7380,0xedb144204b4ab7aec)],
    [(1450,0xedb24012014a3fad1),(8200,0x1db66110816a2facf)],
    [(1450,0xedb624129dc929a3aaf),(9020,0x3b6c58242298faad)],
    [(1450,0x1db6c482567908efa88),(9840,0xed9921048dba85)],
    [(1450,0x76d8a18fc02823a5a),(10660,0x1db62420807a57)],
    [(1450,0xedb200974e72fa24),(11480,0x76c890713a21)],
    [(1450,0x3b640926e6139e5),(12300,0xed8a05f39e1)],
    [(1450,0x76d88c9e4c3999),(12319,0x1db2249b994)],
    [(1450,0xedb059e32f93f),(11499,0x7642ff939)],
    [(1450,0x76c13b8cf),(10679,0xec0fb8c8)],
    [(1450,0x1db000),(9859,0x3b035)]] (by decide +kernel)
private theorem pq60_1 : plan60.DiagAudit 15580 17220 0 :=
  Page.packT101_ok 1640 [
    [(9039,0x7000)]] (by decide +kernel)
private theorem pq60_2 : plan60.DiagAudit 17220 19275 0 :=
  Page.packT101_ok 2055 [
    [(7399,0x1)]] (by decide +kernel)
theorem audit60 : plan60.Audit 0 plan60.stop 62332446171189826727870064 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq60_0 (Page.DiagAudit.append pq60_1 pq60_2)) (by decide +kernel)

def plan63 : Page := ⟨75000,24618,272662,21,24,39353944,1038,46438,2910,55,12,648,614,12984⟩
private theorem pq63_0 : plan63.DiagAudit 0 13120 61723791065811873445704384 :=
  Page.packT101_ok 820 [
    [(820,0x3b6c09211c809accec5bb5a)],
    [(1450,0x76d8824a7938bd48c0bb4c),(1640,0x76c88b5e41382daacebfbb4a)],
    [(1450,0xed8923f780529aebb7b3b),(2460,0xed8881e353829a91eba3b39)],
    [(1450,0x3b620921e09ab57b29),(3280,0x1db6091c507013ab3fb27)],
    [(1450,0x1db6425f9293c98aebb14),(4100,0x3b6011c32f243aad3b12)],
    [(1450,0x76d90b9e008a73afc),(4920,0x1db0209aa57afa)],
    [(1450,0x76c08dfe50f929e7ae1),(5740,0x3b660969c7ade)],
    [(1450,0xed88215cbaf494fac2),(6560,0x76c494927abe)],
    [(1450,0x1db0193c1b0e89ba9e),(7380,0xecc1286fa99)],
    [(1450,0x1d887fe3e7975e7cfa74),(8200,0xed89079fa6f)],
    [(1450,0x3b622b7931e6e7a43),(9020,0xed9119e6aba3d)],
    [(1450,0x76c1538e3e5d3a09),(9840,0x3b22593a02)],
    [(1450,0x1db086e4939c5),(10660,0x7624439bd)],
    [(1450,0x76030f973),(11480,0xec2af969)],
    [(1450,0xec12f90f),(12300,0x1c0b7902)],
    [(1450,0x3b091),(12319,0x3b081)]] (by decide +kernel)
private theorem pq63_1 : plan63.DiagAudit 13120 16400 0 :=
  Page.packT101_ok 1640 [
    [(11499,0x3b000)],
    [(9859,0x1)]] (by decide +kernel)
private theorem pq63_2 : plan63.DiagAudit 16400 18860 0 :=
  Page.packT101_ok 2460 [
    [(8219,0x1)]] (by decide +kernel)
private theorem pq63_3 : plan63.DiagAudit 18860 19275 0 :=
  Page.packT101_ok 415 [
    []] (by decide +kernel)
theorem audit63 : plan63.Audit 0 plan63.stop 61723791065811873445704384 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq63_0 pq63_1) (Page.DiagAudit.append pq63_2 pq63_3)) (by decide +kernel)

def plan68 : Page := ⟨75000,24618,322189,49,56,39261144,1038,46438,2910,92,12,607,1138,6576⟩
private theorem pq68_0 : plan68.DiagAudit 0 10800 118248472467642733823476800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6db20480410124bb3b1f)],
    [(1800,0x1db6c812000416ad3aee),(3600,0x1db6c4387155c12124ab7aec)],
    [(1800,0x3b6d88208f720f1749abaae),(5400,0x1db602fd04094987aaa)],
    [(1800,0x1db6c848700b6f081fa56),(7200,0xedb624847f3a51)],
    [(2425,0xedb60a9c57725c39d5),(9000,0xed9825c39d5)],
    [(10800,0x766293920)]] (by decide +kernel)
private theorem pq68_1 : plan68.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x800)]] (by decide +kernel)
private theorem pq68_2 : plan68.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq68_3 : plan68.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit68 : plan68.Audit 0 plan68.stop 118248472467642733823476800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq68_0 pq68_1) (Page.DiagAudit.append pq68_2 pq68_3)) (by decide +kernel)

def plan78 : Page := ⟨75000,24618,395557,81,90,49018430,1038,46438,2910,118,24,650,1636,4884⟩
private theorem pq78_0 : plan78.DiagAudit 0 10800 148567235212316707835846400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8117bc89f2d9ce3f2a0fae2)],
    [(1800,0x76c052f20dcb5708efaa6),(3600,0x1db066e337948aba9f)],
    [(1800,0xed8086e3d7967e777a57),(5400,0x76c0ef8071fa4e)],
    [(2317,0x76c10b8c7e53f9e1),(7200,0x3b305179e1)],
    [(9000,0xec23f949)],
    [(10800,0x7064)]] (by decide +kernel)
private theorem pq78_1 : plan78.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq78_2 : plan78.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq78_3 : plan78.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit78 : plan78.Audit 0 plan78.stop 148567235212316707835846400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq78_0 pq78_1) (Page.DiagAudit.append pq78_2 pq78_3)) (by decide +kernel)

def plan98 : Page := ⟨52000,17068,189046,29,32,41630451,1038,46438,2910,46,9,662,867,6519⟩
private theorem pq98_0 : plan98.DiagAudit 0 8640 12407810190407413406455680 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c48249f9377d1abafb33)],
    [(1600,0x3b62402a9c24aafb00),(2880,0xed9840a8a93afd)],
    [(1600,0x3b64067f25dcc7f495fabb),(4320,0x3b66094937ab7)],
    [(1600,0xed888be3ef96de78ba59),(5760,0xed890757a54)],
    [(1600,0xed80b1e4f39ca),(7200,0x7644a79c2)],
    [(8640,0xec0638df)]] (by decide +kernel)
private theorem pq98_1 : plan98.DiagAudit 8640 12960 0 :=
  Page.packT101_ok 4320 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq98_2 : plan98.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit98 : plan98.Audit 0 plan98.stop 12407810190407413406455680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq98_0 (Page.DiagAudit.append pq98_1 pq98_2)) (by decide +kernel)

def plan102 : Page := ⟨52000,17068,231581,57,64,41537651,1038,46438,2910,67,12,456,956,4063⟩
private theorem pq102_0 : plan102.DiagAudit 0 7700 20966326333016035317640800 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c411b1c0353c98b3fb16)],
    [(1750,0x76d9074e0157e69792a67aeb),(2200,0xed922034a3fae7)],
    [(1750,0xedb113fc79f293c1fbe95bab3),(3300,0x1db244779692baad)],
    [(1750,0x76c00d6e4df99be807a6a),(4400,0x76cc827c7a63)],
    [(2088,0x3b6025f909e5ff9ff),(5500,0x3b205f39ff)],
    [(6600,0x762377978)],
    [(7700,0x70b2)]] (by decide +kernel)
private theorem pq102_1 : plan102.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq102_2 : plan102.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq102_3 : plan102.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit102 : plan102.Audit 0 plan102.stop 20966326333016035317640800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq102_0 pq102_1) (Page.DiagAudit.append pq102_2 pq102_3)) (by decide +kernel)

def plan103 : Page := ⟨52000,17068,244430,65,68,41526051,1038,46438,2910,71,12,446,1009,3761⟩
private theorem pq103_0 : plan103.DiagAudit 0 7700 21141921746764297616702400 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c411bdc964e016b17b0b)],
    [(1750,0xedb020867068b84a3badd),(2200,0xed912426a13ad9)],
    [(1750,0xedb1143c79728bccd7292baa3),(3300,0x3b660148f7a9e)],
    [(1750,0x3b621d78d1e4bf990e7cfa58),(4400,0x3b648837278ba51)],
    [(2390,0x1db007e1df8ede5af9eb),(5500,0x1d90ede5af9eb)],
    [(6600,0x76432795f)],
    [(7700,0x7093)]] (by decide +kernel)
private theorem pq103_1 : plan103.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq103_2 : plan103.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq103_3 : plan103.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit103 : plan103.Audit 0 plan103.stop 21141921746764297616702400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq103_0 pq103_1) (Page.DiagAudit.append pq103_2 pq103_3)) (by decide +kernel)

def plan112 : Page := ⟨37000,12145,218584,5,6,45507407,1038,46438,2910,15,3,244,200,7401⟩
private theorem pq112_0 : plan112.DiagAudit 0 8740 2576773831116612393571200 :=
  Page.packT101_ok 380 [
    [(380,0xedb140924124b6eb4fede7b9e)],
    [(760,0x1db144908b874114acadc7b99)],
    [(985,0x3b6c4a0482494ddada7b93),(1140,0xed9128124331dada3b93)],
    [(985,0x3b6c8904904a6e330ed87b8d),(1520,0x76d8a0812517232eed83b8c)],
    [(985,0x76d9124120a52324ed5fb85),(1900,0xed9221040a6eb22ed5bb85)],
    [(985,0x76c8a189d020a4e317ed37b7e),(2280,0x1db128840a4d6d7ad2fb7d)],
    [(985,0x3b624904145dad07b75),(2660,0x1db128230dd232306ed03b74)],
    [(985,0x3b6c89041295acd3b6b),(3040,0x76290211322f6eccfb6b)],
    [(985,0x3b66100484dae7ec9bb60),(3420,0x76c510494dae4ec97b60)],
    [(985,0x76c4824129ad4ec5fb54),(3800,0xed9120a0e2d1ec57b54)],
    [(985,0x1db124024cac17b47),(4180,0x1d98441462bbec0fb46)],
    [(985,0x3b2209013abc7b37),(4560,0x7648124cabbfb37)],
    [(985,0x3b660820aab6fb26),(4940,0xec88252ab63b25)],
    [(985,0x76c49009ab0bb12),(5320,0x1c8a012aaffb11)],
    [(985,0xed910018a97afb),(5700,0x1d9904a8a87af9)],
    [(985,0xed9121fc16a0fadf),(6080,0x3b240269ffade)],
    [(985,0x1d9104cb94973abf),(6066,0x76448695fabd)],
    [(985,0x3b123cb828bfa9a),(5686,0xec8828a7a98)],
    [(985,0x3b314dc8af07e7a6d),(5306,0x1cc907cba6a)],
    [(985,0xec460f06dfa34),(4926,0x39806bba31)],
    [(4546,0x3b225639e7)],
    [(4166,0xe4393985)],
    [(3786,0x20eb8f7)]] (by decide +kernel)
private theorem pq112_1 : plan112.DiagAudit 8740 9509 1333934051767362720 :=
  Page.packT101_ok 769 [
    [(3406,0x80a)]] (by decide +kernel)
theorem audit112 : plan112.Audit 0 plan112.stop 2576775165050664160933920 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq112_0 pq112_1) (by decide +kernel)

def plan120 : Page := ⟨37000,12145,135564,33,40,45408807,1038,46438,2910,35,12,476,703,4108⟩
private theorem pq120_0 : plan120.DiagAudit 0 5580 2508381840915672083153280 :=
  Page.packT101_ok 620 [
    [(620,0xec04a7229ccbfaa97b29)],
    [(1240,0x3b0199cabf89ebb0a)],
    [(1200,0x760f1c877091bae5),(1860,0x388a8dbadf)],
    [(1200,0x3b014e2e395ee827ab8),(2480,0x3b027d7ab1)],
    [(1200,0xec143906e703a81),(3100,0x7306a3a78)],
    [(1200,0x3b09ae59fa3c),(3720,0xe2527a30)],
    [(1200,0x7012e3e39e5),(4340,0x1c3479d6)],
    [(1433,0x1c127960),(4960,0x1c0d3960)],
    [(5580,0x70c1)]] (by decide +kernel)
private theorem pq120_1 : plan120.DiagAudit 5580 6820 0 :=
  Page.packT101_ok 1240 [
    [(6566,0x800)]] (by decide +kernel)
private theorem pq120_2 : plan120.DiagAudit 6820 8680 0 :=
  Page.packT101_ok 1860 [
    [(5326,0x1)]] (by decide +kernel)
private theorem pq120_3 : plan120.DiagAudit 8680 9300 0 :=
  Page.packT101_ok 620 [
    []] (by decide +kernel)
private theorem pq120_4 : plan120.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit120 : plan120.Audit 0 plan120.stop 2508381840915672083153280 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq120_0 pq120_1) (Page.DiagAudit.append pq120_2 (Page.DiagAudit.append pq120_3 pq120_4))) (by decide +kernel)

def plan124 : Page := ⟨37000,12145,173922,65,72,45316007,1038,46438,2910,50,8,322,731,2676⟩
private theorem pq124_0 : plan124.DiagAudit 0 5740 3845460277758150907612160 :=
  Page.packT101_ok 820 [
    [(820,0x76db20000016b07b04)],
    [(1450,0x76d89197c88f268f82a1bad3),(1640,0xed9220969f3ace)],
    [(1450,0x1db20a3c8efe0c9708f3a93),(2460,0x3b660228bfa8d)],
    [(1450,0x76c08c2e47797be773a3f),(3280,0x7648960e72fa38)],
    [(4100,0x1db2051b9c4)],
    [(4920,0xec22b921)],
    [(5740,0x826)]] (by decide +kernel)
private theorem pq124_1 : plan124.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq124_2 : plan124.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq124_3 : plan124.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit124 : plan124.Audit 0 plan124.stop 3845460277758150907612160 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq124_0 pq124_1) (Page.DiagAudit.append pq124_2 pq124_3)) (by decide +kernel)

def plan125 : Page := ⟨37000,12145,186087,73,80,45292807,1038,46438,2910,54,12,277,658,2550⟩
private theorem pq125_0 : plan125.DiagAudit 0 5580 4083796968654813804801120 :=
  Page.packT101_ok 620 [
    [(620,0xed8818bc8f72f5cec76a6bafa)],
    [(1200,0x1db20edc6af26fccdf09afad5),(1240,0x1d810743ff96973acf)],
    [(1200,0x7602038e9e5539c2e8d3aa8),(1860,0xecc1488baa0)],
    [(1200,0x1d808ce403977e7cba71),(2480,0x1d890773a68)],
    [(1200,0x3b01ae26b91ce68ba2d),(3100,0x3b1061fa22)],
    [(1751,0x1db073e4779cb),(3720,0x7071e4779cb)],
    [(4340,0xec25795a)],
    [(4960,0x70c4)],
    [(5580,0x1)]] (by decide +kernel)
private theorem pq125_1 : plan125.DiagAudit 5580 7440 0 :=
  Page.packT101_ok 1860 [
    [(6566,0x1)]] (by decide +kernel)
private theorem pq125_2 : plan125.DiagAudit 7440 9300 0 :=
  Page.packT101_ok 620 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq125_3 : plan125.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit125 : plan125.Audit 0 plan125.stop 4083796968654813804801120 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq125_0 pq125_1) (Page.DiagAudit.append pq125_2 pq125_3)) (by decide +kernel)

def plan134 : Page := ⟨88021,28892,510000,7,7,36821941,1038,46614,2847,40,12,1004,824,17605⟩
private theorem pq134_0 : plan134.DiagAudit 0 21600 255945542406199954514184096 :=
  Page.packT101_ok 1440 [
    [(1440,0xed821a7d169e4b8b9bb2eedbfba7)],
    [(1600,0x764410118b3fb1ced8bb9e),(2880,0x3b644128e12ab27b18ed83b9e)],
    [(1600,0x7644911e0a6ad7b07ed4bb94),(4320,0x76c80f7e82aabbb02ed43b94)],
    [(1600,0x1d900094a5faefed07b89),(5760,0xec88c1e116a3faeaecfbb88)],
    [(1600,0x3b203ff90ead3ecb3b7c),(7200,0x1d8883e0969b7aceeca7b7b)],
    [(1600,0x3b60492f0aab4ec53b6b),(8640,0x76079c12aaadec47b6a)],
    [(1600,0x76247370228febe3b58),(10080,0x1d8926287ebd3b57)],
    [(1600,0xec490de4a63eb5bb41),(11520,0x3b121a5aeb47b3f)],
    [(1600,0x1d88bfe022feab3b23),(12960,0x7221a25ea9bb21)],
    [(1600,0x7600b5789e7aff),(14400,0xe241e3e9cbafc)],
    [(1600,0x760fdc87f28e7acf),(14493,0x38868c3acc)],
    [(1600,0xec27393fe79ba8f),(13053,0x70276ba8b)],
    [(1600,0x3b06be4af9f3),(11613,0x709ae593a30)],
    [(2600,0x1c03f908),(10173,0x1c2d79a7)],
    [(8733,0x8b9)]] (by decide +kernel)
private theorem pq134_1 : plan134.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit134 : plan134.Audit 0 plan134.stop 255945542406199954514184096 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq134_0 pq134_1) (by decide +kernel)

def plan140 : Page := ⟨88021,28892,440000,13,13,36804541,1038,46614,2847,46,12,1318,1081,17605⟩
private theorem pq140_0 : plan140.DiagAudit 0 19800 235480115240241375245122656 :=
  Page.packT101_ok 1800 [
    [(1800,0xedb120804a8b93b27ed93b9a)],
    [(1800,0x1db220946e434b03b0aed3fb8c),(3600,0x3b6206d720b6ae3b05ed33b8b)],
    [(1800,0x76c8804d074aae7ecd3b79),(5400,0xed8088e0932ae1ecc7b78)],
    [(1800,0x3b620006abeec53b63),(7200,0x1db026e482e2b6ec43b61)],
    [(1800,0x3b6048370228bebafb46),(9000,0xecc842282eb9fb44)],
    [(1800,0x76c002e9ca4ceae7b21),(10800,0x1d9921241eacfb1f)],
    [(1800,0x1d9099e43b869e3af0),(12600,0xec4989c3aed)],
    [(1800,0x3b311bc8970893aaf),(14400,0x1d88486baab)],
    [(1800,0xec1eb916e6d3a55),(14493,0x390fee69ba50)],
    [(1800,0x3b05ce45f9d5),(12693,0xe240f9cd)],
    [(2295,0x3b0bb),(10893,0x2013903)]] (by decide +kernel)
private theorem pq140_1 : plan140.DiagAudit 19800 22622 0 :=
  Page.packT101_ok 2822 [
    [(9093,0x1)]] (by decide +kernel)
theorem audit140 : plan140.Audit 0 plan140.stop 235480115240241375245122656 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq140_0 pq140_1) (by decide +kernel)

def plan144 : Page := ⟨88021,28892,360000,17,17,36792941,1038,46614,2847,57,12,1417,1163,17605⟩
private theorem pq144_0 : plan144.DiagAudit 0 17500 177680699931285854229196800 :=
  Page.packT101_ok 2500 [
    [(2100,0xedb22412b1c92aaf3eccfb6e),(2500,0xedb10c5c10826a9faeeecc3b6d)],
    [(2100,0x76c4824f3909abcec1fb4d),(5000,0x1db02804a2b5ec0fb4c)],
    [(2100,0x3b62082ddc9ab33b20),(7500,0x76cc12526beb1fb1e)],
    [(2100,0x3b62227929bcd8789f3ae0),(10000,0x3b6401a9d7add)],
    [(2100,0x3b6008ff0833a85),(12500,0xed08280ba81)],
    [(2100,0x76c13b8dce5b39ff),(15000,0x7305779f8)],
    [(2100,0xec1cb92b),(13893,0x1c16b921)]] (by decide +kernel)
private theorem pq144_1 : plan144.DiagAudit 17500 22622 0 :=
  Page.packT101_ok 5122 [
    [(11393,0x7000)]] (by decide +kernel)
theorem audit144 : plan144.Audit 0 plan144.stop 177680699931285854229196800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq144_0 pq144_1) (by decide +kernel)

def plan158 : Page := ⟨88021,28892,398750,61,64,36656641,1038,46614,2847,116,24,664,1468,6537⟩
private theorem pq158_0 : plan158.DiagAudit 0 14400 345347593850668452323860800 :=
  Page.packT101_ok 1800 [
    [(1800,0xed88040f94ee018b73b2a)],
    [(1800,0x76c42bf03e794ce68786aafb03),(3600,0x1db00ebc121e5e79aa7fafe)],
    [(1800,0x76c00ede527809b7ad1),(5400,0xed88b8e4639897facb)],
    [(1800,0x3b601db8dce5179b0e87fa91),(7200,0x1db032e27f84837a89)],
    [(2464,0x1db035e2b7928e69ba31),(9000,0x1db1268fa31)],
    [(10800,0x7624579bb)],
    [(12600,0x1c12b912)],
    [(14400,0x80b)]] (by decide +kernel)
private theorem pq158_1 : plan158.DiagAudit 14400 18000 0 :=
  Page.packT101_ok 3600 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq158_2 : plan158.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq158_3 : plan158.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit158 : plan158.Audit 0 plan158.stop 345347593850668452323860800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq158_0 pq158_1) (Page.DiagAudit.append pq158_2 pq158_3)) (by decide +kernel)

def plan165 : Page := ⟨88021,28892,445385,74,74,36627641,1038,46614,2847,130,24,611,1468,6019⟩
private theorem pq165_0 : plan165.DiagAudit 0 12600 376389194722039017372693600 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b62448f00aff07bfa6b43b19)],
    [(1800,0x76c40bfe42b957e0fbf6a77aef),(3600,0x1db0037792de5ff9aa47aea)],
    [(1800,0x3b6c00f9e53b80977aba),(5400,0x3b601b38c4e47ba493bab4)],
    [(1800,0x1db026e20f8e2e50f9a6e837a76),(7200,0x1db040e293807e7a6e)],
    [(9000,0x3b6045c4a70633a11)],
    [(10800,0x7623e7994)],
    [(12600,0x209b8e3)]] (by decide +kernel)
private theorem pq165_1 : plan165.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq165_2 : plan165.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq165_3 : plan165.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit165 : plan165.Audit 0 plan165.stop 376389194722039017372693600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq165_0 pq165_1) (Page.DiagAudit.append pq165_2 pq165_3)) (by decide +kernel)

def plan190 : Page := ⟨75000,24618,289704,19,20,38896216,1038,46614,2847,52,12,1349,1106,15001⟩
private theorem pq190_0 : plan190.DiagAudit 0 14400 71139328841276752447353600 :=
  Page.packT101_ok 1800 [
    [(1800,0xed820000dac9ec5bb5d)],
    [(1800,0x76c08003abafb3e),(3600,0x3b6cc12628beb9bb3c)],
    [(1800,0x76c40063b9aad7b14),(5400,0x1db220aaabbb12)],
    [(1800,0xed90b9e48f849bfade),(7200,0x3b24413a699bada)],
    [(1800,0x3b0137c8b7084fa94),(9000,0x1d884823a8f)],
    [(1800,0x76c1d3904e65fa2e),(10800,0x1d90eae623a28)],
    [(1800,0x3b03be3af99e),(12600,0xe4357995)],
    [(1800,0x3b0c4),(12019,0x70b6)]] (by decide +kernel)
private theorem pq190_1 : plan190.DiagAudit 14400 19275 0 :=
  Page.packT101_ok 4875 [
    [(10219,0x7000)]] (by decide +kernel)
theorem audit190 : plan190.Audit 0 plan190.stop 71139328841276752447353600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq190_0 pq190_1) (by decide +kernel)

def plan202 : Page := ⟨75000,24618,381793,75,76,38733816,1038,46614,2847,112,24,613,1482,5091⟩
private theorem pq202_0 : plan202.DiagAudit 0 11520 160974809183268593772664320 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c08b1e40b8357d0178adbb0e)],
    [(1600,0x1db054e08372c3cdff4a0fae5),(2880,0x76039c0d6e4d7989d3adf)],
    [(1600,0x3b6029f90ae5c39d9e917ab3),(4320,0x1d886de357868cfaab)],
    [(1600,0xed80a0e43f982e7e7a73),(5760,0x76c1779078ba6a)],
    [(2270,0x76c1df8f9e603a15),(7200,0x1d90e3e5efa15)],
    [(8640,0x7643db9a6)],
    [(10080,0x1c0f790e)],
    [(11520,0x82d)]] (by decide +kernel)
private theorem pq202_1 : plan202.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq202_2 : plan202.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq202_3 : plan202.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit202 : plan202.Audit 0 plan202.stop 160974809183268593772664320 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq202_0 pq202_1) (Page.DiagAudit.append pq202_2 pq202_3)) (by decide +kernel)

def plan213 : Page := ⟨52000,17068,304246,6,6,40814128,1038,46614,2847,22,6,838,687,10401⟩
private theorem pq213_0 : plan213.DiagAudit 0 13200 17594893134598123780035600 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db120901aabdbb36edc7ba4)],
    [(1750,0x1db1089072438b6bb20ed83b99),(2200,0x762c108aab57b1ded7fb98)],
    [(1750,0x3b62412fbd18ae7b05ed33b8b),(3300,0xec89211aacfb01ed2bb8a)],
    [(1750,0x1db20082eae5ecd3b7b),(4400,0x1d912426a2fae1eccbb7a)],
    [(1750,0x1db123e790aabfec5bb66),(5500,0x72289f72eabaec53b65)],
    [(1750,0x762482f21a90ebcbb4c),(6600,0x1cc206a8aebbbb4b)],
    [(1750,0xec0910e1256eb0fb2a),(7700,0x3920224eeafbb29)],
    [(1750,0x3b1246b8aa1bafd),(8800,0xc04200ea03afb)],
    [(1750,0xe2090728cfabe),(8269,0x39048afabb)],
    [(1750,0xec1ff91de6f7a60),(7169,0x7206c7a5b)],
    [(6069,0xe43b79bf)],
    [(2600,0x83c),(4969,0x87c)]] (by decide +kernel)
private theorem pq213_1 : plan213.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    [(3869,0x1)]] (by decide +kernel)
theorem audit213 : plan213.Audit 0 plan213.stop 17594893134598123780035600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq213_0 pq213_1) (by decide +kernel)

def plan217 : Page := ⟨52000,17068,296861,10,10,40802528,1038,46614,2847,24,6,862,707,10401⟩
private theorem pq217_0 : plan217.DiagAudit 0 12960 19487694278026638172431360 :=
  Page.packT101_ok 1440 [
    [(1440,0x76cc2009052ac07b3cedcbba1)],
    [(1600,0x1db140820a8b5fb1aed63b90),(2880,0x3b62492136b47b17ed5fb8f)],
    [(1600,0x76c10d4e412e2efece3b79),(4320,0xec910498a73aebecd7b78)],
    [(1600,0x3b2040262b8ec33b5a),(5760,0x764802e2b2ec27b59)],
    [(1600,0x7624148e4a6feb4bb2f),(7200,0x1d8829267eb37b2d)],
    [(1600,0x3b024ab96a03af1),(8640,0x72444ba89ebaef)],
    [(1600,0xec07d70827a93),(8429,0x39107ffa8f)],
    [(1600,0x3b0a3e5339f8),(6989,0x7088e4f39f2)],
    [(5549,0x70ba)]] (by decide +kernel)
private theorem pq217_1 : plan217.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit217 : plan217.Audit 0 plan217.stop 19487694278026638172431360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq217_0 pq217_1) (by decide +kernel)

def plan226 : Page := ⟨52000,17068,189046,29,32,40738728,1038,46614,2847,46,10,828,1084,6519⟩
private theorem pq226_0 : plan226.DiagAudit 0 9000 14658108643960948839024000 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db0200339cb8ba3b37)],
    [(1800,0x3b6c85b705c788a5baf6),(3600,0x3b220a8a37af3)],
    [(1800,0x1db0187c9a7087ba95),(5400,0x764889f4847a90)],
    [(1800,0xed80d8e5a39fd),(7200,0x7405539f4)],
    [(9000,0xec0438ea)]] (by decide +kernel)
private theorem pq226_1 : plan226.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x1)]] (by decide +kernel)
private theorem pq226_2 : plan226.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit226 : plan226.Audit 0 plan226.stop 14658108643960948839024000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq226_0 (Page.DiagAudit.append pq226_1 pq226_2)) (by decide +kernel)

def plan241 : Page := ⟨37000,12145,214381,7,8,45032279,1038,46614,2847,17,6,597,489,7401⟩
private theorem pq241_0 : plan241.DiagAudit 0 9020 2984456816252222584107480 :=
  Page.packT101_ok 820 [
    [(820,0x3b02006a0bae4ecffb8f)],
    [(1450,0x3b1047392963ac2ec9fb80),(1640,0xe288493babcec93b7f)],
    [(1450,0x7620a3708a3a9bec27b6d),(2460,0xe6497f4877a94ec1bb6c)],
    [(1450,0x1c88fde1a6ceb9bb56),(3280,0x398e2e6263eb87b54)],
    [(1450,0x398a6e0233eaebb39),(4100,0x72223da29ead3b37)],
    [(1450,0x388cbe56f9eeea0fb13),(4920,0xc15dd1e2e9f3b11)],
    [(1450,0xe0adc7b768fbae2),(5740,0x4888d7adf)],
    [(1450,0x1c1cb929e78ba9f),(6406,0x8275fa9b)],
    [(1450,0x7092e59fa41),(5586,0x1055fa3b)],
    [(1450,0x1c2cb9b4),(4766,0x22639ab)],
    [(3946,0x8a8)]] (by decide +kernel)
private theorem pq241_1 : plan241.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    [(3126,0x1)]] (by decide +kernel)
theorem audit241 : plan241.Audit 0 plan241.stop 2984456816252222584107480 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq241_0 pq241_1) (by decide +kernel)

def plan244 : Page := ⟨37000,12145,184956,13,16,45009079,1038,46614,2847,19,6,526,432,7401⟩
private theorem pq244_0 : plan244.DiagAudit 0 8060 2817113489256428724485760 :=
  Page.packT101_ok 620 [
    [(620,0x76c8127dc16a7baf5ed1bb8e)],
    [(1240,0x1db2157c00ead8ecc7b80)],
    [(1200,0x1d9818dc98ae6ab7ec63b6f),(1860,0x766084917aafec4fb6e)],
    [(1200,0x3b1239b94ee5a90ebebb5b),(2480,0x1d9026a87ebd7b59)],
    [(1200,0x76208572f7d263eb5fb43),(3100,0x3b105a58eb47b41)],
    [(1200,0xec85df269c22eeab7b26),(3720,0x7304a21ea9bb23)],
    [(1200,0x1d82ef1c3cb3fa9ebb01),(4340,0x1cc1a9c7afe)],
    [(1200,0xec088728f3ad4),(4960,0x38168cbad0)],
    [(1200,0xe2297949e7c3a9a),(5580,0x71078fa95)],
    [(1200,0x1c07b8d6e647a50),(6200,0xe0607a4a)],
    [(1200,0x7041e45b9f0),(5946,0x1640f9e8)],
    [(1200,0x1c1f7976),(5326,0x218b96c)],
    [(1250,0x70c3),(4706,0x8bb)]] (by decide +kernel)
private theorem pq244_1 : plan244.DiagAudit 8060 9509 0 :=
  Page.packT101_ok 1449 [
    [(4086,0x800)]] (by decide +kernel)
theorem audit244 : plan244.Audit 0 plan244.stop 2817113489256428724485760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq244_0 pq244_1) (by decide +kernel)

def plan259 : Page := ⟨88021,28892,525000,4,4,36830641,1038,48254,2760,32,12,1771,1453,17605⟩
private theorem pq259_0 : plan259.DiagAudit 0 22500 328875072106181072212800000 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b1088f7214ac03b4aee2bbbf),(2500,0x1d90165c82a2aaebefb47ee27bbf)],
    [(2100,0x7644005a88eb7bb2fede7bb5),(5000,0x710bfc92227feb63b2ceddfbb5)],
    [(2100,0x76286ef265fb6acfb0fed8bba8),(7500,0x3b2043aab3b0aed83ba8)],
    [(2100,0x7200149fbae5ed17b97),(10000,0x7640989d7adfed0bb96)],
    [(2100,0x76038b828ebaaeec77b7f),(12500,0x1cc068bbaa6ec67b7e)],
    [(2100,0xec06e72b9d262eb97b5c),(15000,0x7206258eb7fb5a)],
    [(2100,0x380c7e5779f5ea43b24),(13893,0x1c09e6ea23b22)],
    [(2100,0x1d846f680babd),(11393,0x7027cfabc)],
    [(8893,0x22cb9d1)]] (by decide +kernel)
private theorem pq259_1 : plan259.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    [(6393,0x1)]] (by decide +kernel)
theorem audit259 : plan259.Audit 0 plan259.stop 328875072106181072212800000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq259_0 pq259_1) (by decide +kernel)

def plan271 : Page := ⟨88021,28892,370000,16,16,36795841,1038,48254,2760,55,24,1674,1373,17605⟩
private theorem pq271_0 : plan271.DiagAudit 0 18000 198068692895023182294327552 :=
  Page.packT101_ok 1800 [
    [(1800,0xec46cf2bdda72ebefb76)],
    [(1800,0x1d8457233ca41eb5fb60),(3600,0x1d83071ebda2feb3bb5e)],
    [(1800,0x380c9e59ba07eaafb46),(5400,0x7613dc9f2ea83b43)],
    [(1800,0x760d3c8a7a9dbb25),(7200,0x7035e3af9a9e9a7b21)],
    [(1800,0x1d858f08d7afb),(9000,0x718897af5)],
    [(1800,0x1c0df90ce797ac4),(10800,0x762747abd)],
    [(1800,0x708ce603a7d),(12600,0xe059fa74)],
    [(1800,0xec3f7a1e),(14400,0x1c36fa11)],
    [(1800,0x1c12b99b),(14493,0x206798a)],
    [(1800,0x70de),(12693,0x70c4)]] (by decide +kernel)
private theorem pq271_1 : plan271.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x800)]] (by decide +kernel)
theorem audit271 : plan271.Audit 0 plan271.stop 198068692895023182294327552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq271_0 pq271_1) (by decide +kernel)

def plan281 : Page := ⟨88021,28892,329167,41,44,36714641,1038,48254,2760,94,48,1078,1937,8029⟩
private theorem pq281_0 : plan281.DiagAudit 0 14400 296616971765639373147993600 :=
  Page.packT101_ok 1440 [
    [(1440,0xe0b7c85faa07b3c)],
    [(1600,0xe013c6372953b20),(2880,0xec277966e8e7b18)],
    [(1600,0x1c1d7945e883aff),(4320,0x1c11791ee803af5)],
    [(1600,0x1c05b8f7e78bad7),(5760,0x70c8e6f3aca)],
    [(1600,0x709ae663aa5),(7200,0x7062e5afa95)],
    [(1600,0x7029e4ffa67),(8640,0x1c423a53)],
    [(2212,0x1c2e3a06),(10080,0x1c2239ff)],
    [(11520,0x7192)],
    [(12960,0x900)],
    [(14400,0x82e)]] (by decide +kernel)
private theorem pq281_1 : plan281.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq281_2 : plan281.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq281_3 : plan281.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit281 : plan281.Audit 0 plan281.stop 296616971765639373147993600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq281_0 pq281_1) (Page.DiagAudit.append pq281_2 pq281_3)) (by decide +kernel)

def plan288 : Page := ⟨88021,28892,421250,67,68,36645041,1038,48254,2760,123,24,761,1749,6288⟩
private theorem pq288_0 : plan288.DiagAudit 0 12600 354422382879054350039500800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6c08c7e437833fc98b53b1f)],
    [(1800,0xed9067e080f068b92a87af7),(3600,0x1db0105c126e5eb96a53af2)],
    [(1800,0x1db046e0797295c203e98bac3),(5400,0x76418f8bde46b9494babc)],
    [(1800,0x3b621f78dee50b9a9e84fa80),(7200,0x1db03ae287827ffa78)],
    [(9000,0x1db02ce283916e64fa1d)],
    [(10800,0x76240b9a3)],
    [(12600,0x1c0cb8f6)]] (by decide +kernel)
private theorem pq288_1 : plan288.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq288_2 : plan288.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq288_3 : plan288.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit288 : plan288.Audit 0 plan288.stop 354422382879054350039500800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq288_0 pq288_1) (Page.DiagAudit.append pq288_2 pq288_3)) (by decide +kernel)

def plan295 : Page := ⟨88021,28892,450769,76,76,36621841,1038,48254,2760,133,24,742,1807,5932⟩
private theorem pq295_0 : plan295.DiagAudit 0 12600 382099547826503576084779200 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c0000b2727c796b37b15)],
    [(1800,0x3b6c40c7e44395be6a390a67aeb),(3600,0x76d825f038f931e607a6a33ae5)],
    [(1800,0x1db022b382a3c1ffe967ab5),(5400,0x3b621d38c9e48394927aae)],
    [(1800,0x3b602278e5e50f9a4e823a6f),(7200,0x1db046e2a3827d3a67)],
    [(9000,0x3b6045c48f0617a09)],
    [(10800,0x7643c798a)],
    [(12600,0x206b8d6)]] (by decide +kernel)
private theorem pq295_1 : plan295.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq295_2 : plan295.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq295_3 : plan295.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit295 : plan295.Audit 0 plan295.stop 382099547826503576084779200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq295_0 pq295_1) (Page.DiagAudit.append pq295_2 pq295_3)) (by decide +kernel)

def plan298 : Page := ⟨88021,28892,458846,79,79,36613141,1038,48254,2760,137,24,584,1448,5809⟩
private theorem pq298_0 : plan298.DiagAudit 0 12600 388720178624739795412334400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db10c7c8e3e0b3f07c7a4b27b10)],
    [(1800,0xedb0008a72bbc02a57ae5),(3600,0xed80137c133e60798a23adf)],
    [(1800,0xed8015fc7ff2a3c1fce953aae),(5400,0x76c00cbe48386913aa7)],
    [(1800,0x3b6065c0e5e5079a0e80fa68),(7200,0xed824714fd17de7b7a5f)],
    [(9000,0x3b6039c44f25fb9ff)],
    [(10800,0x76239f97e)],
    [(12600,0x20378c6)]] (by decide +kernel)
private theorem pq298_1 : plan298.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq298_2 : plan298.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq298_3 : plan298.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit298 : plan298.Audit 0 plan298.stop 388720178624739795412334400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq298_0 pq298_1) (Page.DiagAudit.append pq298_2 pq298_3)) (by decide +kernel)

def plan309 : Page := ⟨75000,24618,432425,8,8,38931016,1038,48254,2760,34,12,1685,1383,15001⟩
private theorem pq309_0 : plan309.DiagAudit 0 17500 136495553706147148550400000 :=
  Page.packT101_ok 2500 [
    [(2100,0x76c482a5ca8aefb12ed87ba5),(2500,0x7603dc924a54eacfb0ded7fba4)],
    [(2100,0x3b10006a07ae4ed07b91),(5000,0x3b21a5d089dfadeecfbb90)],
    [(2100,0x764475722aa8ec57b76),(7500,0xecc048abaa0ec47b75)],
    [(2100,0xec17b82b1d258eb63b4f),(10000,0x7301a4deb4fb4d)],
    [(2100,0x390c1e54f9e9ea07b14),(12500,0xec41d9e9e3b11)],
    [(2100,0xec247944e7ebab4),(12119,0x7027b7aaf)],
    [(2100,0x7027e44ba03),(9619,0x1c3e79f9)]] (by decide +kernel)
private theorem pq309_1 : plan309.DiagAudit 17500 19275 377231376740661242400 :=
  Page.packT101_ok 1775 [
    [(7119,0x81b)]] (by decide +kernel)
theorem audit309 : plan309.Audit 0 plan309.stop 136495930937523889211642400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq309_0 pq309_1) (by decide +kernel)

def plan314 : Page := ⟨75000,24618,374911,13,13,38916516,1038,48254,2760,39,24,1685,1383,15001⟩
private theorem pq314_0 : plan314.DiagAudit 0 17280 123070942297221368663162880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d8367221e260ec1fb96)],
    [(1600,0x3810f19fc234eba7b88),(2880,0x76157d221eb83b86)],
    [(1600,0x7086e50ba03eb1bb76),(4320,0xe0b7c1eceaefb74)],
    [(1600,0x7030e3ef9c9ea73b61),(5760,0xec3479afea43b5e)],
    [(1600,0x1c2a3986e9afb47),(7200,0x1c1db967e973b43)],
    [(1600,0x3822768bfb26),(8640,0x2023911e877b21)],
    [(1600,0x70d6e79bafc),(10080,0xe6743af5)],
    [(1600,0x705ee633ac4),(11520,0x125c3abc)],
    [(1600,0x1c46ba7b),(12960,0x1c3dba70)],
    [(1600,0x1c20ba18),(11659,0x2143a08)],
    [(1600,0x718a),(10219,0x7173)],
    [(8779,0x887)]] (by decide +kernel)
private theorem pq314_1 : plan314.DiagAudit 17280 19275 0 :=
  Page.packT101_ok 1995 [
    [(7339,0x1)]] (by decide +kernel)
theorem audit314 : plan314.Audit 0 plan314.stop 123070942297221368663162880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq314_0 pq314_1) (by decide +kernel)

def plan316 : Page := ⟨75000,24618,323786,15,16,38907816,1038,48254,2760,45,12,1553,1275,15001⟩
private theorem pq316_0 : plan316.DiagAudit 0 17500 93287297799675178528228800 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b624128bc14a47ae4eccbb79),(2500,0x76c073a0426a1baddecbbb78)],
    [(2100,0x1db10493f222a1ebfbb54),(5000,0x3b64881f46297ebe7b52)],
    [(2100,0xec40ffe5ab9aad7b20),(7500,0x1d98dae5a3aeabbb1d)],
    [(2100,0x3b0191ca3f2937ad1),(10000,0x1cc8690facd)],
    [(2100,0xec1db913e6cfa57),(12500,0x710693a51)],
    [(2100,0xec2f798f),(12119,0x1c293985)],
    [(2100,0x701d),(9619,0x808)]] (by decide +kernel)
private theorem pq316_1 : plan316.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    [(7119,0x1)]] (by decide +kernel)
theorem audit316 : plan316.Audit 0 plan316.stop 93287297799675178528228800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq316_0 pq316_1) (by decide +kernel)

def plan335 : Page := ⟨75000,24618,420070,91,100,48989430,1038,48254,2760,126,24,722,1925,4617⟩
private theorem pq335_0 : plan335.DiagAudit 0 10800 163364681119560480369331200 :=
  Page.packT101_ok 1800 [
    [(1800,0xed81df2367929e5f382a0badb)],
    [(1800,0x1db102fb918e5db9d6e8e7a9e),(3600,0x76c040f1c1ca37489ba96)],
    [(1800,0xed809be40b96de76fa4d),(5400,0x76c1478270fa43)],
    [(2584,0x76c1138c1e5079d3),(7200,0x3b324ff9d3)],
    [(9000,0xec21b937)],
    [(10800,0x84b)]] (by decide +kernel)
private theorem pq335_1 : plan335.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq335_2 : plan335.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq335_3 : plan335.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit335 : plan335.Audit 0 plan335.stop 163364681119560480369331200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq335_0 pq335_1) (Page.DiagAudit.append pq335_2 pq335_3)) (by decide +kernel)

def plan337 : Page := ⟨52000,17068,327876,2,2,40825728,1038,48254,2760,17,8,1017,834,10401⟩
private theorem pq337_0 : plan337.DiagAudit 0 12600 25279578187054389729273600 :=
  Page.packT101_ok 1800 [
    [(1800,0x390203ab3bb2cedfbbc0)],
    [(1800,0x72001aa8fb0beda7bb5),(3600,0x3b220a2cea73b07ed9fbb4)],
    [(1800,0x73042b869afae0ed33ba6),(5400,0x1c81898badaed27ba5)],
    [(1800,0xe208df2887aa5ec93b90),(7200,0x3804857a9eec83b8f)],
    [(1800,0x1d849f24dd252eba3b6f),(9000,0x71219ea48eb8fb6d)],
    [(1800,0x7070e4839d2ea1fb35),(8069,0x281c0e9fbb32)],
    [(6269,0xe06e7ab3)]] (by decide +kernel)
private theorem pq337_1 : plan337.DiagAudit 12600 13364 1014612535675740045312 :=
  Page.packT101_ok 764 [
    [(4469,0x8d4)]] (by decide +kernel)
theorem audit337 : plan337.Audit 0 plan337.stop 25280592799590065469318912 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq337_0 pq337_1) (by decide +kernel)

def plan341 : Page := ⟨52000,17068,304246,6,6,40814128,1038,48254,2760,22,12,1108,909,10401⟩
private theorem pq341_0 : plan341.DiagAudit 0 12960 21587547271793778169574400 :=
  Page.packT101_ok 1440 [
    [(1440,0x7211dc8af28a7ab4ecdfba4)],
    [(1600,0x1c864f07c7a88ec67b95),(2880,0x1d05372783a7eec57b94)],
    [(1600,0x3836f219e252ebd3b82),(4320,0x390eee667a46ebbbb81)],
    [(1600,0x3b0ace573a0feb13b69),(5760,0x1c4a00eaf7b67)],
    [(1600,0x7031e3d79bcea1bb46),(7200,0x1c35b9a8e9f7b44)],
    [(1600,0x3837f88cfb15),(8640,0x4134e89bb12)],
    [(1600,0x70b6e6fbacc),(8429,0x126afac6)],
    [(1600,0x1c427a52),(6989,0x23a7a47)],
    [(5549,0x94a)]] (by decide +kernel)
private theorem pq341_1 : plan341.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit341 : plan341.Audit 0 plan341.stop 21587547271793778169574400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq341_0 pq341_1) (by decide +kernel)

def plan355 : Page := ⟨52000,17068,190523,33,40,40715528,1038,48254,2760,50,12,722,1067,5774⟩
private theorem pq355_0 : plan355.DiagAudit 0 8640 17079081183901877671641600 :=
  Page.packT101_ok 1440 [
    [(1440,0xed881a1c17ce0a89eb93b39)],
    [(1600,0x3b6099c10ce0e9f6a87b07),(2880,0x3b620a8a5bb03)],
    [(1600,0x1d801d5cadf2923ac0),(4320,0xec8848e7abb)],
    [(1600,0x1db035e2eb941e733a5c),(5760,0x3b126e3a53)],
    [(1600,0x1db073e4679c6),(7200,0xe23eb9b9)],
    [(8640,0x3b0bf)]] (by decide +kernel)
private theorem pq355_1 : plan355.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq355_2 : plan355.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq355_3 : plan355.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit355 : plan355.Audit 0 plan355.stop 17079081183901877671641600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq355_0 pq355_1) (Page.DiagAudit.append pq355_2 pq355_3)) (by decide +kernel)

def plan376 : Page := ⟨37000,12145,135564,33,40,44939479,1038,48254,2760,35,8,594,878,4108⟩
private theorem pq376_0 : plan376.DiagAudit 0 5500 2827871336420036840912000 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db0231b82e1c1ab53b2a)],
    [(1750,0x3b622538f4e55b86a27aef),(2200,0x3b144bba89fbaeb)],
    [(1750,0x1db1183c99f088ba9c),(3300,0x1cc8484fa96)],
    [(1750,0x76c1db901e63fa22),(4400,0x7125eba19)],
    [(5500,0x76c23b958)]] (by decide +kernel)
private theorem pq376_1 : plan376.DiagAudit 5500 8800 26248265006276467200 :=
  Page.packT101_ok 3300 [
    [(6646,0x801)]] (by decide +kernel)
private theorem pq376_2 : plan376.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit376 : plan376.Audit 0 plan376.stop 2827897584685043117379200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq376_0 (Page.DiagAudit.append pq376_1 pq376_2)) (by decide +kernel)

def plan377 : Page := ⟨37000,12145,138367,41,48,44916279,1038,48254,2760,40,12,567,1021,3375⟩
private theorem pq377_0 : plan377.DiagAudit 0 5500 3372475981911847307904000 :=
  Page.packT101_ok 1100 [
    [(1100,0xec1278bbe4bf88a73b15)],
    [(1750,0x1d8137153c97f091bad5),(2200,0x1d8888d3ace)],
    [(1750,0xec24392ee747a7b),(3300,0x7106e3a71)],
    [(1750,0x3b06be4b39f6),(4400,0xe441f9e7)],
    [(5500,0x3b10e)]] (by decide +kernel)
private theorem pq377_1 : plan377.DiagAudit 5500 8800 0 :=
  Page.packT101_ok 3300 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq377_2 : plan377.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit377 : plan377.Audit 0 plan377.stop 3372475981911847307904000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq377_0 (Page.DiagAudit.append pq377_1 pq377_2)) (by decide +kernel)

def plan380 : Page := ⟨37000,12145,173922,65,72,44846679,1038,48254,2760,50,9,397,902,2676⟩
private theorem pq380_0 : plan380.DiagAudit 0 5500 4682945701286379934110000 :=
  Page.packT101_ok 1100 [
    [(1100,0x76d810407947e014af3b07)],
    [(1750,0x1db10e9c61f059f829abac2),(2200,0x3b32416977abd)],
    [(1750,0x3b641bf8cde4bb992e7e3a61),(3300,0xec890797a59)],
    [(4400,0x1db224e39c5)],
    [(5500,0x1c0878d9)]] (by decide +kernel)
private theorem pq380_1 : plan380.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq380_2 : plan380.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq380_3 : plan380.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit380 : plan380.Audit 0 plan380.stop 4682945701286379934110000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq380_0 pq380_1) (Page.DiagAudit.append pq380_2 pq380_3)) (by decide +kernel)

def plan384 : Page := ⟨88021,28892,580000,1,1,36839341,1467,48284,3000,25,24,587,482,17605⟩
private theorem pq384_0 : plan384.DiagAudit 0 20400 511724905385314131695626944 :=
  Page.packT101_ok 3400 [
    [(2100,0x38028b3ad3edabbd6),(3400,0x2464f6887acdeda3bd5)],
    [(2100,0x3843707bfaa6ed43bce),(6800,0x3834f0783a9eed37bcd)],
    [(2100,0x40d8e67fa6aecb7bc3),(10200,0x70bbe633a5feca3bc2)],
    [(2100,0xe0a9d217ebe7bb1),(13600,0x2a207ebcbbb0)],
    [(2100,0x1c25799bea9fb94),(15293,0x21ab982ea73b92)],
    [(2100,0x70c6e84bb57),(11893,0x895e7efb52)]] (by decide +kernel)
private theorem pq384_1 : plan384.DiagAudit 20400 22622 1223596101421019715105024 :=
  Page.packT101_ok 2222 [
    [(8493,0x20efa79)]] (by decide +kernel)
theorem audit384 : plan384.Audit 0 plan384.stop 512948501486735151410731968 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq384_0 pq384_1) (by decide +kernel)

def plan395 : Page := ⟨88021,28892,470000,12,12,36807441,1467,48284,3000,43,24,800,657,17605⟩
private theorem pq395_0 : plan395.DiagAudit 0 20400 376976801801696706925555200 :=
  Page.packT101_ok 3400 [
    [(2100,0x7610bc86f0893ab2ece3ba7),(3400,0x760bbc757684baa7eccfba6)],
    [(2100,0x1d843f247e264ec0fb8d),(6800,0x1c1638ffe6a7a55ebf3b8b)],
    [(2100,0x3b088e4ff9faeae3b66),(10200,0x1c49e6eabbb63)],
    [(2100,0x38447a923b27),(13600,0x38147e8e7b23)],
    [(2100,0x7081e66babc),(15293,0x1260bab4)],
    [(2100,0x1c18f9eb),(11893,0x20cb9db)]] (by decide +kernel)
private theorem pq395_1 : plan395.DiagAudit 20400 22622 0 :=
  Page.packT101_ok 2222 [
    [(8493,0x1)]] (by decide +kernel)
theorem audit395 : plan395.Audit 0 plan395.stop 376976801801696706925555200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq395_0 pq395_1) (by decide +kernel)

def plan400 : Page := ⟨88021,28892,360000,17,17,36792941,1467,48284,3000,57,24,1101,903,17605⟩
private theorem pq400_0 : plan400.DiagAudit 0 17800 273729148110015885523415784 :=
  Page.packT101_ok 4450 [
    [(2200,0xec06b72b7e26debd7b6f),(4450,0x1c07b8a9e625eebbbb6d)],
    [(2200,0x3b094e4df9deea23b2d),(8900,0xec41c8e9f7b29)],
    [(2200,0x1c0ab8fee75fab5),(13350,0x762713aae)],
    [(2200,0x1c24f9c9),(15543,0x1c1b39bb)]] (by decide +kernel)
private theorem pq400_1 : plan400.DiagAudit 17800 22622 0 :=
  Page.packT101_ok 4822 [
    [(11093,0x800)]] (by decide +kernel)
theorem audit400 : plan400.Audit 0 plan400.stop 273729148110015885523415784 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq400_0 pq400_1) (by decide +kernel)

def plan405 : Page := ⟨88021,28892,320000,25,28,36761041,1467,48284,3000,72,48,800,903,12800⟩
private theorem pq405_0 : plan405.DiagAudit 0 15000 296068889325950650704998400 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c2c7991e9e7b58),(2500,0x1c203969e993b53)],
    [(2100,0x3815f28abb2e),(5000,0xe483bb27)],
    [(2100,0x709de70faf4),(7500,0x705ae67bae9)],
    [(2100,0x1c4e7a9f),(10000,0x1c41fa90)],
    [(2100,0x1c1dba22),(12500,0x20afa0b)],
    [(2100,0x7160),(15000,0x713a)]] (by decide +kernel)
private theorem pq405_1 : plan405.DiagAudit 15000 22500 0 :=
  Page.packT101_ok 7500 [
    [(13893,0x800)]] (by decide +kernel)
private theorem pq405_2 : plan405.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit405 : plan405.Audit 0 plan405.stop 296068889325950650704998400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq405_0 (Page.DiagAudit.append pq405_1 pq405_2)) (by decide +kernel)

def plan413 : Page := ⟨88021,28892,392000,57,60,36668241,1467,48284,3000,114,48,430,903,6878⟩
private theorem pq413_0 : plan413.DiagAudit 0 15000 456342086459297590949414400 :=
  Page.packT101_ok 2500 [
    [(2100,0x3809f153ca178a1fb29),(2500,0x3b075e4579bbe9c7b22)],
    [(2100,0x701be31f979e8cfaf1),(5000,0xec233947e85bae7)],
    [(2100,0x1c0978f0e713aa2),(7500,0x3b0ace66fa94)],
    [(10000,0x7016e44fa1f)],
    [(12500,0x7160)],
    [(15000,0x81d)]] (by decide +kernel)
private theorem pq413_1 : plan413.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq413_2 : plan413.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq413_3 : plan413.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit413 : plan413.Audit 0 plan413.stop 456342086459297590949414400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq413_0 pq413_1) (Page.DiagAudit.append pq413_2 pq413_3)) (by decide +kernel)

def plan420 : Page := ⟨88021,28892,442692,73,73,36630541,1467,48284,3000,129,48,304,723,6065⟩
private theorem pq420_0 : plan420.DiagAudit 0 12500 528538608874394854541822400 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82971b1cb1f4a27b1d),(2500,0x380cf14dc9bf69cfb16)],
    [(2100,0x3b050e3b398de8d7ae2),(5000,0x700ee2cb95be863ad8)],
    [(2100,0x1c13b905e717a8f),(7500,0x3b0c2e677a80)],
    [(10000,0x7007e3cfa00)],
    [(12500,0x713c)]] (by decide +kernel)
private theorem pq420_1 : plan420.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq420_2 : plan420.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq420_3 : plan420.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit420 : plan420.Audit 0 plan420.stop 528538608874394854541822400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq420_0 pq420_1) (Page.DiagAudit.append pq420_2 pq420_3)) (by decide +kernel)

def plan428 : Page := ⟨88021,28892,464231,81,90,49018430,1467,48284,3000,139,48,717,1806,5732⟩
private theorem pq428_0 : plan428.DiagAudit 0 13600 518065238948513697594996000 :=
  Page.packT101_ok 3400 [
    [(2100,0x3b07ee4439a7e913ae5),(3400,0x7608dc6ff08afadb)],
    [(2100,0xec147903e6efa7d),(6800,0x1c0278c5e65ba6f)],
    [(10200,0xec30f9c2)],
    [(13600,0x891)]] (by decide +kernel)
private theorem pq428_1 : plan428.DiagAudit 13600 20400 0 :=
  Page.packT101_ok 6800 [
    [(15293,0x1)]] (by decide +kernel)
private theorem pq428_2 : plan428.DiagAudit 20400 22622 0 :=
  Page.packT101_ok 2222 [
    []] (by decide +kernel)
theorem audit428 : plan428.Audit 0 plan428.stop 518065238948513697594996000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq428_0 (Page.DiagAudit.append pq428_1 pq428_2)) (by decide +kernel)

def plan433 : Page := ⟨75000,24618,447336,4,4,38942616,1467,48284,3000,27,24,500,410,15001⟩
private theorem pq433_0 : plan433.DiagAudit 0 17500 180984254832894756408921600 :=
  Page.packT101_ok 2500 [
    [(2100,0x380e5e69ba6aeca3bbd),(2500,0x70c7e64ba5fec93bbc)],
    [(2100,0xe117da31ec13bb0),(5000,0x7066e513a24ebfbbaf)],
    [(2100,0x104079eaeb5bb9f),(7500,0x391d9eb3bb9e)],
    [(2100,0x1c23398fea63b87),(10000,0x2193978ea3bb85)],
    [(2100,0x7114e90bb63),(12500,0x70f5e8cfb60)],
    [(2100,0x861e70fb27),(12119,0x82fe6b3b22)],
    [(2100,0x1c3abab5),(9619,0x22ffaa9)]] (by decide +kernel)
private theorem pq433_1 : plan433.DiagAudit 17500 19275 129815958724649816755200 :=
  Page.packT101_ok 1775 [
    [(7119,0x957)]] (by decide +kernel)
theorem audit433 : plan433.Audit 0 plan433.stop 181114070791619406225676800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq433_0 pq433_1) (by decide +kernel)

def plan434 : Page := ⟨75000,24618,443076,5,5,38939716,1467,48284,3000,30,24,600,492,15001⟩
private theorem pq434_0 : plan434.DiagAudit 0 17500 169605952589767154627371200 :=
  Page.packT101_ok 2500 [
    [(2100,0x388e1e677a5eec67bb1),(2500,0xe0627a52ec53bb0)],
    [(2100,0xe105d221ebcbba1),(5000,0x1c2212ebafba0)],
    [(2100,0x103bf9d5eafbb8c),(7500,0x381c2eadbb8b)],
    [(2100,0x1c1cb973e9ebb6f),(10000,0x415be9bfb6c)],
    [(2100,0x70f0e873b43),(12500,0x70cee833b3f)],
    [(2100,0x82ee647afa),(12119,0x1c5dfaf4)],
    [(2100,0x2297a73),(9619,0x21d3a65)]] (by decide +kernel)
private theorem pq434_1 : plan434.DiagAudit 17500 19275 54845719702014630960000 :=
  Page.packT101_ok 1775 [
    [(7119,0x8e3)]] (by decide +kernel)
theorem audit434 : plan434.Audit 0 plan434.stop 169660798309469169258331200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq434_0 pq434_1) (by decide +kernel)

def plan440 : Page := ⟨75000,24618,426035,11,11,38922316,1467,48284,3000,34,24,682,560,15001⟩
private theorem pq440_0 : plan440.DiagAudit 0 17500 181636017495753423794630400 :=
  Page.packT101_ok 2500 [
    [(2100,0xec22b92fe75fa83eca3bae),(2500,0x382e70703a75ec8bbad)],
    [(2100,0x7018bd23debebb9b),(5000,0x1c2a2cebcbb99)],
    [(2100,0x703ee4439e4eaf7b80),(7500,0x2c1ceeacfb7d)],
    [(2100,0x1c1f7970e9abb58),(10000,0x1c12b952e973b54)],
    [(2100,0x70d0e7d3b1a),(12500,0xea77fb15)],
    [(2100,0x1c50fab4),(12119,0x1c48faaa)],
    [(2100,0x20439f6),(9619,0x71e2)]] (by decide +kernel)
private theorem pq440_1 : plan440.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    [(7119,0x1)]] (by decide +kernel)
theorem audit440 : plan440.Audit 0 plan440.stop 181636017495753423794630400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq440_0 pq440_1) (by decide +kernel)

def plan487 : Page := ⟨52000,17068,244430,65,68,40634328,1467,48284,3000,71,24,236,534,3761⟩
private theorem pq487_0 : plan487.DiagAudit 0 7200 34097103526960623464870400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d838f1e3cba74a23b13)],
    [(1800,0x3b048e37f97be87bac5),(3600,0x3b0480fabb)],
    [(1800,0x1c02b8c4e613a4f),(5400,0x707be573a3f)],
    [(7200,0x1c14f977)]] (by decide +kernel)
private theorem pq487_1 : plan487.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq487_2 : plan487.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq487_3 : plan487.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit487 : plan487.Audit 0 plan487.stop 34097103526960623464870400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq487_0 pq487_1) (Page.DiagAudit.append pq487_2 pq487_3)) (by decide +kernel)

def plan489 : Page := ⟨52000,17068,261528,73,76,40611128,1467,48284,3000,76,24,180,427,3583⟩
private theorem pq489_0 : plan489.DiagAudit 0 7200 32804098419102156273162240 :=
  Page.packT101_ok 1440 [
    [(1440,0x76031c47f211cc272a27b0d)],
    [(1600,0x3b088e44b9a1e8dfacf),(2880,0x7606bc667687bac6)],
    [(1600,0xec1f7920e727a7a),(4320,0x72069fa6d)],
    [(2338,0x7036e4139ee),(5760,0xe24079ee)],
    [(7200,0x201392e)]] (by decide +kernel)
private theorem pq489_1 : plan489.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq489_2 : plan489.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq489_3 : plan489.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit489 : plan489.Audit 0 plan489.stop 32804098419102156273162240 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq489_0 pq489_1) (Page.DiagAudit.append pq489_2 pq489_3)) (by decide +kernel)

def plan495 : Page := ⟨37000,12145,222788,3,4,45043879,1467,48284,3000,13,12,370,304,7401⟩
private theorem pq495_0 : plan495.DiagAudit 0 8640 5037191594494494342284160 :=
  Page.packT101_ok 1440 [
    [(1440,0xe11de234ec1bbb1)],
    [(1600,0x818e4039eaeb5bb9f),(2880,0x389daeb3fb9e)],
    [(1600,0x1c21798bea5bb86),(4320,0x4176ea33b84)],
    [(1600,0x7109e8efb60),(5760,0x70ece8bbb5d)],
    [(1600,0x849e6cfb20),(6386,0x81ae67bb1b)],
    [(1600,0x232faa5),(4946,0x228ba99)]] (by decide +kernel)
private theorem pq495_1 : plan495.DiagAudit 8640 9509 2506019961834222558912 :=
  Page.packT101_ok 869 [
    [(3506,0x913)]] (by decide +kernel)
theorem audit495 : plan495.Audit 0 plan495.stop 5039697614456328564843072 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq495_0 pq495_1) (by decide +kernel)

def plan502 : Page := ⟨37000,12145,134513,21,24,44985879,1467,48284,3000,27,12,485,460,6406⟩
private theorem pq502_0 : plan502.DiagAudit 0 7200 3118833510311758738949520 :=
  Page.packT101_ok 1800 [
    [(1800,0x380bbe56b9fdea8fb41)],
    [(1800,0xec22394ee86bae8),(3600,0x706823ae2)],
    [(1800,0x7034e4eba4a),(5400,0x1c473a3f)],
    [(1800,0x7112),(6746,0x8fb)]] (by decide +kernel)
private theorem pq502_1 : plan502.DiagAudit 7200 9509 0 :=
  Page.packT101_ok 2309 [
    [(4946,0x1)]] (by decide +kernel)
theorem audit502 : plan502.Audit 0 plan502.stop 3118833510311758738949520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq502_0 pq502_1) (by decide +kernel)

def plan506 : Page := ⟨37000,12145,158946,49,56,44893079,1467,48284,3000,45,24,203,380,3244⟩
private theorem pq506_0 : plan506.DiagAudit 0 5500 5077039545498029895244800 :=
  Page.packT101_ok 1100 [
    [(1100,0x1c1d3948e89bb09)],
    [(1750,0x70c7e707ac7),(2200,0xe0663aba)],
    [(1750,0x7019e4e7a6a),(3300,0x1c407a57)],
    [(1807,0x1c1d79df),(4400,0x209b9c7)],
    [(5500,0x70e5)]] (by decide +kernel)
private theorem pq506_1 : plan506.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq506_2 : plan506.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq506_3 : plan506.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit506 : plan506.Audit 0 plan506.stop 5077039545498029895244800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq506_0 pq506_1) (Page.DiagAudit.append pq506_2 pq506_3)) (by decide +kernel)

def plan515 : Page := ⟨88021,28892,525000,4,4,36830641,5473,48752,4404,32,48,3521,2890,17605⟩
private theorem pq515_0 : plan515.DiagAudit 0 16000 1429723772311151047782912000 :=
  Page.packT101_ok 16000 [
    [(16000,0x209fa06eba3bc0)]] (by decide +kernel)
private theorem pq515_1 : plan515.DiagAudit 16000 22622 80506034810643457330347648 :=
  Page.packT101_ok 6622 [
    [(12893,0x21dfb09)]] (by decide +kernel)
theorem audit515 : plan515.Audit 0 plan515.stop 1510229807121794505113259648 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq515_0 pq515_1) (by decide +kernel)

def plan517 : Page := ⟨88021,28892,515000,6,6,36824841,5473,48752,4404,38,48,3521,2890,17605⟩
private theorem pq517_0 : plan517.DiagAudit 0 16000 1443678593111480721513984000 :=
  Page.packT101_ok 16000 [
    [(16000,0x20b79e2eb3fbad)]] (by decide +kernel)
private theorem pq517_1 : plan517.DiagAudit 16000 22622 59838702459009150081613824 :=
  Page.packT101_ok 6622 [
    [(12893,0x2043ab0)]] (by decide +kernel)
theorem audit517 : plan517.Audit 0 plan517.stop 1503517295570489871595597824 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq517_0 pq517_1) (by decide +kernel)

def plan526 : Page := ⟨88021,28892,380000,15,15,36798741,5473,48752,4404,53,48,3521,2890,17605⟩
private theorem pq526_0 : plan526.DiagAudit 0 12000 807393861867539508183072000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c103978ea33b7d)]] (by decide +kernel)
private theorem pq526_1 : plan526.DiagAudit 12000 22622 134621617313577793089477888 :=
  Page.packT101_ok 10622 [
    [(16893,0x20dba5f)]] (by decide +kernel)
theorem audit526 : plan526.Audit 0 plan526.stop 942015479181117301272549888 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq526_0 pq526_1) (by decide +kernel)

def plan548 : Page := ⟨88021,28892,442692,73,73,36630541,5473,48752,4404,129,48,1213,2890,6065⟩
private theorem pq548_0 : plan548.DiagAudit 0 16800 1485128642373357274641600000 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d815f179ca7faa0fb1b)],
    [(16800,0x1c2779c4)]] (by decide +kernel)
private theorem pq548_1 : plan548.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit548 : plan548.Audit 0 plan548.stop 1485128642373357274641600000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq548_0 pq548_1) (by decide +kernel)

def plan553 : Page := ⟨88021,28892,456154,78,78,36616041,5473,48752,4404,135,48,1170,2890,5849⟩
private theorem pq553_0 : plan553.DiagAudit 0 16800 1566658862960692592591539200 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d81ef193cabf8a07b15)],
    [(16800,0x1c25f9b6)]] (by decide +kernel)
private theorem pq553_1 : plan553.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit553 : plan553.Audit 0 plan553.stop 1566658862960692592591539200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq553_0 pq553_1) (by decide +kernel)

def plan556 : Page := ⟨88021,28892,464231,81,90,49018430,5473,48752,4404,139,48,1147,2890,5732⟩
private theorem pq556_0 : plan556.DiagAudit 0 16800 1317909705486488471465337600 :=
  Page.packT101_ok 8400 [
    [(8400,0x760bfc7d708f7ae2)],
    [(16800,0x1c03b94b)]] (by decide +kernel)
private theorem pq556_1 : plan556.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit556 : plan556.Audit 0 plan556.stop 1317909705486488471465337600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq556_0 pq556_1) (by decide +kernel)

def plan559 : Page := ⟨75000,24618,472899,2,2,38948416,5473,48752,4404,24,48,3001,2462,15001⟩
private theorem pq559_0 : plan559.DiagAudit 0 12000 510778860621851024121600000 :=
  Page.packT101_ok 12000 [
    [(12000,0x96deb5bbc8)]] (by decide +kernel)
private theorem pq559_1 : plan559.DiagAudit 12000 19275 112807014489086996179946880 :=
  Page.packT101_ok 7275 [
    [(12619,0x2337b65)]] (by decide +kernel)
theorem audit559 : plan559.Audit 0 plan559.stop 623585875110938020301546880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq559_0 pq559_1) (by decide +kernel)

def plan576 : Page := ⟨75000,24618,272662,25,28,38873016,5473,48752,4404,61,48,2182,2462,10907⟩
private theorem pq576_0 : plan576.DiagAudit 0 16800 402433747535687227516614528 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c00f91ae8e7b4f)],
    [(16219,0x2017a15)]] (by decide +kernel)
private theorem pq576_1 : plan576.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    [(7819,0x1)]] (by decide +kernel)
theorem audit576 : plan576.Audit 0 plan576.stop 402433747535687227516614528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq576_0 pq576_1) (by decide +kernel)

def plan577 : Page := ⟨75000,24618,272662,29,32,38861416,5473,48752,4404,66,48,1881,2462,9403⟩
private theorem pq577_0 : plan577.DiagAudit 0 16800 431880417425638310376304512 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c08f92ce8f3b46)],
    [(16219,0x71f3)]] (by decide +kernel)
private theorem pq577_1 : plan577.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    [(7819,0x1)]] (by decide +kernel)
theorem audit577 : plan577.Audit 0 plan577.stop 431880417425638310376304512 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq577_0 pq577_1) (by decide +kernel)

def plan584 : Page := ⟨75000,24618,365325,69,72,38745416,5473,48752,4404,107,48,1059,2462,5295⟩
private theorem pq584_0 : plan584.DiagAudit 0 16800 844067650681651666892267520 :=
  Page.packT101_ok 8400 [
    [(8400,0xe073c75f8977b17)],
    [(16219,0x713e)]] (by decide +kernel)
private theorem pq584_1 : plan584.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit584 : plan584.Audit 0 plan584.stop 844067650681651666892267520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq584_0 pq584_1) (by decide +kernel)

def plan590 : Page := ⟨75000,24618,395557,81,90,49018430,5473,48752,4404,118,48,977,2462,4884⟩
private theorem pq590_0 : plan590.DiagAudit 0 16800 823050258899881146791779584 :=
  Page.packT101_ok 8400 [
    [(8400,0xec2b7964e88fae4)],
    [(16219,0x8bd)]] (by decide +kernel)
private theorem pq590_1 : plan590.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit590 : plan590.Audit 0 plan590.stop 823050258899881146791779584 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq590_0 pq590_1) (by decide +kernel)

def plan597 : Page := ⟨52000,17068,304246,6,6,40814128,5473,48752,4404,22,48,2081,1707,10401⟩
private theorem pq597_0 : plan597.DiagAudit 0 8400 102414961807759245457612800 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c8ebba6)]] (by decide +kernel)
private theorem pq597_1 : plan597.DiagAudit 8400 13364 16300773099922380645058560 :=
  Page.packT101_ok 4964 [
    [(8669,0xae3)]] (by decide +kernel)
theorem audit597 : plan597.Audit 0 plan597.stop 118715734907681626102671360 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq597_0 pq597_1) (by decide +kernel)

def plan624 : Page := ⟨37000,12145,218584,5,6,45038079,5473,48752,4404,15,24,1481,1215,7401⟩
private theorem pq624_0 : plan624.DiagAudit 0 6200 16449859150588097844480000 :=
  Page.packT101_ok 6200 [
    [(6200,0x8f8eab7ba1)]] (by decide +kernel)
private theorem pq624_1 : plan624.DiagAudit 6200 9509 1578192438409116442951680 :=
  Page.packT101_ok 3309 [
    [(5946,0x72c0)]] (by decide +kernel)
theorem audit624 : plan624.Audit 0 plan624.stop 18028051588997214287431680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq624_0 pq624_1) (by decide +kernel)

def plan629 : Page := ⟨37000,12145,151328,17,20,44997479,5473,48752,4404,24,12,1481,1215,7401⟩
private theorem pq629_0 : plan629.DiagAudit 0 6200 14141973400210048358534400 :=
  Page.packT101_ok 6200 [
    [(6200,0x3b0abe65ba43eb23b59)]] (by decide +kernel)
private theorem pq629_1 : plan629.DiagAudit 6200 9509 46239223962926272536576 :=
  Page.packT101_ok 3309 [
    [(5946,0x70d0)]] (by decide +kernel)
theorem audit629 : plan629.Audit 0 plan629.stop 14188212624172974631070976 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq629_0 pq629_1) (by decide +kernel)

def plan633 : Page := ⟨37000,12145,138367,41,48,44916279,5473,48752,4404,40,24,675,1215,3375⟩
private theorem pq633_0 : plan633.DiagAudit 0 8900 15490872481863039585878880 :=
  Page.packT101_ok 4450 [
    [(2200,0x3817f2873b16),(4450,0x70f7e81bb10)],
    [(7696,0x7102)]] (by decide +kernel)
private theorem pq633_1 : plan633.DiagAudit 8900 9509 0 :=
  Page.packT101_ok 609 [
    []] (by decide +kernel)
theorem audit633 : plan633.Audit 0 plan633.stop 15490872481863039585878880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq633_0 pq633_1) (by decide +kernel)

def plan636 : Page := ⟨37000,12145,173922,65,72,44846679,5473,48752,4404,50,48,536,1215,2676⟩
private theorem pq636_0 : plan636.DiagAudit 0 7500 17924326587305934772229760 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c5ebb10),(2500,0x1c517b03)],
    [(2100,0x206fa54),(5000,0x7236)],
    [(7146,0x80b)]] (by decide +kernel)
private theorem pq636_1 : plan636.DiagAudit 7500 9509 0 :=
  Page.packT101_ok 2009 [
    []] (by decide +kernel)
theorem audit636 : plan636.Audit 0 plan636.stop 17924326587305934772229760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq636_0 pq636_1) (by decide +kernel)

def plan639 : Page := ⟨37000,12145,207235,91,100,48989430,5473,48752,4404,62,48,456,1215,2278⟩
private theorem pq639_0 : plan639.DiagAudit 0 6800 27309182558011908435417600 :=
  Page.packT101_ok 3400 [
    [(2100,0x81de5dbae1),(3400,0x1c4ffad2)],
    [(6800,0x951)]] (by decide +kernel)
private theorem pq639_1 : plan639.DiagAudit 6800 9509 0 :=
  Page.packT101_ok 2709 [
    [(5346,0x1)]] (by decide +kernel)
theorem audit639 : plan639.Audit 0 plan639.stop 27309182558011908435417600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq639_0 pq639_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
