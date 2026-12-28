import ProximityPrize.SubmissionLower.Iris7112
import ProximityPrize.SubmissionLower.QuinticCurve
import ProximityPrize.SubmissionLower.QuinticGrid0
import ProximityPrize.SubmissionLower.QuinticGrid2
import ProximityPrize.SubmissionLower.QuinticGrid4

set_option linter.all false
set_option Elab.async false

section UnitQuinticGrid6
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
end UnitQuinticGrid6

section UnitQuinticGrid7
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan4 : Page := ⟨88021,28892,520000,5,5,37766396,1038,46438,2910,35,3,388,318,17605⟩
private theorem pq4_0 : plan4.DiagAudit 0 21320 225258583253842983463524120 :=
  Page.packT101_ok 820 [
    [(820,0xedb6db6c4925025024a0490890884422494494522914e9fbb4)],
    [(1450,0x3b6db6db044224224221040a0492502510c228a2c96e8fbb0),(1640,0x76db6db124a05028128a4741040a0504114120c94922e8bbb0)],
    [(1450,0xedb6db645024a04a04924844221044925144a48a4e7bbac),(2460,0x3b6db6c1044908908824921124224a09048a2924e7bbac)],
    [(1450,0x3b6db6d9041108908208140924924a0894514914e67ba8),(3280,0x76db6db060925024920a04a04941045128a4526e67ba7)],
    [(1450,0x76db6db12492492492490820820822494894922e4fba3),(4100,0x1db6db60504420882110884110892512914594e4fba3)],
    [(1450,0x1db6db6c8141041028124924844925048a2922e37b9e),(4920,0x3b6db6c89211248249461ba24924928929148b4e37b9d)],
    [(1450,0x76db6d9044844908841024a04928228a2924e1fb98),(5740,0x1db6db124940908205025024a08944b25a2e1bb98)],
    [(1450,0x1db6db62492492492484102814424124522dffb92),(6560,0x76db6c8141024208841028208945148b4dffb91)],
    [(1450,0x76db6c4940a0502492484104492896516de3b8b),(7380,0x76db6d8a21097e8924844208844944a48b4ddfb8a)],
    [(1450,0xedb6db02820820812492422114122916dbfb83),(8200,0x3b6db608204924224908844944a4532dbbb83)],
    [(1450,0x3b6db6c5108841028124844925148b2d97b7b),(9020,0xedb6d9024924924908844928a2926d97b7a)],
    [(1450,0xedb6d8a0884420812490892512ca4d6bb71),(9840,0x3b6db62422492492110892514916d6bb71)],
    [(1450,0x3b6db628208840a04844224a28b4d3bb66),(10660,0xedb6c504484490884110912932d37b66)],
    [(1450,0xedb6d814102812490820892ca4d03b5a),(11480,0x3b6db125108208205028948a6d03b5a)],
    [(1450,0x3b6db228124924828125048a4cc7b4d),(12300,0xedb6c8925024924924a28b4cc3b4c)],
    [(1450,0xedb6c110890812490824194c7fb3d),(13120,0x3b6d8928844208205128b2c7bb3d)],
    [(1450,0x3b6db125024908124928a4c2fb2b),(13940,0xedb628224924221128a4c2bb2b)],
    [(1450,0xedb6c504092482502522bcfb16),(14760,0x3b6d8a2492490822524bcbb15)],
    [(1450,0x3b6db140a04204924a4b63afd),(14133,0xedb628224220a08a4b5bafc)],
    [(1450,0xedb64422482482822adfae0),(13313,0x3b6c5124924908a2ad7adf)],
    [(1450,0x1db6d9142b7a2090820a3fabc),(12493,0xedb14492422112a37abb)],
    [(1450,0x1db6db6410aae886724d1f482fa3f),(11673,0x3b6cc92502112973a8e)],
    [(1995,0x3b6db6c49159c8064f9cf),(10853,0x3b6250409287ba55)],
    [(2600,0x76db6c835723c3934),(10033,0x3892810737a0b)],
    [(2600,0x1),(9213,0xe482257b9a3)],
    [(8393,0xa42d7907)]] (by decide +kernel)
private theorem pq4_1 : plan4.DiagAudit 21320 22622 0 :=
  Page.packT101_ok 1302 [
    [(7573,0x1)]] (by decide +kernel)
theorem audit4 : plan4.Audit 0 plan4.stop 225258583253842983463524120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq4_0 pq4_1) (by decide +kernel)

def plan5 : Page := ⟨88021,28892,515000,6,6,37763496,1038,46438,2910,38,3,403,330,17605⟩
private theorem pq5_0 : plan5.DiagAudit 0 21320 211101581534978400741116940 :=
  Page.packT101_ok 820 [
    [(820,0xedb6db6c1041108841108140924924940a24a25148a4e77baa)],
    [(1450,0x3b6db6d8924924a04924921108841041128228a2914e63ba6),(1640,0x76db6db608844224221024224221124944945148b2e5fba5)],
    [(1450,0x76db6db628208841108204a04924924941144a4522e4bba1),(2460,0x1db6db6c492492502490502494092820c22522914e4bba1)],
    [(1450,0x1db6db6d8844a04924908908208141044945148a2e33b9c),(3280,0x76db6db028208841021108841041125128a2924e33b9b)],
    [(1450,0x76db6db140a08205028124924224225125148a4e1bb96),(4100,0x1db6db6c8921124904924924844a0514192924e1bb96)],
    [(1450,0x1db6db6c112112484420814092494112522594dffb90),(4920,0x76db6d8924a04921028140928141144a4524dffb90)],
    [(1450,0x76db6db225024924924841040a08928948b2ddfb89),(5740,0x1db6db640a21021108841041044944a4524ddfb89)],
    [(1450,0x1db6db624a05040a04924841108928a2594dbfb82),(6560,0x76db6d8221104844921108908a0912986dbfb82)],
    [(1450,0x76db6d9041108208140921124928948a4d9bb7a),(7380,0xedb6db224204925021124844a0906524d97b79)],
    [(1450,0x1db6db60884490820812492492894524d73b71),(8200,0x3b6db6c4825024940921124a08a28b4d6fb70)],
    [(1450,0x3b6db6c884492110820492492824522d43b67),(9020,0xedb6db024925024924924928948a6d43b66)],
    [(1450,0xedb6db22112484420492492506194d13b5c),(9840,0x3b6db60892492492492492512924d0fb5b)],
    [(1450,0x3b6db6c8224221040924224a0c96cdbb4f),(10660,0xedb6d9044924908908844a28a4cd7b4f)],
    [(1450,0xedb6d9041041028044221128a4c9bb41),(11480,0x3b6db625044221041028928b2c97b41)],
    [(1450,0x3b6db645025024841024a0914c53b31),(12300,0xedb6c5124a04a04844a0c34c4fb30)],
    [(1450,0xedb6d822112102492104514c03b1f),(13120,0x3b6db24104420820504516bffb1e)],
    [(1450,0x3b6db62494084412492512ba3b0a),(13940,0xedb6c822112484104514b9fb09)],
    [(1450,0xedb6d8a04a01104924a2b37af1),(14760,0x76db12892422104186b33af0)],
    [(1450,0x3b6db12492104673a2114abbad4),(14133,0x1db6c904104092822ab3ad4)],
    [(1450,0x1db6d904412482494a27ab2),(13313,0x76db12892110512a1bab1)],
    [(1450,0x76db64420490492973a89),(12493,0x1db6cc208204a0967a88)],
    [(1450,0xedb6db220900993e71f9fd),(11673,0xedb3088410288ba55)],
    [(1995,0xedb6db20466f250f97f),(10853,0x76cc22420777a15)],
    [(2600,0xedb6d9049e2378d3),(10033,0x7228146139c1)],
    [(2600,0x1),(9213,0x38a042394f)],
    [(8393,0x21338a0)]] (by decide +kernel)
private theorem pq5_1 : plan5.DiagAudit 21320 22622 0 :=
  Page.packT101_ok 1302 [
    [(7573,0x1)]] (by decide +kernel)
theorem audit5 : plan5.Audit 0 plan5.stop 211101581534978400741116940 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq5_0 pq5_1) (by decide +kernel)

def plan21 : Page := ⟨88021,28892,320000,25,28,37699696,1038,46438,2910,72,12,867,979,12800⟩
private theorem pq21_0 : plan21.DiagAudit 0 16200 164230601291439150952623744 :=
  Page.packT101_ok 1800 [
    [(1800,0xedb640820821b8c6bb50)],
    [(1800,0x3b6d8904004b6bd3b32),(3600,0x1db6c4417187c828babc3b30)],
    [(1800,0x76d90248bf0418b17b0b),(5400,0x76d807f0afc904b6affb09)],
    [(1800,0x1db6085770014a27ad9),(7200,0x76d8b00a4a0bad7)],
    [(1800,0x3b6c08d7e0c3f28f7a99),(9000,0x1db644848d3a95)],
    [(1800,0x76d822f2437972e76ba44),(10800,0x3b64895fe73ba3f)],
    [(1800,0x76d80dfe55b9d0),(12600,0x1db2051b9c9)],
    [(1800,0x3b6227792d),(14400,0x76c21b923)],
    [(14493,0x3b024)]] (by decide +kernel)
private theorem pq21_1 : plan21.DiagAudit 16200 21600 0 :=
  Page.packT101_ok 5400 [
    [(12693,0x1)]] (by decide +kernel)
private theorem pq21_2 : plan21.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit21 : plan21.Audit 0 plan21.stop 164230601291439150952623744 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq21_0 (Page.DiagAudit.append pq21_1 pq21_2)) (by decide +kernel)

def plan24 : Page := ⟨88021,28892,325833,37,40,37664896,1038,46438,2910,89,24,990,1622,8807⟩
private theorem pq24_0 : plan24.DiagAudit 0 14400 222160681745201311217546400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db0237b8347d270eb5fb39)],
    [(1800,0x3b0101c7572adce278a9bb15),(3600,0x76c05e7259d220ea6fb11)],
    [(1800,0xec041f1f3cb8f29abae8),(5400,0x1d825718dca5fa977ae3)],
    [(1800,0x1d8087e433993e87faae),(7200,0x7608fc6e7483baa7)],
    [(1800,0x76c233924e703a61),(9000,0x1d98fce6a7a58)],
    [(1994,0x3b089e4f39f5),(10800,0x7624979ef)],
    [(12600,0xec1b795d)],
    [(14400,0x7085)]] (by decide +kernel)
private theorem pq24_1 : plan24.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq24_2 : plan24.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq24_3 : plan24.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit24 : plan24.Audit 0 plan24.stop 222160681745201311217546400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq24_0 pq24_1) (Page.DiagAudit.append pq24_2 pq24_3)) (by decide +kernel)

def plan28 : Page := ⟨88021,28892,388000,53,56,37618496,1038,46438,2910,112,24,848,1671,7321⟩
private theorem pq28_0 : plan28.DiagAudit 0 14400 275489677732352185814688000 :=
  Page.packT101_ok 1800 [
    [(1800,0xed81191c8cf070798b1fb1c)],
    [(1800,0x1db10cfc5ff05d784a4faf3),(3600,0x3b6223f8ece52f8aa23aef)],
    [(1800,0x3b60a7c5af233cbff2953ac0),(5400,0x1d807ee39f94917aba)],
    [(1800,0xed88a9e46798de813a7e),(7200,0x3b60d1c74f27c7a76)],
    [(1800,0x3b018e25f919e67ba27),(9000,0xed98efe617a1d)],
    [(10800,0x7643db9a6)],
    [(12600,0x1c0ab8ff)],
    [(14400,0x800)]] (by decide +kernel)
private theorem pq28_1 : plan28.DiagAudit 14400 19800 0 :=
  Page.packT101_ok 5400 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq28_2 : plan28.DiagAudit 19800 21600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq28_3 : plan28.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit28 : plan28.Audit 0 plan28.stop 275489677732352185814688000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq28_0 pq28_1) (Page.DiagAudit.append pq28_2 pq28_3)) (by decide +kernel)

def plan36 : Page := ⟨88021,28892,442692,73,73,37569196,1038,46438,2910,129,24,646,1536,6065⟩
private theorem pq36_0 : plan36.DiagAudit 0 12600 355147371802398119487112800 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d81042394fe016b27b14)],
    [(1800,0xed8860e47d7291c02a57aea),(3600,0x1db0032f91de5c7a6a27ae5)],
    [(1800,0x1db0125c747281ccd72957ab4),(5400,0x76d88b3e43b8691baae)],
    [(1800,0x3b621c78d2e4d799ae80fa6f),(7200,0x1db02ce24f907c3a67)],
    [(9000,0x3b6023c42f260ba09)],
    [(10800,0x7623b798b)],
    [(12600,0x205f8d8)]] (by decide +kernel)
private theorem pq36_1 : plan36.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq36_2 : plan36.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq36_3 : plan36.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit36 : plan36.Audit 0 plan36.stop 355147371802398119487112800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq36_0 pq36_1) (Page.DiagAudit.append pq36_2 pq36_3)) (by decide +kernel)

def plan41 : Page := ⟨88021,28892,456154,78,78,37554696,1038,46438,2910,135,24,560,1381,5849⟩
private theorem pq41_0 : plan41.DiagAudit 0 14400 343456025000321219840398080 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c80044b833dc86b17b0e)],
    [(1600,0x3b6c0ef9197c8a72bfc04a73aec),(2880,0xed81143c13be62ba6a43ae7)],
    [(1600,0xed8018fc8bf2d3cdef29afac3),(4320,0x1db608dc0ece50786977abd)],
    [(1600,0x1db0030b91ae5d39d1e8c3a91),(5760,0xed808ee3ab94883a8a)],
    [(1600,0x3b6c16f8bbe477982e7a7a54),(7200,0x1db01be20782757a4b)],
    [(8640,0x3b6013c3df05e79fd)],
    [(10080,0x760413999)],
    [(11520,0x1c1ab916)],
    [(12960,0x860)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq41_1 : plan41.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq41_2 : plan41.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq41_3 : plan41.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit41 : plan41.Audit 0 plan41.stop 343456025000321219840398080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq41_0 pq41_1) (Page.DiagAudit.append pq41_2 pq41_3)) (by decide +kernel)

def plan53 : Page := ⟨75000,24618,432425,8,8,39400344,1038,46438,2910,34,3,484,398,15001⟩
private theorem pq53_0 : plan53.DiagAudit 0 17600 96517511547704345937032964 :=
  Page.packT101_ok 1100 [
    [(1100,0x76db6db64112112110814092492494112912ca6e53ba3)],
    [(1750,0x3b6db6d9044844844205024924924a28a2924e2bb9b),(2200,0x1db6db604925024928108924928928a4916e2bb9b)],
    [(1750,0x1db6db6c1044221040940224909044a48b2dffb92),(3300,0x76db6d8221124924921121124a2516524dffb92)],
    [(1750,0xedb6db02504102812484420822894924dcfb87),(4400,0x3b6db6c4a08844221040a08928a2ca6dcfb87)],
    [(1750,0x3b6db6c8925024908840925028a2924d97b7b),(5500,0x1db6db109025025024924944a2cb2d93b7b)],
    [(1750,0x1db6db641041040a04221044a2916d57b6d),(6600,0x76db6c5028844208205044a4526d53b6c)],
    [(1750,0xedb6d8224908905021124948b2d07b5c),(7700,0x3b6db14112112420822494924d03b5b)],
    [(1750,0x76db6c492112412492492922cabb48),(8800,0x1db6d8a0890884104112c98cabb47)],
    [(1750,0x1db6db14484102490820922c3fb30),(9900,0xedb644940a04924a0924c3bb2f)],
    [(1750,0xedb6d912492412484514bbbb12),(11000,0x76db128208204a08a4bb7b12)],
    [(1750,0x3b6db22490822f9d10514b1baee),(12100,0x3b6c5140924924a4b13aed)],
    [(1750,0x1db6d892869f4410822a4fac0),(12519,0x1db608a0484494a47abf)],
    [(1750,0x1db6c49408248294fa86),(11419,0xed992484422943a84)],
    [(1750,0xedb644920827fba37),(10319,0x76c8940907eba36)],
    [(9219,0xedb6449060f9c8)],
    [(2600,0xedb000),(8119,0xa433f921)]] (by decide +kernel)
private theorem pq53_1 : plan53.DiagAudit 17600 19275 0 :=
  Page.packT101_ok 1675 [
    [(7019,0x1)]] (by decide +kernel)
theorem audit53 : plan53.Audit 0 plan53.stop 96517511547704345937032964 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq53_0 pq53_1) (by decide +kernel)

def plan64 : Page := ⟨75000,24618,272662,25,28,39342344,1038,46438,2910,61,12,853,962,10907⟩
private theorem pq64_0 : plan64.DiagAudit 0 14400 70637555183171690248104960 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c88201a3e8bac27b4b)],
    [(1600,0x76d88244f9357cb8b8fb2d),(2880,0xedb0133c925a8ceb7bb2b)],
    [(1600,0xedb20486f2bfc96ad7b09),(4320,0x3b6c0c3a043aabfb06)],
    [(1600,0x3b6c0906e587869f7adb),(5760,0x1db324249d3ad8)],
    [(1600,0xed881fbcb1f28dbaa1),(7200,0x76c4848b3a9d)],
    [(1600,0x1db003c7965e773a55),(8640,0xed98073fa50)],
    [(1600,0xed80e2e5a39f2),(10080,0x3b2055f9eb)],
    [(1600,0x1db02fe33396c),(11520,0x7642d3962)],
    [(12960,0x1db09d)],
    [(11659,0x800)]] (by decide +kernel)
private theorem pq64_1 : plan64.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(10219,0x1)]] (by decide +kernel)
private theorem pq64_2 : plan64.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit64 : plan64.Audit 0 plan64.stop 70637555183171690248104960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq64_0 (Page.DiagAudit.append pq64_1 pq64_2)) (by decide +kernel)

def plan69 : Page := ⟨75000,24618,334011,57,60,39249544,1038,46438,2910,97,24,677,1424,5860⟩
private theorem pq69_0 : plan69.DiagAudit 0 11520 129992424392002767130344960 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b1031f925e61b96ad7b19)],
    [(1600,0x3b10d9c697275cd2f4a0faf2),(2880,0xec0d78a0e4378a9d7aed)],
    [(1600,0x1db01c3caa7091bac2),(4320,0x3b032e2a7848d3abb)],
    [(1600,0x1db073e3cb974e7efa85),(5760,0xec0bb92797a7c)],
    [(1600,0x76c1df907e673a37),(7200,0x3b12607a2c)],
    [(8640,0x7603fb9c3)],
    [(10080,0x1c133933)],
    [(11520,0x864)]] (by decide +kernel)
private theorem pq69_1 : plan69.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq69_2 : plan69.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq69_3 : plan69.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit69 : plan69.Audit 0 plan69.stop 129992424392002767130344960 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq69_0 pq69_1) (Page.DiagAudit.append pq69_2 pq69_3)) (by decide +kernel)

def plan70 : Page := ⟨75000,24618,339763,61,64,39237944,1038,46438,2910,99,24,604,1330,5570⟩
private theorem pq70_0 : plan70.DiagAudit 0 11520 141285614999151226590489600 :=
  Page.packT101_ok 1440 [
    [(1440,0xed8882e373938e65b98af3b1c)],
    [(1600,0x1db0107c737297cd9f4a2baf6),(2880,0xed80b5e47b9a9f3af0)],
    [(1600,0x7602138f2e58b9d6e937ac6),(4320,0x1db048e2f3868f3abf)],
    [(1600,0x1d8086e40797fe80ba89),(5760,0x76083c63f47b7a80)],
    [(1791,0x76c1fb90be677a35),(7200,0x1d98e3e623a30)],
    [(8640,0x76241b9c6)],
    [(10080,0x1c14f935)],
    [(11520,0x863)]] (by decide +kernel)
private theorem pq70_1 : plan70.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq70_2 : plan70.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq70_3 : plan70.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit70 : plan70.Audit 0 plan70.stop 141285614999151226590489600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq70_0 pq70_1) (Page.DiagAudit.append pq70_2 pq70_3)) (by decide +kernel)

def plan84 : Page := ⟨52000,17068,307199,5,5,41708751,1038,46438,2910,21,3,343,282,10401⟩
private theorem pq84_0 : plan84.DiagAudit 0 12400 14910507140016213757274160 :=
  Page.packT101_ok 620 [
    [(620,0x76db14112104090892594daae3bba6)],
    [(1240,0xedb64104104084420c349c4e1bba1)],
    [(1200,0x1db6d8a0812490814194a2adffb9a),(1860,0x76d9124a04924928a4db8dfbb9a)],
    [(1200,0x76db225021040924b2d48ddbb93),(2480,0xedb608844908209169b8dd7b93)],
    [(1200,0xedb62884412420896636db3b8c),(3100,0x1db6c4940a0492516956dafb8b)],
    [(1200,0xedb644943c3a2092496946d87b83),(3720,0x76d984422102832d48d87b83)],
    [(1200,0x3b6d8a08124204a2a28d57b79),(4340,0xedb144921041229c6d53b79)],
    [(1200,0xedb141104840949aad23b6e),(4960,0x1db62892422112daad1fb6e)],
    [(1200,0x1db628204904a0cc8ce3b61),(5580,0x76c504482822948cdfb61)],
    [(1200,0x3b6c8a04904225b6c9bb53),(6200,0xed9128124929aac97b52)],
    [(1200,0xedb208200928b8c4bb42),(6820,0x1db22884092938c43b41)],
    [(1200,0x1db60884012528bebb2e),(7440,0x76c4a0812538be3b2d)],
    [(1200,0x76c502412126b7bb17),(8060,0xed904484128b73b16)],
    [(1200,0x3b62821fdd17ce832af3afb),(8680,0x3b12882516aebafa)],
    [(1200,0x1db64480494a53ad8),(8389,0x7661104a4a47ad7)],
    [(1200,0x76cc1200498faae),(7769,0x1d8a209497faac)],
    [(1200,0x1db20080893a77),(7149,0x1d994483a087fa75)],
    [(1375,0x3b64580707a1b),(6529,0x764887f4737a2c)],
    [(5909,0x392056b9c7)],
    [(5289,0x162b392d)]] (by decide +kernel)
private theorem pq84_1 : plan84.DiagAudit 12400 13364 6499232757819035136 :=
  Page.packT101_ok 964 [
    [(4669,0x812)]] (by decide +kernel)
theorem audit84 : plan84.Audit 0 plan84.stop 14910513639248971576309296 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq84_0 pq84_1) (by decide +kernel)

def plan90 : Page := ⟨52000,17068,295384,11,11,41691351,1038,46438,2910,24,6,574,472,10401⟩
private theorem pq90_0 : plan90.DiagAudit 0 12400 16820661633025109025654960 :=
  Page.packT101_ok 620 [
    [(620,0x76c5104805a8c0fb3eedcfba2)],
    [(1240,0xed9024104b8bcbb30eda7b9b)],
    [(1200,0xedb22080836b7fb21ed7bb93),(1860,0xed803f0822dfd176b1ded73b93)],
    [(1200,0x3b608820152b10ed47b8a),(2480,0x3b60502136b13b0ced3fb8a)],
    [(1200,0x76c8200132afded0bb80),(3100,0x76c580518ab7af9ed03b80)],
    [(1200,0x3b640911e8d6f4aae8eccbb75),(3720,0x1db1408522e3ecc3b74)],
    [(1200,0xed8124d3926ad1ec83b68),(4340,0x3b16084e2cbec77b67)],
    [(1200,0x1d8a161c809ab6ec2fb59),(4960,0x766420a2b0ec23b58)],
    [(1200,0x1d911a1c984e6299ebcfb48),(5580,0x76c8826a92ebbfb46)],
    [(1200,0x1db212bc953e5277eb63b33),(6200,0xecc90926feb53b32)],
    [(1200,0x76c85bf0607b8ae3b1c),(6820,0xecc22ddda48ead3b1a)],
    [(1200,0x1d9005238aa53b00),(7440,0x76249aa3bafe)],
    [(1200,0x1d8120fcbdf69a7adf),(8060,0x7624b4fa98fadd)],
    [(1200,0x3b1175c9bf28dfab8),(8680,0x1cc848bfab5)],
    [(1200,0x3b05fe39b96fe7eba87),(8389,0x1cc66f27c7a84)],
    [(1200,0xec213919e6c7a4c),(7769,0x39105e697a47)],
    [(1200,0x388aee557a00),(7149,0xe251f9fa)],
    [(1375,0x700ce337987),(6529,0x1c32f996)],
    [(5909,0x1c07b90b)],
    [(5289,0x837)]] (by decide +kernel)
private theorem pq90_1 : plan90.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit90 : plan90.Audit 0 plan90.stop 16820661633025109025654960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq90_0 pq90_1) (by decide +kernel)

def plan92 : Page := ⟨52000,17068,259938,13,14,41682651,1038,46438,2910,27,6,493,405,10401⟩
private theorem pq92_0 : plan92.DiagAudit 0 11780 13593458797139450618181600 :=
  Page.packT101_ok 620 [
    [(620,0x3b6cc1249bf4026eb27ed7bb8f)],
    [(1240,0x76d822010516b63b17ed47b86)],
    [(1200,0x1db64480414e304ed0fb7b),(1860,0x3b6c092424eb00ed07b7b)],
    [(1200,0x1db6210ffe412e2f0eccfb70),(2480,0x76d910814eaebecc3b6f)],
    [(1200,0x76d892002dad9ec87b62),(3100,0xed992422aad4ec7bb61)],
    [(1200,0x76c8124db90a2c0ec33b53),(3720,0x1db324846abaec27b52)],
    [(1200,0xed8a169c805aa3ebd7b42),(4340,0x1db1449ef49a9cebc7b40)],
    [(1200,0x1db0433b92f5cbab6bb2d),(4960,0x76c5025a7beb5bb2c)],
    [(1200,0x76c4828dc9aaf3b16),(5580,0x764c66741255eadfb14)],
    [(1200,0xed90abe008a67afb),(6200,0x3b24036a4faf9)],
    [(1200,0x1db004c7929c3adb),(6820,0x7624889abad8)],
    [(1200,0x3b123b380907ab5),(7440,0xec8148ebab2)],
    [(1200,0x3b1045398ee82ba88),(8060,0x1d88280ba85)],
    [(1200,0x7622ff943e727a52),(8680,0x39906ffa4e)],
    [(1200,0x1d80e9e5efa11),(8389,0x7105bfa0c)],
    [(1200,0x3b07ce47b9c2),(7769,0xe243f9bc)],
    [(1200,0xec2a395f),(7149,0x1c257957)],
    [(1375,0x3b0bf),(6529,0x70d2)],
    [(5909,0x7017)]] (by decide +kernel)
private theorem pq92_1 : plan92.DiagAudit 11780 13364 0 :=
  Page.packT101_ok 1584 [
    [(5289,0x1)]] (by decide +kernel)
theorem audit92 : plan92.Audit 0 plan92.stop 13593458797139450618181600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq92_0 pq92_1) (by decide +kernel)

def plan108 : Page := ⟨52000,17068,274253,81,90,49018430,1038,46438,2910,82,10,456,1147,3386⟩
private theorem pq108_0 : plan108.DiagAudit 0 7200 22671195805095381847324800 :=
  Page.packT101_ok 1440 [
    [(1440,0x76db04207a1d3c80084a93add)],
    [(1600,0x3b6d90236392a5c0294fa95),(2880,0x3b6cca0486927a90)],
    [(1600,0x1db6c40c0e4a870797a32),(4320,0x1db6249075fa2c)],
    [(5760,0x76d9304df99c)],
    [(7200,0xec10f8c3)]] (by decide +kernel)
private theorem pq108_1 : plan108.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq108_2 : plan108.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq108_3 : plan108.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit108 : plan108.Audit 0 plan108.stop 22671195805095381847324800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq108_0 pq108_1) (Page.DiagAudit.append pq108_2 pq108_3)) (by decide +kernel)

def plan110 : Page := ⟨37000,12145,243805,1,2,45519007,1038,46438,2910,11,3,283,232,7401⟩
private theorem pq110_0 : plan110.DiagAudit 0 9280 3550773847264517094171000 :=
  Page.packT101_ok 290 [
    [(290,0xed8208108229d8d43b7cee8fbc4)],
    [(580,0xed9108121049cad2fb78ee83bc2)],
    [(870,0xecc220920a4db12ed17b73ee73bbf)],
    [(850,0x1db2210210463acfbb6eee67bbd),(1160,0x3b22492104d4acf3b6dee63bbd)],
    [(850,0xed9841132e8145c8cdfb69ee57bba),(1450,0x3b6289210495acd7b67ee53bba)],
    [(850,0x3b641020929bacc3b63ee43bb7),(1740,0x7628220945cacbbb62ee43bb7)],
    [(850,0x3b648120925c8ca3b5dee33bb5),(2030,0x3b62820424daecec9bb5bee2fbb4)],
    [(850,0x76289208454ac83b56ee1fbb1),(2320,0xec8924845c8c77b55ee1bbb1)],
    [(850,0x76c1104205bac5fb4fee0bbae),(2610,0xec910812948c53b4eee07bae)],
    [(850,0xec90241093ac3bb48edf7baa),(2900,0x7644a275d04d2cbec2fb46edf3baa)],
    [(850,0xed910802546c0fb40eddfba6),(3190,0x1d914102548c03b3eeddbba6)],
    [(850,0x1d892412146be3b37edc3ba2),(3480,0x3b224205aabd7b35edbfba1)],
    [(850,0x1db2080219551eb2deda7b9d),(3770,0x1d8a43cba08baba7b2beda3b9d)],
    [(850,0x3b208104aab83b23ed87b98),(4060,0x7644908aab73b21ed83b97)],
    [(850,0x3b644104a8b4bb18ed67b92),(4350,0x7644840bab3bb15ed5fb91)],
    [(850,0xec5020936b0bed3fb8b),(4640,0xec5104a8afbb09ed3bb8b)],
    [(850,0x3b6286ff2426acbafeed17b84),(4930,0xec892118ab7afbed0fb84)],
    [(850,0xec110026a83aefece7b7c),(5220,0x3b140932aebece3b7c)],
    [(850,0xed8904c874e2deecb7b73),(5510,0x3b24092eadaecafb73)],
    [(850,0x1d8904129d7accec7bb69),(5800,0x762484aac7ec73b68)],
    [(850,0x3b104a7742ab7ec3bb5d),(6090,0xe4810eab2ec2fb5d)],
    [(850,0x764402229febefb50),(6056,0xecc10da99ebe3b4f)],
    [(850,0x764095de2285eb9bb41),(5766,0xe6494aeda7eeb8bb40)],
    [(850,0x1c8801266eb37b2f),(5476,0x39825a5feb27b2d)],
    [(850,0x1d8105a7aaac3b19),(5186,0x3b024a3aeab3b18)],
    [(850,0x3b104cf8aa3baff),(4896,0xe802aa23afd)],
    [(1025,0x3b11bdc1dae973ad7),(4606,0x1c496973adc)],
    [(4316,0x1d812897ab2)],
    [(4026,0x60077ba7a)],
    [(3736,0x60cfe5f3a2c)],
    [(3446,0x123af9b7)],
    [(3156,0x8eb)]] (by decide +kernel)
private theorem pq110_1 : plan110.DiagAudit 9280 9509 0 :=
  Page.packT101_ok 229 [
    [(2866,0x1)]] (by decide +kernel)
theorem audit110 : plan110.Audit 0 plan110.stop 3550773847264517094171000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq110_0 pq110_1) (by decide +kernel)

def plan114 : Page := ⟨37000,12145,212279,9,10,45495807,1038,46438,2910,17,3,397,326,7401⟩
private theorem pq114_0 : plan114.DiagAudit 0 8680 2684815945205428659783840 :=
  Page.packT101_ok 620 [
    [(620,0x76db14092092432dcadc7b95)],
    [(1240,0x76db208824824a6db36ed8bb89)],
    [(1200,0x3b6c8921004a0dc8d43b7c),(1860,0xed9125008949dad3fb7b)],
    [(1200,0x3b6d9108046dba2958cf3b6c),(2480,0x1db128920a0dcacefb6c)],
    [(1200,0x1db624904125bac97b5a),(3100,0x76c512420cdac8fb59)],
    [(1200,0x3b64110090d2caec27b43),(3720,0xed8940925b8c1bb43)],
    [(1200,0xedb1240212ab9fb28),(4340,0x3b160921aab93b27)],
    [(1200,0xed9215fd143e428afbb07),(4960,0xec49211aaefb06)],
    [(1200,0x76d890022a2fade),(5580,0x1d9840a4a1fadc)],
    [(1200,0xed821c1c10933aa9),(6200,0x74081291faa7)],
    [(1200,0x1d99197c195e7f3a65),(5946,0x1cc027dba62)],
    [(1200,0x76c0121e657a0b),(5326,0x3992637a07)],
    [(1250,0x3b603ff988),(4706,0xe43e7988)],
    [(4086,0x1c03b8c1)]] (by decide +kernel)
private theorem pq114_1 : plan114.DiagAudit 8680 9509 0 :=
  Page.packT101_ok 829 [
    [(3466,0x1)]] (by decide +kernel)
theorem audit114 : plan114.Audit 0 plan114.stop 2684815945205428659783840 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq114_0 pq114_1) (by decide +kernel)

def plan118 : Page := ⟨37000,12145,134513,21,24,45455207,1038,46438,2910,27,6,494,469,6406⟩
private theorem pq118_0 : plan118.DiagAudit 0 6200 1574290499851795956016080 :=
  Page.packT101_ok 620 [
    [(620,0x3b624000babc3b3e)],
    [(1240,0x3b66002d1c9ab3bb24)],
    [(1200,0x76c0824bc0aa9bb04),(1860,0x1db204a8a7fb02)],
    [(1200,0x76c80d7e4f3849dbadf),(2480,0x7644869bbadc)],
    [(1200,0x1db203a7808f7ab1),(3100,0x7644a0768d3aad)],
    [(1200,0x3b103ff97ae7e3a78),(3720,0x1d8907b7a74)],
    [(1200,0x762247919e693a32),(4340,0x3b1065ba2c)],
    [(1200,0x1d90a1e4ef9da),(4960,0x7624ab9d2)],
    [(1200,0x7602d7968),(5580,0xec27b95e)],
    [(1200,0x1db0d0),(6200,0x70c3)]] (by decide +kernel)
private theorem pq118_1 : plan118.DiagAudit 6200 7440 0 :=
  Page.packT101_ok 1240 [
    [(5946,0x3b000)]] (by decide +kernel)
private theorem pq118_2 : plan118.DiagAudit 7440 9300 0 :=
  Page.packT101_ok 1860 [
    [(4706,0x1)]] (by decide +kernel)
private theorem pq118_3 : plan118.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit118 : plan118.Audit 0 plan118.stop 1574290499851795956016080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq118_0 pq118_1) (Page.DiagAudit.append pq118_2 pq118_3)) (by decide +kernel)

def plan119 : Page := ⟨37000,12145,134513,25,32,45432007,1038,46438,2910,30,6,365,412,5381⟩
private theorem pq119_0 : plan119.DiagAudit 0 6200 1963512272640829393965360 :=
  Page.packT101_ok 620 [
    [(620,0x3b6c4824f79052afebe7b3e)],
    [(1240,0xedb104146e0a8b5bb23)],
    [(1200,0x3b64002a3c24ab3b02),(1860,0xed8b00aaa9baff)],
    [(1200,0x76d81207c049efada),(2480,0x3b240989cfad6)],
    [(1200,0xedb00427828ffaa8),(3100,0x7648148d7aa4)],
    [(1200,0xed88a2e447982e7d7a6b),(3720,0xed8127a7a65)],
    [(1200,0x3b6227791ae66ba1d),(4340,0x3b1262fa16)],
    [(1200,0xed8096e49b9b9),(4960,0x76044b9b1)],
    [(1200,0x76c237936),(5580,0xec1cb92a)],
    [(6200,0x1db06e)]] (by decide +kernel)
private theorem pq119_1 : plan119.DiagAudit 6200 7440 0 :=
  Page.packT101_ok 1240 [
    [(5946,0x800)]] (by decide +kernel)
private theorem pq119_2 : plan119.DiagAudit 7440 9300 0 :=
  Page.packT101_ok 1860 [
    [(4706,0x1)]] (by decide +kernel)
private theorem pq119_3 : plan119.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit119 : plan119.Audit 0 plan119.stop 1963512272640829393965360 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq119_0 pq119_1) (Page.DiagAudit.append pq119_2 pq119_3)) (by decide +kernel)

def plan126 : Page := ⟨37000,12145,195141,81,90,49018430,1038,46438,2910,58,12,291,731,2410⟩
private theorem pq126_0 : plan126.DiagAudit 0 5580 3848415146664567926541600 :=
  Page.packT101_ok 620 [
    [(620,0x76c82ef167c85f2cbce0f4a03ae0)],
    [(1200,0x1d8862e303920e60b9e7e93bab7),(1240,0x3b00ae8148fbab0)],
    [(1200,0x7621a38cfe4e39a4e853a86),(1860,0x766883f4807a7e)],
    [(1200,0x1db06fe387956e73ba4b),(2480,0xecc92ee6dfa42)],
    [(1271,0x76c1c38f1e5d79fe),(3100,0x3b3057b9f7)],
    [(3720,0x7643bb999)],
    [(4340,0xec173920)],
    [(4960,0x707e)],
    [(5580,0x1)]] (by decide +kernel)
private theorem pq126_1 : plan126.DiagAudit 5580 7440 0 :=
  Page.packT101_ok 1860 [
    [(6566,0x1)]] (by decide +kernel)
private theorem pq126_2 : plan126.DiagAudit 7440 9300 0 :=
  Page.packT101_ok 620 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq126_3 : plan126.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit126 : plan126.Audit 0 plan126.stop 3848415146664567926541600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq126_0 pq126_1) (Page.DiagAudit.append pq126_2 pq126_3)) (by decide +kernel)

def plan142 : Page := ⟨88021,28892,380000,15,15,36798741,1038,46614,2847,53,12,1252,1028,17605⟩
private theorem pq142_0 : plan142.DiagAudit 0 18000 173106589410224049956073552 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db22412b5c94aaffed03b7b)],
    [(1800,0x3b6c1022bc90aadcec93b67),(3600,0x76c80a5e084ead6ec87b66)],
    [(1800,0x1db200025ab1ec0bb4e),(5400,0xed824708a5f4a2aaebfbb4c)],
    [(1800,0x1db042fb92ddc3ab63b2e),(7200,0x76c9009a75eb4fb2c)],
    [(1800,0xed8005df98a93b06),(9000,0x3b4049aa7bb04)],
    [(1800,0x1db104578498fad3),(10800,0x76648696fad0)],
    [(1800,0x76008a7083fa8f),(12600,0xec47d7481ba8c)],
    [(1800,0x76c217913e68fa36),(14400,0x3b1265ba30)],
    [(1800,0x3b068e4439bb),(14493,0xe43fb9b3)],
    [(1800,0xec0ef90a),(12693,0x1c0838ff)]] (by decide +kernel)
private theorem pq142_1 : plan142.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x7000)]] (by decide +kernel)
theorem audit142 : plan142.Audit 0 plan142.stop 173106589410224049956073552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq142_0 pq142_1) (by decide +kernel)

def plan161 : Page := ⟨88021,28892,428750,69,70,36639241,1038,46614,2847,125,24,777,1807,6214⟩
private theorem pq161_0 : plan161.DiagAudit 0 12600 361984055385262485431606400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6c08c9e43f807b3a6b4fb1e)],
    [(1800,0xed80040f952e68f92a83af5),(3600,0x1db0107c127e5efb6a53af0)],
    [(1800,0xedb047e079f297cd2f0987ac1),(5400,0x76c00bee46b8494babb)],
    [(1800,0x3b621f78dee50b9a8e84ba7e),(7200,0xed81cf143c88f47ffa76)],
    [(9000,0x1db028e273912e64ba1b)],
    [(10800,0x7624079a0)],
    [(12600,0x1c0c78f2)]] (by decide +kernel)
private theorem pq161_1 : plan161.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq161_2 : plan161.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq161_3 : plan161.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit161 : plan161.Audit 0 plan161.stop 361984055385262485431606400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq161_0 pq161_1) (Page.DiagAudit.append pq161_2 pq161_3)) (by decide +kernel)

def plan163 : Page := ⟨88021,28892,440000,72,72,36633441,1038,46614,2847,128,24,765,1807,6112⟩
private theorem pq163_0 : plan163.DiagAudit 0 12600 367288698120130834135948800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6208cee0ad707b3a6b43b1a)],
    [(1800,0x76c40b9e417953e68f92a77af1),(3600,0x1db1111c929e5efb6a47aec)],
    [(1800,0xedb013fc7a7297cd27297babc),(5400,0x3b6219f8c0e46f9293bab6)],
    [(1800,0x3b601ff8dfe5079a5e837a78),(7200,0x1db03be287907eba70)],
    [(9000,0x1db023e25b90be637a14)],
    [(10800,0x7623ef998)],
    [(12600,0x20a78e8)]] (by decide +kernel)
private theorem pq163_1 : plan163.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq163_2 : plan163.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq163_3 : plan163.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit163 : plan163.Audit 0 plan163.stop 367288698120130834135948800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq163_0 pq163_1) (Page.DiagAudit.append pq163_2 pq163_3)) (by decide +kernel)

def plan166 : Page := ⟨88021,28892,448077,75,75,36624741,1038,46614,2847,132,24,599,1448,5975⟩
private theorem pq166_0 : plan166.DiagAudit 0 12600 374093598362841268007335200 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c801a9c95ee024b33b15)],
    [(1800,0x76c83af17dc156e69384a67aeb),(3600,0x1db011bc12be5f3a8a37ae6)],
    [(1800,0xedb051e07bf299cd1f2967ab5),(5400,0x3b621af8c2e46fa2927aaf)],
    [(1800,0x3b602078dfe4ff9a2e823a70),(7200,0x1db03ee287907d3a68)],
    [(9000,0x3b603bc477261ba0a)],
    [(10800,0x7643cb98c)],
    [(12600,0x20738d8)]] (by decide +kernel)
private theorem pq166_1 : plan166.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq166_2 : plan166.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq166_3 : plan166.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit166 : plan166.Audit 0 plan166.stop 374093598362841268007335200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq166_0 pq166_1) (Page.DiagAudit.append pq166_2 pq166_3)) (by decide +kernel)

def plan177 : Page := ⟨75000,24618,447336,4,4,38942616,1038,46614,2847,27,6,1032,847,15001⟩
private theorem pq177_0 : plan177.DiagAudit 0 18000 126792014847108597151113600 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db64492092422da64de379ee77bbc)],
    [(1800,0xed9124204208c559efae43bb3),(3600,0x1db108924145392b67ee43bb3)],
    [(1800,0x3b628124108b72b54ee07ba8),(5400,0x3b644924225c6c83b53ee03ba8)],
    [(1800,0x76d8924120b52b3bedbbb9b),(7200,0x1d9841024b56b39edb7b9a)],
    [(1800,0x1db22480816eb1bed57b89),(9000,0x1db22804136b67b19ed53b88)],
    [(1800,0x76c882084e2f2ecd7b71),(10800,0xec582486e2eeeccfb71)],
    [(1800,0x76c88dbe8bcf26abbec23b50),(12600,0x3b22810e2b6ec1bb4f)],
    [(1800,0xed810038b23b20),(12019,0x391244ab13b1e)],
    [(1800,0x3b1047f84997ad2),(10219,0xe802497bacf)],
    [(2600,0xec1278d1e57b9f0),(8419,0x7106a3a3b)]] (by decide +kernel)
private theorem pq177_1 : plan177.DiagAudit 18000 19275 3107563860168333734400 :=
  Page.packT101_ok 1275 [
    [(6619,0x8af)]] (by decide +kernel)
theorem audit177 : plan177.Audit 0 plan177.stop 126795122410968765484848000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq177_0 pq177_1) (by decide +kernel)

def plan184 : Page := ⟨75000,24618,426035,11,11,38922316,1038,46614,2847,34,12,1067,875,15001⟩
private theorem pq184_0 : plan184.DiagAudit 0 18720 132358338708665555383833600 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c4800aab5bb27edc3bae)],
    [(1600,0x76c88f2e098ad7b0ded7bba3),(2880,0x762068708a4deab7b08ed73ba2)],
    [(1600,0xed8821bc86a43af0ed27b96),(4320,0x1d8889e098a1baeaed1bb96)],
    [(1600,0x3b60004997acdecc3b87),(5760,0x3b036e486967ac6ecb7b86)],
    [(1600,0x764071f02aa4ec4bb74),(7200,0xecc04893a9bec37b72)],
    [(1600,0x76223382f9da72ebb3b5c),(8640,0x3b202a68eb9fb5a)],
    [(1600,0xec4537253d236eaf7b3d),(10080,0x3b1217da29eadfb3b)],
    [(1600,0x3b1189cab7aa0bb15),(11520,0x7613fc9dbe9ebb12)],
    [(1600,0xe087c73748dbadf),(12960,0x1d0637a8afadb)],
    [(1600,0x1c153910e743a95),(11659,0x720707a8f)],
    [(1600,0x7063e50fa29),(10219,0xe24b7a20)],
    [(8779,0x1c113973)],
    [(7339,0x827)]] (by decide +kernel)
private theorem pq184_1 : plan184.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    [(5899,0x1)]] (by decide +kernel)
theorem audit184 : plan184.Audit 0 plan184.stop 132358338708665555383833600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq184_0 pq184_1) (by decide +kernel)

def plan188 : Page := ⟨75000,24618,323786,15,16,38907816,1038,46614,2847,45,12,1036,849,15001⟩
private theorem pq188_0 : plan188.DiagAudit 0 15840 78172873294694328047992320 :=
  Page.packT101_ok 1440 [
    [(1440,0x76d901e3c82aae3eccbb79)],
    [(1600,0x1db0240380a2bfec5bb65),(2880,0x1db00ffc82aab7ec4bb64)],
    [(1600,0x3b620170e5a94ebd3b4d),(4320,0x76047c842a8bebbfb4c)],
    [(1600,0x76c0031bd261eb2fb30),(5760,0x1d9105a56eb17b2e)],
    [(1600,0x1db004f798a67b0b),(7200,0x3b221217ea4bb08)],
    [(1600,0x1db060e0ad7496fadc),(8640,0xec88694bad9)],
    [(1600,0x7603c797ee83baa0),(10080,0x1d90280fa9c)],
    [(1600,0x1d810be6b3a52),(11520,0x72067ba4c)],
    [(1600,0x3b073e4b39ea),(12960,0xe24679e2)],
    [(1600,0xec1fb95d),(11659,0x1c193952)],
    [(1600,0x3b092),(10219,0x7081)]] (by decide +kernel)
private theorem pq188_1 : plan188.DiagAudit 15840 19275 0 :=
  Page.packT101_ok 3435 [
    [(8779,0x800)]] (by decide +kernel)
theorem audit188 : plan188.Audit 0 plan188.stop 78172873294694328047992320 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq188_0 pq188_1) (by decide +kernel)

def plan196 : Page := ⟨75000,24618,322189,49,56,38791816,1038,46614,2847,92,24,699,1309,6576⟩
private theorem pq196_0 : plan196.DiagAudit 0 11520 129503905315717598060705280 :=
  Page.packT101_ok 1440 [
    [(1440,0x7604627062388afbb24)],
    [(1600,0xec00d2e4f382a37aff),(2880,0x1d80a0e43faa9ffaf9)],
    [(1600,0xed837f1c7cad7094bad1),(4320,0x1d819715bc9576903aca)],
    [(1600,0x1db076e3e397ee823a96),(5760,0xec0cb827cba8d)],
    [(1600,0x76c1ff913e6b3a4b),(7200,0x1d98e2e643a40)],
    [(2225,0x3b068e4679da),(8640,0xe24479da)],
    [(10080,0x1c193950)],
    [(11520,0x7089)]] (by decide +kernel)
private theorem pq196_1 : plan196.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq196_2 : plan196.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq196_3 : plan196.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit196 : plan196.Audit 0 plan196.stop 129503905315717598060705280 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq196_0 pq196_1) (Page.DiagAudit.append pq196_2 pq196_3)) (by decide +kernel)

def plan203 : Page := ⟨75000,24618,386381,77,78,38728016,1038,46614,2847,114,24,584,1426,5018⟩
private theorem pq203_0 : plan203.DiagAudit 0 11520 163427580880489365900249600 :=
  Page.packT101_ok 1440 [
    [(1440,0xed8816dc83706b786ad3b0b)],
    [(1600,0x3b002c7909e58f82a07ae2),(2880,0x3b601f78d9e4dfa69cbadc)],
    [(1600,0x1db04ae2ab90ce5c79d8e90fab0),(4320,0x1d8070e35f948c7aa8)],
    [(1600,0x76c0db8a2e443981e7dba6f),(5760,0x3b60bfc95ae77fa66)],
    [(2343,0x76c1d38f5e5eba10),(7200,0x1d98e2e5e3a10)],
    [(8640,0x7643cb9a0)],
    [(10080,0x1c0e3907)],
    [(11520,0x823)]] (by decide +kernel)
private theorem pq203_1 : plan203.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq203_2 : plan203.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq203_3 : plan203.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit203 : plan203.Audit 0 plan203.stop 163427580880489365900249600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq203_0 pq203_1) (Page.DiagAudit.append pq203_2 pq203_3)) (by decide +kernel)

def plan204 : Page := ⟨75000,24618,390969,79,79,38725116,1038,46614,2847,117,24,596,1482,4949⟩
private theorem pq204_0 : plan204.DiagAudit 0 11520 158060412474033597587896320 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c431f163c153e0fe76ab3b03)],
    [(1600,0x3b60abc103e0dcf29e3ad9),(2880,0x3b603bc0d3e4c3969a7ad3)],
    [(1600,0x3b60293905e5a39cfe8e7aa5),(4320,0x1d8069e33f9289ba9d)],
    [(1600,0xed809ae41f977e7afa63),(5760,0x76c15b82753a59)],
    [(2412,0x76c19b8e6e5afa02),(7200,0x3b105afa02)],
    [(8640,0x76438f990)],
    [(10080,0x1c0978f3)],
    [(11520,0x80a)]] (by decide +kernel)
private theorem pq204_1 : plan204.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq204_2 : plan204.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq204_3 : plan204.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit204 : plan204.Audit 0 plan204.stop 158060412474033597587896320 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq204_0 pq204_1) (Page.DiagAudit.append pq204_2 pq204_3)) (by decide +kernel)

def plan215 : Page := ⟨52000,17068,299815,8,8,40808328,1038,46614,2847,24,6,814,667,10401⟩
private theorem pq215_0 : plan215.DiagAudit 0 12960 18025945328085287288106240 :=
  Page.packT101_ok 1440 [
    [(1440,0xed8a20808aabc7b2feda3b9b)],
    [(1600,0x3b6621ba0086eb0ded3fb89),(2880,0x3b2487cf411ab0bb0aed37b89)],
    [(1600,0xed912004aae3ecbbb72),(4320,0x1d904034a37adfecb3b71)],
    [(1600,0x3b64000a2aeec13b54),(5760,0x7680926aa8ec07b53)],
    [(1600,0xec49279cbab2fb2a),(7200,0x1d9025a60eb1fb29)],
    [(1600,0x3b02497869f7aef),(8640,0xe641a9e3aed)],
    [(1600,0x7603fb984e833a96),(8429,0x3812813a93)],
    [(1600,0x380b4e56fa05),(6989,0x709be5339ff)],
    [(5549,0x70da)]] (by decide +kernel)
private theorem pq215_1 : plan215.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit215 : plan215.Audit 0 plan215.stop 18025945328085287288106240 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq215_0 pq215_1) (by decide +kernel)

def plan224 : Page := ⟨52000,17068,189046,21,24,40761928,1038,46614,2847,38,12,810,767,9003⟩
private theorem pq224_0 : plan224.DiagAudit 0 9020 11079784816054376151900480 :=
  Page.packT101_ok 820 [
    [(820,0x3b6031f932e127eebb7b54)],
    [(1450,0x76007af2d1d256eb37b3e),(1640,0x3b205246eb17b3b)],
    [(1450,0x7606dc57f255c227eaa3b24),(2460,0x7624a15ea7bb20)],
    [(1450,0x1db01c7cb4789f3b04),(3280,0x76601dce9c7b00)],
    [(1450,0x3b611fc8ff0923adf),(4100,0x1d9068efada)],
    [(1450,0x3b02ce327968e82fab0),(4920,0x3b107efaab)],
    [(1450,0xec18b90fe707a78),(5740,0x390ede6bba71)],
    [(1450,0x3b0a4e59fa31),(6560,0xe0543a28)],
    [(1450,0x701be3df9d8),(7380,0xec36b9cd)],
    [(1450,0xec19b966),(8200,0x1c0ff957)],
    [(1450,0x3b0cd),(8869,0x70b8)]] (by decide +kernel)
private theorem pq224_1 : plan224.DiagAudit 9020 10660 0 :=
  Page.packT101_ok 1640 [
    [(8049,0x7000)]] (by decide +kernel)
private theorem pq224_2 : plan224.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 2460 [
    [(6409,0x1)]] (by decide +kernel)
private theorem pq224_3 : plan224.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit224 : plan224.Audit 0 plan224.stop 11079784816054376151900480 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq224_0 pq224_1) (Page.DiagAudit.append pq224_2 pq224_3)) (by decide +kernel)

def plan252 : Page := ⟨37000,12145,173922,65,72,44846679,1038,46614,2847,50,12,385,874,2676⟩
private theorem pq252_0 : plan252.DiagAudit 0 5740 4354636876920876913690080 :=
  Page.packT101_ok 820 [
    [(820,0x1d885de2e7917e5df86a93b08)],
    [(1450,0x3b609bc59f239cc3f299bad7),(1640,0xec80895bad1)],
    [(1450,0xed80ace48799be863a99),(2460,0x1d904813a90)],
    [(1450,0x3b01ce287928e6d7a46),(3280,0x3b2066ba3b)],
    [(4100,0x7644379c8)],
    [(4920,0x1c113926)],
    [(5740,0x82c)]] (by decide +kernel)
private theorem pq252_1 : plan252.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq252_2 : plan252.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq252_3 : plan252.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit252 : plan252.Audit 0 plan252.stop 4354636876920876913690080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq252_0 pq252_1) (Page.DiagAudit.append pq252_2 pq252_3)) (by decide +kernel)

def plan265 : Page := ⟨88021,28892,502500,10,10,36813241,1038,48254,2760,40,24,1926,1580,17605⟩
private theorem pq265_0 : plan265.DiagAudit 0 21600 346105249277684510976142464 :=
  Page.packT101_ok 1800 [
    [(1800,0xec088f08b3abced0fbb0)],
    [(1800,0x1c069707ffa98ecb3ba6),(3600,0xe22cb94be7a7a8cec9bba4)],
    [(1800,0x1d845f253e26fec43b99),(5400,0x1c19b909e6cba60ec27b97)],
    [(1800,0x701c5d23febbfb89),(7200,0x3805f17bea2eeb9fb87)],
    [(1800,0x708ee523a06eb1fb75),(9000,0xe0c5d1f2eaf7b72)],
    [(1800,0x702ae3d79c3ea5bb5b),(10800,0x389aaea27b58)],
    [(1800,0x1c23f970e963b3a),(12600,0x38152e927b36)],
    [(1800,0x4077082fb0d),(14400,0xe87dfb08)],
    [(1800,0x7084e69bad0),(14493,0x12633ac8)],
    [(1800,0x1c473a77),(12693,0x1c3dfa6b)],
    [(2295,0x209b9bf),(10893,0x204b9da)],
    [(9093,0x8d5)]] (by decide +kernel)
private theorem pq265_1 : plan265.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit265 : plan265.Audit 0 plan265.stop 346105249277684510976142464 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq265_0 pq265_1) (by decide +kernel)

def plan267 : Page := ⟨88021,28892,470000,12,12,36807441,1038,48254,2760,43,24,1978,1622,17605⟩
private theorem pq267_0 : plan267.DiagAudit 0 21600 315406143197774408429847936 :=
  Page.packT101_ok 1800 [
    [(1800,0x72113c887089bab3ece7ba7)],
    [(1800,0xe033b960e7d7a8dec7fb9b),(3600,0xe02b3943e77ba7fec67b99)],
    [(1800,0x1d841723de260ec03b8b),(5400,0x1c16b8fce68ba50ebe7b8a)],
    [(1800,0x381471a3c22beb6fb78),(7200,0x76153d218eb4bb76)],
    [(1800,0x7077e4c39edeabbb60),(9000,0xe08dc1d6ea8fb5d)],
    [(1800,0x7008e3539a2e9dbb41),(10800,0x1c29b986e9a3b3e)],
    [(1800,0x3831f48c3b19),(12600,0x38924e87fb14)],
    [(1800,0x70d3e763ae3),(14400,0xe470badc)],
    [(1800,0x703be593a98),(14493,0x1c51ba8e)],
    [(1800,0x1c317a2c),(12693,0x226ba1e)],
    [(2295,0x714f),(10893,0x7170)],
    [(9093,0x833)]] (by decide +kernel)
private theorem pq267_1 : plan267.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit267 : plan267.Audit 0 plan267.stop 315406143197774408429847936 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq267_0 pq267_1) (by decide +kernel)

def plan270 : Page := ⟨88021,28892,380000,15,15,36798741,1038,48254,2760,53,24,2029,1664,17605⟩
private theorem pq270_0 : plan270.DiagAudit 0 18000 205838466371151299916034176 :=
  Page.packT101_ok 1800 [
    [(1800,0xec46c72bfe277ec07b7c)],
    [(1800,0x1d8457237ca47eb7bb68),(3600,0x1d830f1f1e236eb5bb66)],
    [(1800,0x380cde5b3a0fead3b4f),(5400,0x76147d1fbeaabb4c)],
    [(1800,0x3b06fe4739cdea0bb30),(7200,0x703de3d79b4e9d7b2c)],
    [(1800,0x1d85ef6913b09),(9000,0x70a8d3b04)],
    [(1800,0x1c11f91de7dfad6),(10800,0x732793ad0)],
    [(1800,0x70a3e663a94),(12600,0x7075e5ffa8c)],
    [(1800,0x7004e473a3c),(14400,0x1c3f3a30)],
    [(1800,0x1c1d79c3),(14493,0x21239b3)],
    [(1800,0x7116),(12693,0x70ff)]] (by decide +kernel)
private theorem pq270_1 : plan270.DiagAudit 18000 22622 0 :=
  Page.packT101_ok 4622 [
    [(10893,0x800)]] (by decide +kernel)
theorem audit270 : plan270.Audit 0 plan270.stop 205838466371151299916034176 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq270_0 pq270_1) (by decide +kernel)

def plan275 : Page := ⟨88021,28892,320000,21,22,36778441,1038,48254,2760,65,24,1686,1599,15239⟩
private theorem pq275_0 : plan275.DiagAudit 0 17500 195971539597165733488634400 :=
  Page.packT101_ok 2500 [
    [(2100,0x76c07672cfda66eb97b5b),(2500,0x1d80bfe1a54eb77b58)],
    [(2100,0xec1cb8fbe61fa16eaa3b33),(5000,0x3b038e0a00ea73b2f)],
    [(2100,0x760e3c87f495fafc),(7500,0xe438b994e923af7)],
    [(2100,0xec1c792ae7a7aad),(10000,0x722757aa6)],
    [(2100,0x3b070e547a3b),(12500,0xe04cfa30)],
    [(2100,0x1c1bb98d),(15000,0x1c0fb97c)],
    [(2100,0x706c),(13893,0x84d)]] (by decide +kernel)
private theorem pq275_1 : plan275.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 5000 [
    [(11393,0x1)]] (by decide +kernel)
private theorem pq275_2 : plan275.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit275 : plan275.Audit 0 plan275.stop 195971539597165733488634400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq275_0 (Page.DiagAudit.append pq275_1 pq275_2)) (by decide +kernel)

def plan280 : Page := ⟨88021,28892,325833,37,40,36726241,1038,48254,2760,89,48,1353,2219,8807⟩
private theorem pq280_0 : plan280.DiagAudit 0 15840 283869837171564075964673280 :=
  Page.packT101_ok 1440 [
    [(1440,0x7041e3e79b8e9ffb41)],
    [(1600,0x1d859f094bb27),(2880,0x1c22b95ce8e3b1e)],
    [(1600,0x1c18b93be87bb07),(4320,0x1c0c7913e7ffafd)],
    [(1600,0x1c00b8ede787ae0),(5760,0x70bee6f3ad3)],
    [(1600,0x7090e663aaf),(7200,0x7058e5b3aa0)],
    [(1600,0x701fe507a74),(8640,0x1c42fa61)],
    [(1600,0x1c357a28),(10080,0x1c247a10)],
    [(11520,0x20179a8)],
    [(12960,0x711e)],
    [(14400,0x85a)],
    [(14493,0x1)]] (by decide +kernel)
private theorem pq280_1 : plan280.DiagAudit 15840 20160 0 :=
  Page.packT101_ok 4320 [
    [(13053,0x1)]] (by decide +kernel)
private theorem pq280_2 : plan280.DiagAudit 20160 21600 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq280_3 : plan280.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit280 : plan280.Audit 0 plan280.stop 283869837171564075964673280 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq280_0 pq280_1) (Page.DiagAudit.append pq280_2 pq280_3)) (by decide +kernel)

def plan285 : Page := ⟨88021,28892,392000,57,60,36668241,1038,48254,2760,114,24,994,2088,6878⟩
private theorem pq285_0 : plan285.DiagAudit 0 15000 366460135765674512446627200 :=
  Page.packT101_ok 2500 [
    [(2100,0xed8114fc13fe018b5bb26),(2500,0x76c00c1e447963e5a71eb33b22)],
    [(2100,0xed806de08df2e9ce874a3baed),(5000,0x76c44471c7c28a03ae7)],
    [(2100,0x3b622138e9e5479bce8afa9c),(7500,0x1db038e49074863a94)],
    [(10000,0x3b00ce227908e633a1a)],
    [(12500,0xec297960)],
    [(15000,0x81d)]] (by decide +kernel)
private theorem pq285_1 : plan285.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq285_2 : plan285.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq285_3 : plan285.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit285 : plan285.Audit 0 plan285.stop 366460135765674512446627200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq285_0 pq285_1) (Page.DiagAudit.append pq285_2 pq285_3)) (by decide +kernel)

def plan297 : Page := ⟨88021,28892,456154,78,78,36616041,1038,48254,2760,135,24,587,1448,5849⟩
private theorem pq297_0 : plan297.DiagAudit 0 12600 391271739995300603322672000 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c000497835bc16b37b14)],
    [(1800,0x3b6c042f045795fe0fcf4a67ae9),(3600,0x76c429723a3934e60fa6a33ae4)],
    [(1800,0xed8061e080f2a7cd472967ab3),(5400,0x3b621e78cde48f84923aac)],
    [(1800,0x3b602378e8e5179a5e823a6d),(7200,0x1db04be2ab847cfa64)],
    [(9000,0x3b6045c47f2613a06)],
    [(10800,0x7643bf986)],
    [(12600,0x205f8d1)]] (by decide +kernel)
private theorem pq297_1 : plan297.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq297_2 : plan297.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq297_3 : plan297.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit297 : plan297.Audit 0 plan297.stop 391271739995300603322672000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq297_0 pq297_1) (Page.DiagAudit.append pq297_2 pq297_3)) (by decide +kernel)

def plan311 : Page := ⟨75000,24618,428165,10,10,38925216,1038,48254,2760,34,12,1597,1311,15001⟩
private theorem pq311_0 : plan311.DiagAudit 0 17500 147233993357247545458749600 :=
  Page.packT101_ok 2500 [
    [(2100,0x7661db900a8b37b20edafbab),(2500,0x3b6091c22afd3ab17b1beda7baa)],
    [(2100,0x1db00016a4faf2ed2fb97),(5000,0x3b2241aa27aeced23b96)],
    [(2100,0x3b100b6f291fab5ec7bb7c),(7500,0xec8148ebaadec6bb7b)],
    [(2100,0x760e5c75f2cdd262eb83b54),(10000,0x7122257eb6bb52)],
    [(2100,0x381c7191cad7aa13b16),(12500,0x7245039dde9f3b13)],
    [(2100,0xec233940e7dfab1),(12119,0x7127a7aac)],
    [(2100,0x7010e4039f5),(9619,0x1c3979ea)]] (by decide +kernel)
private theorem pq311_1 : plan311.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    [(7119,0x1)]] (by decide +kernel)
theorem audit311 : plan311.Audit 0 plan311.stop 147233993357247545458749600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq311_0 pq311_1) (by decide +kernel)

def plan326 : Page := ⟨75000,24618,339763,61,64,38768616,1038,48254,2760,99,24,807,1780,5570⟩
private theorem pq326_0 : plan326.DiagAudit 0 10800 159231563837982639107683200 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8091e3a7943e67f88b03b1f)],
    [(1800,0x1d80c70f3c6e7283cd4f2a07aee),(3600,0xec0ef8a3e437989c7ae8)],
    [(1800,0xed80cce4fb9b5e8c3aad),(5400,0x3b010e2238486faa5)],
    [(1800,0x3b032e2d793ae717a56),(7200,0x3b106a7a4a)],
    [(9000,0x7604339cb)],
    [(10800,0x1c08b90f)]] (by decide +kernel)
private theorem pq326_1 : plan326.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq326_2 : plan326.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq326_3 : plan326.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit326 : plan326.Audit 0 plan326.stop 159231563837982639107683200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq326_0 pq326_1) (Page.DiagAudit.append pq326_2 pq326_3)) (by decide +kernel)

def plan348 : Page := ⟨52000,17068,259938,13,14,40790928,1038,48254,2760,27,12,1192,979,10401⟩
private theorem pq348_0 : plan348.DiagAudit 0 11520 19319431410693441938304000 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b059e0a3f08efab7ecb7b92)],
    [(1600,0x760cfc7572dfe27fec17b7c),(2880,0x3900783a72ebfbb7a)],
    [(1600,0x1d83cf219ca39eb47b5d),(4320,0xe41228eb27b5b)],
    [(1600,0x3b08fe4db9e0ea3bb34),(5760,0x1c41cbea0fb31)],
    [(1600,0x1d855f08cfafa),(7200,0x70a897af5)],
    [(1600,0x3b0d0e6dfaa4),(8640,0xe268fa9d)],
    [(1600,0x1c40fa23),(8429,0x1c397a18)],
    [(1600,0x7155),(6989,0x7142)]] (by decide +kernel)
private theorem pq348_1 : plan348.DiagAudit 11520 13364 0 :=
  Page.packT101_ok 1844 [
    [(5549,0x800)]] (by decide +kernel)
theorem audit348 : plan348.Audit 0 plan348.stop 19319431410693441938304000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq348_0 pq348_1) (by decide +kernel)

def plan360 : Page := ⟨52000,17068,253292,69,72,40622728,1038,48254,2760,74,24,546,1267,3671⟩
private theorem pq360_0 : plan360.DiagAudit 0 8200 25434976047831145441459200 :=
  Page.packT101_ok 820 [
    [(820,0x1c443f201cbf74a23b0e)],
    [(1450,0x1d81d7179ca0f2973aed),(1640,0x760f3c837890fae4)],
    [(1450,0x3b06ce3eb98ee8a3ac7),(2460,0xe03dc5b76833abc)],
    [(1450,0x700ee2a3946e7afa98),(3280,0x1d82bf272ba8b)],
    [(1450,0xec11b8f1e68fa5f),(4100,0x3b0a8e5efa50)],
    [(1880,0x3b06de4d3a06),(4920,0xe446fa06)],
    [(5740,0xec28f9aa)],
    [(6560,0x2013934)],
    [(7380,0x895)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq360_1 : plan360.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq360_2 : plan360.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq360_3 : plan360.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit360 : plan360.Audit 0 plan360.stop 25434976047831145441459200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq360_0 pq360_1) (Page.DiagAudit.append pq360_2 pq360_3)) (by decide +kernel)

def plan375 : Page := ⟨37000,12145,134513,25,32,44962679,1038,48254,2760,30,6,621,700,5381⟩
private theorem pq375_0 : plan375.DiagAudit 0 6600 2477481632403293832109200 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c10b9e4a2f04b8befb40)],
    [(1750,0xedb20f1c918e018aebb0c),(2200,0xed9200b8acfb0a)],
    [(1750,0xed901b7c0097fac3),(3300,0x76441695babf)],
    [(1750,0xed80af23df969e77fa57),(4400,0x1d902747a51)],
    [(1750,0x1d8891e4839b3),(5500,0xe242b9aa)],
    [(6600,0x1db090)]] (by decide +kernel)
private theorem pq375_1 : plan375.DiagAudit 6600 8800 0 :=
  Page.packT101_ok 2200 [
    [(5546,0x1)]] (by decide +kernel)
private theorem pq375_2 : plan375.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit375 : plan375.Audit 0 plan375.stop 2477481632403293832109200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq375_0 (Page.DiagAudit.append pq375_1 pq375_2)) (by decide +kernel)

def plan397 : Page := ⟨88021,28892,410000,14,14,36801641,1467,48284,3000,50,24,880,722,17605⟩
private theorem pq397_0 : plan397.DiagAudit 0 22250 326805617485761976264494912 :=
  Page.packT101_ok 4450 [
    [(2200,0xec072f2ddea88ec4bb8a),(4450,0xe05dc5e72797a7bec33b88)],
    [(2200,0x380bae583a0aeadbb56),(8900,0xec09f7eab7b54)],
    [(2200,0x383bf288fafc),(13350,0x71884faf7)],
    [(2200,0xec483a4b),(15543,0x1c40ba41)],
    [(2445,0x709d),(11093,0x892)]] (by decide +kernel)
private theorem pq397_1 : plan397.DiagAudit 22250 22622 0 :=
  Page.packT101_ok 372 [
    [(6643,0x1)]] (by decide +kernel)
theorem audit397 : plan397.Audit 0 plan397.stop 326805617485761976264494912 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq397_0 pq397_1) (by decide +kernel)

def plan398 : Page := ⟨88021,28892,380000,15,15,36798741,1467,48284,3000,53,24,1000,820,17605⟩
private theorem pq398_0 : plan398.DiagAudit 0 17800 289657949038429842200736576 :=
  Page.packT101_ok 4450 [
    [(2200,0xec06a72bbe276ec07b7c),(4450,0xe035c5470747a68ebebb7a)],
    [(2200,0x3b09fe5179efea77b41),(8900,0xec49dbea4bb3e)],
    [(2200,0x1c12b920e7efad9),(13350,0x7247a7ad3)],
    [(2200,0x1c36ba0d),(15543,0x1c2e7a01)]] (by decide +kernel)
private theorem pq398_1 : plan398.DiagAudit 17800 22622 1472822950513684374144 :=
  Page.packT101_ok 4822 [
    [(2445,0x811),(11093,0x804)]] (by decide +kernel)
theorem audit398 : plan398.Audit 0 plan398.stop 289659421861380355885110720 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq398_0 pq398_1) (by decide +kernel)

def plan399 : Page := ⟨88021,28892,370000,16,16,36795841,1467,48284,3000,55,24,1000,820,17605⟩
private theorem pq399_0 : plan399.DiagAudit 0 17800 281581639160829065978248320 :=
  Page.packT101_ok 4450 [
    [(2200,0xec06af2b9da71ebefb76),(4450,0x1c0778a9e2a63ebd3b74)],
    [(2200,0x3b099e4fb9e7ea4fb37),(8900,0x7644739d1ea23b34)],
    [(2200,0x1c0eb90fe7a7ac7),(13350,0x76075bac1)],
    [(2200,0x1c2df9eb),(15543,0x1c24f9de)]] (by decide +kernel)
private theorem pq399_1 : plan399.DiagAudit 17800 22622 0 :=
  Page.packT101_ok 4822 [
    [(11093,0x800)]] (by decide +kernel)
theorem audit399 : plan399.Audit 0 plan399.stop 281581639160829065978248320 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq399_0 pq399_1) (by decide +kernel)

def plan402 : Page := ⟨88021,28892,340000,19,20,36784241,1467,48284,3000,61,24,1000,820,17605⟩
private theorem pq402_0 : plan402.DiagAudit 0 17800 274849944196768683464445216 :=
  Page.packT101_ok 4450 [
    [(2200,0xec07472cfe26eebc3b67),(4450,0xec0db8b9e6a5feba7b65)],
    [(2200,0x76133c9bfa9f7b1e),(8900,0xec09c1e9c7b1a)],
    [(2200,0x1c05f8e8e6f3a97),(13350,0x76069fa8f)],
    [(2200,0x1c137984),(15543,0x207b974)]] (by decide +kernel)
private theorem pq402_1 : plan402.DiagAudit 17800 22622 0 :=
  Page.packT101_ok 4822 [
    [(11093,0x800)]] (by decide +kernel)
theorem audit402 : plan402.Audit 0 plan402.stop 274849944196768683464445216 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq402_0 pq402_1) (by decide +kernel)

def plan404 : Page := ⟨88021,28892,320000,23,24,36772641,1467,48284,3000,68,48,1054,1094,13914⟩
private theorem pq404_0 : plan404.DiagAudit 0 17500 269014871111036698654060800 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c223975e9b3b59),(2500,0x1c15b94ee95fb54)],
    [(2100,0x762877b30),(5000,0xe880bb29)],
    [(2100,0x7081e6dfaf8),(7500,0x703ee64faee)],
    [(2100,0x1c4c3aa7),(10000,0x1c403a99)],
    [(2100,0x1c1cfa32),(12500,0x20b3a1d)],
    [(2100,0x717f),(15000,0x715d)],
    [(13893,0x812)]] (by decide +kernel)
private theorem pq404_1 : plan404.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 5000 [
    [(11393,0x1)]] (by decide +kernel)
private theorem pq404_2 : plan404.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit404 : plan404.Audit 0 plan404.stop 269014871111036698654060800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq404_0 (Page.DiagAudit.append pq404_1 pq404_2)) (by decide +kernel)

def plan411 : Page := ⟨88021,28892,378125,49,52,36691441,1467,48284,3000,108,48,644,1204,7717⟩
private theorem pq411_0 : plan411.DiagAudit 0 15000 390224364621009369525916800 :=
  Page.packT101_ok 2500 [
    [(2100,0x760f3c8ef89e3b26),(2500,0xe087c77f8987b1f)],
    [(2100,0xec27f95de88faee),(5000,0x1c18b92ae817ae4)],
    [(2100,0x3b0d1e6cfaa0),(7500,0x708ce62ba91)],
    [(2100,0x7010e463a2f),(10000,0x1c37fa1a)],
    [(12500,0x7165)],
    [(15000,0x831)]] (by decide +kernel)
private theorem pq411_1 : plan411.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq411_2 : plan411.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq411_3 : plan411.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit411 : plan411.Audit 0 plan411.stop 390224364621009369525916800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq411_0 pq411_1) (Page.DiagAudit.append pq411_2 pq411_3)) (by decide +kernel)

def plan414 : Page := ⟨88021,28892,398750,61,64,36656641,1467,48284,3000,116,48,409,903,6537⟩
private theorem pq414_0 : plan414.DiagAudit 0 15000 494042913254048412735811200 :=
  Page.packT101_ok 2500 [
    [(2100,0x3817f183caafaa47b2e),(2500,0x3b08de4a39cae9efb26)],
    [(2100,0x7035e373989e8fbaf6),(5000,0x1d85170887aec)],
    [(2100,0x1c0f7901e73faa7),(7500,0x3b0bee69fa99)],
    [(10000,0x701ae44fa20)],
    [(12500,0x7165)],
    [(15000,0x81e)]] (by decide +kernel)
private theorem pq414_1 : plan414.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq414_2 : plan414.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq414_3 : plan414.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit414 : plan414.Audit 0 plan414.stop 494042913254048412735811200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq414_0 pq414_1) (Page.DiagAudit.append pq414_2 pq414_3)) (by decide +kernel)

def plan416 : Page := ⟨88021,28892,421250,67,68,36645041,1467,48284,3000,123,48,393,903,6288⟩
private theorem pq416_0 : plan416.DiagAudit 0 12500 500837377423408325546563200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d81e7193cac78a2bb23),(2500,0x3801712dc96789cfb1b)],
    [(2100,0x703ee383987e8dbae9),(5000,0xec29b955e863ade)],
    [(2100,0x1c1078ffe71ba97),(7500,0x3b0bce67ba88)],
    [(10000,0x700be3fba0b)],
    [(12500,0x714b)]] (by decide +kernel)
private theorem pq416_1 : plan416.DiagAudit 12500 20000 0 :=
  Page.packT101_ok 7500 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq416_2 : plan416.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq416_3 : plan416.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit416 : plan416.Audit 0 plan416.stop 500837377423408325546563200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq416_0 pq416_1) (Page.DiagAudit.append pq416_2 pq416_3)) (by decide +kernel)

def plan446 : Page := ⟨75000,24618,289704,19,20,38896216,1467,48284,3000,52,24,852,700,15001⟩
private theorem pq446_0 : plan446.DiagAudit 0 17000 113907428789352059512627200 :=
  Page.packT101_ok 3400 [
    [(2100,0x1d82df1e7c22ceb33b5f),(3400,0x380ff189d218eb0bb5c)],
    [(2100,0xe04fc707a97bb1c),(6800,0xec2cb97fe93fb17)],
    [(2100,0x3b0c4e6cfaaa),(10200,0x7096e66faa2)],
    [(2100,0x1c2479db),(13600,0x21979cc)],
    [(2100,0x827),(11019,0x801)]] (by decide +kernel)
private theorem pq446_1 : plan446.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit446 : plan446.Audit 0 plan446.stop 113907428789352059512627200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq446_0 pq446_1) (by decide +kernel)

def plan451 : Page := ⟨75000,24618,280473,41,48,38815016,1467,48284,3000,80,48,343,616,6841⟩
private theorem pq451_0 : plan451.DiagAudit 0 11520 161428866179789008640839680 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d859f6993b3f)],
    [(1600,0x1c16393ce8afb1e),(2880,0x1c087910e82bb15)],
    [(1600,0x3b0e4e79faf5),(4320,0x70aee6ffae9)],
    [(1600,0x7079e657ac1),(5760,0x7036e58fab1)],
    [(1600,0x1c4bfa7e),(7200,0x1c3c3a69)],
    [(1960,0x1c26ba19),(8640,0x1c167a0a)],
    [(10080,0x7189)],
    [(11520,0x8cf)]] (by decide +kernel)
private theorem pq451_1 : plan451.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq451_2 : plan451.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq451_3 : plan451.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit451 : plan451.Audit 0 plan451.stop 161428866179789008640839680 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq451_0 pq451_1) (Page.DiagAudit.append pq451_2 pq451_3)) (by decide +kernel)

def plan453 : Page := ⟨75000,24618,334011,57,60,38780216,1467,48284,3000,97,48,367,770,5860⟩
private theorem pq453_0 : plan453.DiagAudit 0 10800 189341555618188321012454400 :=
  Page.packT101_ok 1800 [
    [(1800,0xe045c6c7296bb20)],
    [(1800,0x1c1a3936e843af0),(3600,0x1c0a3902e7b3ae4)],
    [(1800,0x3b0c1e6cbab1),(5400,0x707ee617aa1)],
    [(1800,0x7029e4e7a5b),(7200,0x1c3f7a46)],
    [(9000,0x1c1379c7)],
    [(10800,0x710d)]] (by decide +kernel)
private theorem pq453_1 : plan453.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq453_2 : plan453.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq453_3 : plan453.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit453 : plan453.Audit 0 plan453.stop 189341555618188321012454400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq453_0 pq453_1) (Page.DiagAudit.append pq453_2 pq453_3)) (by decide +kernel)

def plan464 : Page := ⟨52000,17068,342646,1,1,40828628,1467,48284,3000,15,12,520,427,10401⟩
private theorem pq464_0 : plan464.DiagAudit 0 12500 34652200121018209027541856 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c09378947ae5edabbcd),(2500,0x1c4897a923ae0eda3bcd)],
    [(2100,0xe42ef95fe817aaded27bc1),(5000,0x7027e7aa6ed1bbc0)],
    [(2100,0x48e0e673a5cec5bbad),(7500,0x70c5e62ba51ec47bac)],
    [(2100,0x81be3eb9dceb07b8a),(9569,0x1c3779caeae7b89)],
    [(2100,0xe6853b3a),(7069,0x8c5e80bb35)]] (by decide +kernel)
private theorem pq464_1 : plan464.DiagAudit 12500 13364 8950378612317593739264 :=
  Page.packT101_ok 864 [
    [(4569,0x99d)]] (by decide +kernel)
theorem audit464 : plan464.Audit 0 plan464.stop 34661150499630526621281120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq464_0 pq464_1) (by decide +kernel)

def plan472 : Page := ⟨52000,17068,298338,9,9,40805428,1467,48284,3000,24,24,416,341,10401⟩
private theorem pq472_0 : plan472.DiagAudit 0 12960 28040335306978220112245760 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c2df9b7eaf7ba0)],
    [(1600,0x1c16f970ea37b8e),(2880,0x4152ea03b8c)],
    [(1600,0x711be94fb78),(4320,0x70f7e90bb75)],
    [(1600,0x70b3e82bb5a),(5760,0x885e7d7b56)],
    [(1600,0x82de6b7b31),(7200,0x1c64fb2b)],
    [(1600,0x1c4d3af7),(8640,0x2443aee)],
    [(1600,0x222ba9f),(8429,0x2153a91)],
    [(1600,0x7210),(6989,0x9f8)],
    [(5549,0x8cb)]] (by decide +kernel)
private theorem pq472_1 : plan472.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit472 : plan472.Audit 0 plan472.stop 28040335306978220112245760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq472_0 pq472_1) (by decide +kernel)

def plan475 : Page := ⟨52000,17068,277661,12,12,40796728,1467,48284,3000,25,24,416,341,10401⟩
private theorem pq475_0 : plan475.DiagAudit 0 12960 27360231738529032212244480 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c34f9c9eb17b9f)],
    [(1600,0x1c1c797dea47b8c),(2880,0x415dea0fb89)],
    [(1600,0x7121e94bb72),(4320,0x70fae8ffb6f)],
    [(1600,0x70afe80bb50),(5760,0x87de7abb4b)],
    [(1600,0x81be66fb20),(7200,0x1c5f3b19)],
    [(1600,0x1c447adb),(8640,0x23a3ad1)],
    [(1600,0x2137a72),(8429,0x203ba62)],
    [(1600,0x71c8),(6989,0x9ab)],
    [(5549,0x83e)]] (by decide +kernel)
private theorem pq475_1 : plan475.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit475 : plan475.Audit 0 plan475.stop 27360231738529032212244480 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq475_0 pq475_1) (by decide +kernel)

def plan482 : Page := ⟨52000,17068,189046,29,32,40738728,1467,48284,3000,46,24,544,712,6519⟩
private theorem pq482_0 : plan482.DiagAudit 0 9000 19616053474444394639865600 :=
  Page.packT101_ok 1800 [
    [(1800,0x7037e3cb9b2e9e7b3a)],
    [(1800,0x1c14792ee84bafb),(3600,0x7687e7af3)],
    [(1800,0x7076e60fa9c),(5400,0xe257fa90)],
    [(1800,0x1c2bba08),(7200,0x21d39f4)],
    [(9000,0x70ea)]] (by decide +kernel)
private theorem pq482_1 : plan482.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x1)]] (by decide +kernel)
private theorem pq482_2 : plan482.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit482 : plan482.Audit 0 plan482.stop 19616053474444394639865600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq482_0 (Page.DiagAudit.append pq482_1 pq482_2)) (by decide +kernel)

def plan484 : Page := ⟨52000,17068,194461,41,48,40692328,1467,48284,3000,56,24,238,427,4743⟩
private theorem pq484_0 : plan484.DiagAudit 0 9000 26055197913211634311228800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3806714dca1faa33b2f)],
    [(1800,0xec29f961e88fae9),(3600,0x716827ae0)],
    [(1800,0x3b0a8e637a7e),(5400,0xe259fa70)],
    [(2458,0x1c1cb9bc),(7200,0x21a39bc)],
    [(9000,0x872)]] (by decide +kernel)
private theorem pq484_1 : plan484.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x1)]] (by decide +kernel)
private theorem pq484_2 : plan484.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit484 : plan484.Audit 0 plan484.stop 26055197913211634311228800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq484_0 (Page.DiagAudit.append pq484_1 pq484_2)) (by decide +kernel)

def plan491 : Page := ⟨52000,17068,271072,79,80,40599528,1467,48284,3000,81,24,172,427,3432⟩
private theorem pq491_0 : plan491.DiagAudit 0 7200 36288328514465531860531200 :=
  Page.packT101_ok 1800 [
    [(1800,0xec047f209cbef29efafc)],
    [(1800,0x3b05de3a3977e837aa7),(3600,0x3b107c7a9d)],
    [(1969,0x1c01f8b4e59ba21),(5400,0x7074e517a18)],
    [(7200,0x1c0c7942)]] (by decide +kernel)
private theorem pq491_1 : plan491.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq491_2 : plan491.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq491_3 : plan491.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit491 : plan491.Audit 0 plan491.stop 36288328514465531860531200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq491_0 pq491_1) (Page.DiagAudit.append pq491_2 pq491_3)) (by decide +kernel)

def plan492 : Page := ⟨52000,17068,274253,81,90,49018430,1467,48284,3000,82,24,283,712,3386⟩
private theorem pq492_0 : plan492.DiagAudit 0 7200 33112557819923894846265600 :=
  Page.packT101_ok 1800 [
    [(1800,0xec1638d3e5479d3e967ae1)],
    [(1800,0x3b021e2cf948e793a86),(3600,0x3b0071ba7a)],
    [(2015,0x3b074e4bf9f3),(5400,0xe043b9eb)],
    [(7200,0x7103)]] (by decide +kernel)
private theorem pq492_1 : plan492.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq492_2 : plan492.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq492_3 : plan492.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit492 : plan492.Audit 0 plan492.stop 33112557819923894846265600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq492_0 pq492_1) (Page.DiagAudit.append pq492_2 pq492_3)) (by decide +kernel)

def plan507 : Page := ⟨37000,12145,164779,57,64,44869879,1467,48284,3000,48,24,181,380,2891⟩
private theorem pq507_0 : plan507.DiagAudit 0 5500 5630462655120044316643200 :=
  Page.packT101_ok 1100 [
    [(1100,0xec26b961e8cbb07)],
    [(1750,0x3b0e2e737ac4),(2200,0xe0693ab6)],
    [(1750,0x7037e51ba65),(3300,0x1c43ba51)],
    [(2160,0x1c16f9bd),(4400,0x20cb9bd)],
    [(5500,0x8d3)]] (by decide +kernel)
private theorem pq507_1 : plan507.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq507_2 : plan507.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq507_3 : plan507.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit507 : plan507.Audit 0 plan507.stop 5630462655120044316643200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq507_0 pq507_1) (Page.DiagAudit.append pq507_2 pq507_3)) (by decide +kernel)

def plan510 : Page := ⟨37000,12145,195141,81,90,49018430,1467,48284,3000,58,24,151,380,2410⟩
private theorem pq510_0 : plan510.DiagAudit 0 4920 5754423810500786824388640 :=
  Page.packT101_ok 820 [
    [(820,0x7014e2ff96fe89fae5)],
    [(1450,0x1c14f913e773aaf),(1640,0x7606d7aa1)],
    [(1450,0x3b0a2e5ffa6b),(2460,0x7045e53ba59)],
    [(1501,0x700ce41ba0e),(3280,0x1c3279f9)],
    [(4100,0x1c053979)],
    [(4920,0x8c3)]] (by decide +kernel)
private theorem pq510_1 : plan510.DiagAudit 4920 7380 0 :=
  Page.packT101_ok 2460 [
    [(7226,0x1)]] (by decide +kernel)
private theorem pq510_2 : plan510.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq510_3 : plan510.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit510 : plan510.Audit 0 plan510.stop 5754423810500786824388640 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq510_0 pq510_1) (Page.DiagAudit.append pq510_2 pq510_3)) (by decide +kernel)

def plan522 : Page := ⟨88021,28892,500000,11,11,36810341,5473,48752,4404,40,48,3521,2890,17605⟩
private theorem pq522_0 : plan522.DiagAudit 0 16000 1727392992513125356882944000 :=
  Page.packT101_ok 16000 [
    [(16000,0x1c22f9d5eb1fbb3)]] (by decide +kernel)
private theorem pq522_1 : plan522.DiagAudit 16000 22622 49166762920005930066806400 :=
  Page.packT101_ok 6622 [
    [(12893,0x7282)]] (by decide +kernel)
theorem audit522 : plan522.Audit 0 plan522.stop 1776559755433131286949750400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq522_0 pq522_1) (by decide +kernel)

def plan530 : Page := ⟨88021,28892,340000,19,20,36784241,5473,48752,4404,61,48,3521,2890,17605⟩
private theorem pq530_0 : plan530.DiagAudit 0 12000 853252464639891260495232000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c177961e9b3b68)]] (by decide +kernel)
private theorem pq530_1 : plan530.DiagAudit 12000 22622 88066514920710143354978304 :=
  Page.packT101_ok 10622 [
    [(16893,0x71f4)]] (by decide +kernel)
theorem audit530 : plan530.Audit 0 plan530.stop 941318979560601403850210304 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq530_0 pq530_1) (by decide +kernel)

def plan539 : Page := ⟨88021,28892,378125,49,52,36691441,5473,48752,4404,108,48,1544,2890,7717⟩
private theorem pq539_0 : plan539.DiagAudit 0 16800 1048446516696733354366252800 :=
  Page.packT101_ok 8400 [
    [(8400,0x760b7c847a9c7b24)],
    [(16800,0x1c2839e2)]] (by decide +kernel)
private theorem pq539_1 : plan539.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit539 : plan539.Audit 0 plan539.stop 1048446516696733354366252800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq539_0 pq539_1) (by decide +kernel)

def plan540 : Page := ⟨88021,28892,388000,53,56,36679841,5473,48752,4404,112,48,1465,2890,7321⟩
private theorem pq540_0 : plan540.DiagAudit 0 16800 1126216001071013904101836800 :=
  Page.packT101_ok 8400 [
    [(8400,0x760e5c8cfa9dbb23)],
    [(16800,0x1c24b9dc)]] (by decide +kernel)
private theorem pq540_1 : plan540.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit540 : plan540.Audit 0 plan540.stop 1126216001071013904101836800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq540_0 pq540_1) (by decide +kernel)

def plan546 : Page := ⟨88021,28892,436250,71,71,36636341,5473,48752,4404,127,48,1229,2890,6145⟩
private theorem pq546_0 : plan546.DiagAudit 0 16800 1442081848311079912315008000 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d811716bca57aa0bb1c)],
    [(16800,0x1c2739c7)]] (by decide +kernel)
private theorem pq546_1 : plan546.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit546 : plan546.Audit 0 plan546.stop 1442081848311079912315008000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq546_0 pq546_1) (by decide +kernel)

def plan554 : Page := ⟨88021,28892,458846,79,79,36613141,5473,48752,4404,137,48,1162,2890,5809⟩
private theorem pq554_0 : plan554.DiagAudit 0 16800 1565171767400154611634518400 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0193cab789fbb11)],
    [(16800,0x1c2479ae)]] (by decide +kernel)
private theorem pq554_1 : plan554.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit554 : plan554.Audit 0 plan554.stop 1565171767400154611634518400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq554_0 pq554_1) (by decide +kernel)

def plan563 : Page := ⟨75000,24618,438816,6,6,38936816,5473,48752,4404,32,48,3001,2462,15001⟩
private theorem pq563_0 : plan563.DiagAudit 0 12000 534309618929604228412416000 :=
  Page.packT101_ok 12000 [
    [(12000,0x7168eabbbaa)]] (by decide +kernel)
private theorem pq563_1 : plan563.DiagAudit 12000 19275 75540635686944140407785216 :=
  Page.packT101_ok 7275 [
    [(12619,0x20dfaf1)]] (by decide +kernel)
theorem audit563 : plan563.Audit 0 plan563.stop 609850254616548368820201216 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq563_0 pq563_1) (by decide +kernel)

def plan568 : Page := ⟨75000,24618,426035,11,11,38922316,5473,48752,4404,34,48,3001,2462,15001⟩
private theorem pq568_0 : plan568.DiagAudit 0 12000 632235897564309635528448000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fbaf)]] (by decide +kernel)
private theorem pq568_1 : plan568.DiagAudit 12000 19275 67649312260236833633993472 :=
  Page.packT101_ok 7275 [
    [(12619,0x204fad0)]] (by decide +kernel)
theorem audit568 : plan568.Audit 0 plan568.stop 699885209824546469162441472 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq568_0 pq568_1) (by decide +kernel)

def plan572 : Page := ⟨75000,24618,323786,15,16,38907816,5473,48752,4404,45,48,3001,2462,15001⟩
private theorem pq572_0 : plan572.DiagAudit 0 12000 545962231917269808816384000 :=
  Page.packT101_ok 12000 [
    [(12000,0x70ede99bb7b)]] (by decide +kernel)
private theorem pq572_1 : plan572.DiagAudit 12000 19275 21710599901591638940808192 :=
  Page.packT101_ok 7275 [
    [(12619,0x71ce)]] (by decide +kernel)
theorem audit572 : plan572.Audit 0 plan572.stop 567672831818861447757192192 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq572_0 pq572_1) (by decide +kernel)

def plan578 : Page := ⟨75000,24618,274792,33,40,38838216,5473,48752,4404,72,48,1666,2462,8328⟩
private theorem pq578_0 : plan578.DiagAudit 0 16800 529563283891613932623344640 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c1af95ce953b46)],
    [(16219,0x71dd)]] (by decide +kernel)
private theorem pq578_1 : plan578.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit578 : plan578.Audit 0 plan578.stop 529563283891613932623344640 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq578_0 pq578_1) (by decide +kernel)

def plan581 : Page := ⟨75000,24618,334011,57,60,38780216,5473,48752,4404,97,48,1172,2462,5860⟩
private theorem pq581_0 : plan581.DiagAudit 0 16800 692387009315104402995300864 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d85f74947b1d)],
    [(16219,0x7154)]] (by decide +kernel)
private theorem pq581_1 : plan581.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit581 : plan581.Audit 0 plan581.stop 692387009315104402995300864 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq581_0 pq581_1) (by decide +kernel)

def plan594 : Page := ⟨52000,17068,313107,3,3,40822828,5473,48752,4404,18,48,2081,1707,10401⟩
private theorem pq594_0 : plan594.DiagAudit 0 8400 96563696568272061430579200 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c953bba)]] (by decide +kernel)
private theorem pq594_1 : plan594.DiagAudit 8400 13364 20689997435597631421808640 :=
  Page.packT101_ok 4964 [
    [(8669,0xb38)]] (by decide +kernel)
theorem audit594 : plan594.Audit 0 plan594.stop 117253694003869692852387840 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq594_0 pq594_1) (by decide +kernel)

def plan603 : Page := ⟨52000,17068,277661,12,12,40796728,5473,48752,4404,25,48,2081,1707,10401⟩
private theorem pq603_0 : plan603.DiagAudit 0 12400 101998487668035164376988800 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c87bb9f)],
    [(10869,0x7311)]] (by decide +kernel)
private theorem pq603_1 : plan603.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit603 : plan603.Audit 0 plan603.stop 101998487668035164376988800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq603_0 pq603_1) (by decide +kernel)

def plan605 : Page := ⟨52000,17068,224492,15,16,40785128,5473,48752,4404,31,48,2081,1707,10401⟩
private theorem pq605_0 : plan605.DiagAudit 0 12400 82850451812741840695483392 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c78bb75)],
    [(10869,0x7296)]] (by decide +kernel)
private theorem pq605_1 : plan605.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit605 : plan605.Audit 0 plan605.stop 82850451812741840695483392 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq605_0 pq605_1) (by decide +kernel)

def plan619 : Page := ⟨52000,17068,271072,79,80,40599528,5473,48752,4404,81,24,687,1707,3432⟩
private theorem pq619_0 : plan619.DiagAudit 0 12400 136308577882003529121994752 :=
  Page.packT101_ok 6200 [
    [(6200,0xed83871dbcb6769d7af9)],
    [(10869,0x70b3)]] (by decide +kernel)
private theorem pq619_1 : plan619.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit619 : plan619.Audit 0 plan619.stop 136308577882003529121994752 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq619_0 pq619_1) (by decide +kernel)

def plan623 : Page := ⟨37000,12145,222788,3,4,45043879,5473,48752,4404,13,24,1481,1215,7401⟩
private theorem pq623_0 : plan623.DiagAudit 0 6200 15893782867818645753600000 :=
  Page.packT101_ok 6200 [
    [(6200,0x8f1eb0bbb1)]] (by decide +kernel)
private theorem pq623_1 : plan623.DiagAudit 6200 9509 1944122446221170561316864 :=
  Page.packT101_ok 3309 [
    [(5946,0x7306)]] (by decide +kernel)
theorem audit623 : plan623.Audit 0 plan623.stop 17837905314039816314916864 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq623_0 pq623_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
end UnitQuinticGrid7

section UnitQuinticBooks1
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
namespace Iris71.Geo.Radial.Quintic.Catalog
open Atlas71.Physical.Mixed.Numeric
theorem tail75000 : depthTail 75000 24618 = 233863991549338920 := by decide +kernel
theorem drift46 : drift 75000 24618 2019925433 494200 5 901 1 15001 = 265642368307605701249768818785984 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift47 : drift 75000 24618 2019925433 472899 5 901 2 15001 = 252135600577974685264338202521318 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift48 : drift 75000 24618 2019925433 451597 5 901 3 15001 = 238628291337976012888876848781002 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift49 : drift 75000 24618 2019925433 447336 5 901 4 15001 = 234348860273209883027212817592336 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift50 : drift 75000 24618 2019925433 443076 5 901 5 15001 = 230069970718811409555579523879320 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift51 : drift 75000 24618 2019925433 438816 5 901 6 15001 = 225791081164412936083946230166304 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift52 : drift 75000 24618 2019925433 434555 5 901 7 15001 = 221511650099646806222282198977638 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift53 : drift 75000 24618 2019925433 432425 5 901 8 15001 = 218386177628356443516119728399122 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift54 : drift 75000 24618 2019925433 430295 5 901 9 15001 = 215260705157066080809957257820606 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift55 : drift 75000 24618 2019925433 428165 5 901 10 15001 = 212135232685775718103794787242090 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift56 : drift 75000 24618 2019925433 426035 5 901 11 15001 = 209009760214485355397632316663574 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift57 : drift 75000 24618 2019925433 400473 5 901 12 15001 = 193195616808270461491229316654258 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift58 : drift 75000 24618 2019925433 374911 5 901 13 15001 = 177381473402055567584826316644942 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift59 : drift 75000 24618 2019925433 349348 5 901 14 15001 = 161566788485473017288392579159976 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift60 : drift 75000 24618 2019925433 323786 5 901 15 15001 = 145752645079258123381989579150660 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift61 : drift 75000 24618 2019925433 306745 5 901 17 15001 = 132580656127661076986808961710978 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift62 : drift 75000 24618 2019925433 289704 5 901 19 15001 = 119408667176064030591628344271296 := part850_75000_15001.calcDrift (by decide) (by decide) (by decide)
theorem drift63 : drift 75000 24618 2019925433 272662 5 901 21 12984 = 106244628561792699364224830524596 := part850_75000_12983.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift64 : drift 75000 24618 2019925433 272662 5 901 25 10907 = 98595140444998643058061373635956 := part850_75000_10906.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift65 : drift 75000 24618 2019925433 272662 5 901 29 9403 = 91512037526551268237188379465892 := part850_75000_9402.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift66 : drift 75000 24618 2019925433 274792 5 901 33 8328 = 86170221647538851816630591793828 := part850_75000_8327.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift67 : drift 75000 24618 2019925433 280473 5 901 41 6841 = 77860549081838250703148041242432 := part850_75000_6840.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift68 : drift 75000 24618 2019925433 322189 5 901 49 6576 = 87131758711792584836079593091504 := part850_75000_6575.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift69 : drift 75000 24618 2019925433 334011 5 901 57 5860 = 83474365479157694960442072415566 := part850_75000_5859.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift70 : drift 75000 24618 2019925433 339763 5 901 61 5570 = 81908538805836013171607007183696 := part850_75000_5569.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift71 : drift 75000 24618 2019925433 352544 5 901 65 5424 = 83377466632168443228755278914984 := part850_75000_5423.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift72 : drift 75000 24618 2019925433 365325 5 901 69 5295 = 84898657398070543421801539096488 := part850_75000_5294.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift73 : drift 75000 24618 2019925433 377204 5 901 73 5168 = 86106922293526234266683443438728 := part850_75000_5167.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift74 : drift 75000 24618 2019925433 381793 5 901 75 5091 = 86198112269271094493790342764298 := part850_75000_5090.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift75 : drift 75000 24618 2019925433 386381 5 901 77 5018 = 86308046637391207662903638500512 := part850_75000_5017.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift76 : drift 75000 24618 2019925433 390969 5 901 79 4949 = 86435948041979622617690376914970 := part850_75000_4948.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift77 : drift 75000 24618 2019925433 393262 5 901 80 4916 = 86505909966411915490119441435924 := part850_75000_4915.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift78 : drift 75000 24618 2019925433 395557 5 901 81 4884 = 86580733570193553990817427825082 := part850_75000_4883.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
theorem drift79 : drift 75000 24618 2019925433 420070 5 901 91 4617 = 88106875394966505975417714018804 := part850_75000_4616.calcLast (by decide) (by decide) (by decide) (by decide) (by decide)
def b46 : Book := ⟨Grid.plan46,x75000_54946,4105,2019925433,901,3000,970,908,0,840,265642368307605701249768818785984,233863991549338920,136015487046049081962391080⟩
theorem c46 : b46.Checked := ⟨valid75000_54946,Grid.audit46,drift46,tail75000,by decide +kernel⟩
def b47 : Book := ⟨Grid.plan47,x75000_54946,4105,2019925433,901,3000,970,908,0,840,252135600577974685264338202521318,233863991549338920,117783496433372215917617520⟩
theorem c47 : b47.Checked := ⟨valid75000_54946,Grid.audit47,drift47,tail75000,by decide +kernel⟩
def b48 : Book := ⟨Grid.plan48,x75000_54946,4105,2019925433,901,3000,970,908,0,840,238628291337976012888876848781002,233863991549338920,104998068005443241514959280⟩
theorem c48 : b48.Checked := ⟨valid75000_54946,Grid.audit48,drift48,tail75000,by decide +kernel⟩
def b49 : Book := ⟨Grid.plan49,x75000_54946,4105,2019925433,901,3000,970,908,0,840,234348860273209883027212817592336,233863991549338920,104511579868824340925482496⟩
theorem c49 : b49.Checked := ⟨valid75000_54946,Grid.audit49,drift49,tail75000,by decide +kernel⟩
def b50 : Book := ⟨Grid.plan50,x75000_54946,4105,2019925433,901,3000,970,908,0,840,230069970718811409555579523879320,233863991549338920,97900242071669142331106688⟩
theorem c50 : b50.Checked := ⟨valid75000_54946,Grid.audit50,drift50,tail75000,by decide +kernel⟩
def b51 : Book := ⟨Grid.plan51,x75000_54946,4105,2019925433,901,3000,970,908,0,840,225791081164412936083946230166304,233863991549338920,93576368333220295315186656⟩
theorem c51 : b51.Checked := ⟨valid75000_54946,Grid.audit51,drift51,tail75000,by decide +kernel⟩
def b52 : Book := ⟨Grid.plan52,x75000_54946,4105,2019925433,901,3000,970,908,0,840,221511650099646806222282198977638,233863991549338920,89397349264064540352593352⟩
theorem c52 : b52.Checked := ⟨valid75000_54946,Grid.audit52,drift52,tail75000,by decide +kernel⟩
def b53 : Book := ⟨Grid.plan53,x75000_54946,4105,2019925433,901,3000,970,908,0,840,218386177628356443516119728399122,233863991549338920,96517511547704345937032964⟩
theorem c53 : b53.Checked := ⟨valid75000_54946,Grid.audit53,drift53,tail75000,by decide +kernel⟩
def b54 : Book := ⟨Grid.plan54,x75000_54946,4105,2019925433,901,3000,970,908,0,840,215260705157066080809957257820606,233863991549338920,101645580901429135572729264⟩
theorem c54 : b54.Checked := ⟨valid75000_54946,Grid.audit54,drift54,tail75000,by decide +kernel⟩
def b55 : Book := ⟨Grid.plan55,x75000_54946,4105,2019925433,901,3000,970,908,0,840,212135232685775718103794787242090,233863991549338920,105326085731309828208595512⟩
theorem c55 : b55.Checked := ⟨valid75000_54946,Grid.audit55,drift55,tail75000,by decide +kernel⟩
def b56 : Book := ⟨Grid.plan56,x75000_54946,4105,2019925433,901,3000,970,908,0,840,209009760214485355397632316663574,233863991549338920,113607943194513382764151728⟩
theorem c56 : b56.Checked := ⟨valid75000_54946,Grid.audit56,drift56,tail75000,by decide +kernel⟩
def b57 : Book := ⟨Grid.plan57,x75000_54946,4105,2019925433,901,3000,970,908,0,840,193195616808270461491229316654258,233863991549338920,97293026829434604237763848⟩
theorem c57 : b57.Checked := ⟨valid75000_54946,Grid.audit57,drift57,tail75000,by decide +kernel⟩
def b58 : Book := ⟨Grid.plan58,x75000_54946,4105,2019925433,901,3000,970,908,0,840,177381473402055567584826316644942,233863991549338920,85957355307951476059004184⟩
theorem c58 : b58.Checked := ⟨valid75000_54946,Grid.audit58,drift58,tail75000,by decide +kernel⟩
def b59 : Book := ⟨Grid.plan59,x75000_54946,4105,2019925433,901,3000,970,908,0,840,161566788485473017288392579159976,233863991549338920,70307768804888392277301120⟩
theorem c59 : b59.Checked := ⟨valid75000_54946,Grid.audit59,drift59,tail75000,by decide +kernel⟩
def b60 : Book := ⟨Grid.plan60,x75000_54946,4105,2019925433,901,3000,970,908,0,840,145752645079258123381989579150660,233863991549338920,62332446171189826727870064⟩
theorem c60 : b60.Checked := ⟨valid75000_54946,Grid.audit60,drift60,tail75000,by decide +kernel⟩
def b61 : Book := ⟨Grid.plan61,x75000_54946,4105,2019925433,901,3000,970,908,0,840,132580656127661076986808961710978,233863991549338920,58965298473692410608129552⟩
theorem c61 : b61.Checked := ⟨valid75000_54946,Grid.audit61,drift61,tail75000,by decide +kernel⟩
def b62 : Book := ⟨Grid.plan62,x75000_54946,4105,2019925433,901,3000,970,908,0,840,119408667176064030591628344271296,233863991549338920,58482204000923562493032960⟩
theorem c62 : b62.Checked := ⟨valid75000_54946,Grid.audit62,drift62,tail75000,by decide +kernel⟩
def b63 : Book := ⟨Grid.plan63,x75000_54946,4105,2019925433,901,3000,970,908,0,840,106244628561792699364224830524596,233863991549338920,61723791065811873445704384⟩
theorem c63 : b63.Checked := ⟨valid75000_54946,Grid.audit63,drift63,tail75000,by decide +kernel⟩
def b64 : Book := ⟨Grid.plan64,x75000_54946,4105,2019925433,901,3000,970,908,0,840,98595140444998643058061373635956,233863991549338920,70637555183171690248104960⟩
theorem c64 : b64.Checked := ⟨valid75000_54946,Grid.audit64,drift64,tail75000,by decide +kernel⟩
def b65 : Book := ⟨Grid.plan65,x75000_54946,4105,2019925433,901,3000,970,908,0,840,91512037526551268237188379465892,233863991549338920,83520289137730431915667200⟩
theorem c65 : b65.Checked := ⟨valid75000_54946,Grid.audit65,drift65,tail75000,by decide +kernel⟩
def b66 : Book := ⟨Grid.plan66,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86170221647538851816630591793828,233863991549338920,90314597202142516315545600⟩
theorem c66 : b66.Checked := ⟨valid75000_54946,Grid.audit66,drift66,tail75000,by decide +kernel⟩
def b67 : Book := ⟨Grid.plan67,x75000_54946,4105,2019925433,901,3000,970,908,0,840,77860549081838250703148041242432,233863991549338920,104028878342611743453178560⟩
theorem c67 : b67.Checked := ⟨valid75000_54946,Grid.audit67,drift67,tail75000,by decide +kernel⟩
def b68 : Book := ⟨Grid.plan68,x75000_54946,4105,2019925433,901,3000,970,908,0,840,87131758711792584836079593091504,233863991549338920,118248472467642733823476800⟩
theorem c68 : b68.Checked := ⟨valid75000_54946,Grid.audit68,drift68,tail75000,by decide +kernel⟩
def b69 : Book := ⟨Grid.plan69,x75000_54946,4105,2019925433,901,3000,970,908,0,840,83474365479157694960442072415566,233863991549338920,129992424392002767130344960⟩
theorem c69 : b69.Checked := ⟨valid75000_54946,Grid.audit69,drift69,tail75000,by decide +kernel⟩
def b70 : Book := ⟨Grid.plan70,x75000_54946,4105,2019925433,901,3000,970,908,0,840,81908538805836013171607007183696,233863991549338920,141285614999151226590489600⟩
theorem c70 : b70.Checked := ⟨valid75000_54946,Grid.audit70,drift70,tail75000,by decide +kernel⟩
def b71 : Book := ⟨Grid.plan71,x75000_54946,4105,2019925433,901,3000,970,908,0,840,83377466632168443228755278914984,233863991549338920,141065076876650107346668800⟩
theorem c71 : b71.Checked := ⟨valid75000_54946,Grid.audit71,drift71,tail75000,by decide +kernel⟩
def b72 : Book := ⟨Grid.plan72,x75000_54946,4105,2019925433,901,3000,970,908,0,840,84898657398070543421801539096488,233863991549338920,143540589890093686268959200⟩
theorem c72 : b72.Checked := ⟨valid75000_54946,Grid.audit72,drift72,tail75000,by decide +kernel⟩
def b73 : Book := ⟨Grid.plan73,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86106922293526234266683443438728,233863991549338920,143885227652566625605459200⟩
theorem c73 : b73.Checked := ⟨valid75000_54946,Grid.audit73,drift73,tail75000,by decide +kernel⟩
def b74 : Book := ⟨Grid.plan74,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86198112269271094493790342764298,233863991549338920,146090196924104250044647200⟩
theorem c74 : b74.Checked := ⟨valid75000_54946,Grid.audit74,drift74,tail75000,by decide +kernel⟩
def b75 : Book := ⟨Grid.plan75,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86308046637391207662903638500512,233863991549338920,148238875288765597400196000⟩
theorem c75 : b75.Checked := ⟨valid75000_54946,Grid.audit75,drift75,tail75000,by decide +kernel⟩
def b76 : Book := ⟨Grid.plan76,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86435948041979622617690376914970,233863991549338920,143060177706753234759110400⟩
theorem c76 : b76.Checked := ⟨valid75000_54946,Grid.audit76,drift76,tail75000,by decide +kernel⟩
def b77 : Book := ⟨Grid.plan77,x75000_54946,4105,2019925433,901,3000,970,908,0,840,86505909966411915490119441435924,233863991549338920,144023569277686727380012800⟩
theorem c77 : b77.Checked := ⟨valid75000_54946,Grid.audit77,drift77,tail75000,by decide +kernel⟩
def b78 : Book := ⟨Grid.plan78,x75000_54946,4105,2019925433,901,3000,970,908,0,1050,86580733570193553990817427825082,233863991549338920,148567235212316707835846400⟩
theorem c78 : b78.Checked := ⟨valid75000_54946,Grid.audit78,drift78,tail75000,by decide +kernel⟩
def b79 : Book := ⟨Grid.plan79,x75000_54946,4105,2019925433,901,3000,970,908,0,1050,88106875394966505975417714018804,233863991549338920,146978237895768377773470720⟩
theorem c79 : b79.Checked := ⟨valid75000_54946,Grid.audit79,drift79,tail75000,by decide +kernel⟩
theorem col1_0 : Column 970 1038 908 0 840 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c46) (Row.single c47)) (Row.extend 3 (Row.single c48) (Row.single c49))) (Row.extend 6 (Row.extend 5 (Row.single c50) (Row.single c51)) (Row.extend 7 (Row.single c52) (Row.single c53)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c54) (Row.single c55)) (Row.extend 11 (Row.single c56) (Row.single c57))) (Row.extend 14 (Row.extend 13 (Row.single c58) (Row.single c59)) (Row.extend 16 (Row.single c60) (Row.single c61))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c62) (Row.single c63)) (Row.extend 28 (Row.single c64) (Row.single c65))) (Row.extend 48 (Row.extend 40 (Row.single c66) (Row.single c67)) (Row.extend 56 (Row.single c68) (Row.single c69)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c70) (Row.single c71)) (Row.extend 72 (Row.single c72) (Row.single c73))) (Row.extend 78 (Row.extend 76 (Row.single c74) (Row.single c75)) (Row.extend 79 (Row.single c76) (Row.single c77)))))),
   (Row.extend 90 (Row.single c78) (Row.single c79))⟩
def b174 : Book := ⟨Grid.plan174,x75000_54946,4105,2019925433,901,3000,970,820,21,830,265642368307605701249768818785984,233863991549338920,160115883205327168677642000⟩
theorem c174 : b174.Checked := ⟨valid75000_54946,Grid.audit174,drift46,tail75000,by decide +kernel⟩
def b175 : Book := ⟨Grid.plan175,x75000_54946,4105,2019925433,901,3000,970,820,21,830,252135600577974685264338202521318,233863991549338920,142121330374263249846398400⟩
theorem c175 : b175.Checked := ⟨valid75000_54946,Grid.audit175,drift47,tail75000,by decide +kernel⟩
def b176 : Book := ⟨Grid.plan176,x75000_54946,4105,2019925433,901,3000,970,820,21,830,238628291337976012888876848781002,233863991549338920,127678212088023435292346400⟩
theorem c176 : b176.Checked := ⟨valid75000_54946,Grid.audit176,drift48,tail75000,by decide +kernel⟩
def b177 : Book := ⟨Grid.plan177,x75000_54946,4105,2019925433,901,3000,970,820,21,830,234348860273209883027212817592336,233863991549338920,126795122410968765484848000⟩
theorem c177 : b177.Checked := ⟨valid75000_54946,Grid.audit177,drift49,tail75000,by decide +kernel⟩
def b178 : Book := ⟨Grid.plan178,x75000_54946,4105,2019925433,901,3000,970,820,21,830,230069970718811409555579523879320,233863991549338920,120222414342074161547936352⟩
theorem c178 : b178.Checked := ⟨valid75000_54946,Grid.audit178,drift50,tail75000,by decide +kernel⟩
def b179 : Book := ⟨Grid.plan179,x75000_54946,4105,2019925433,901,3000,970,820,21,830,225791081164412936083946230166304,233863991549338920,115217111170372529893842432⟩
theorem c179 : b179.Checked := ⟨valid75000_54946,Grid.audit179,drift51,tail75000,by decide +kernel⟩
def b180 : Book := ⟨Grid.plan180,x75000_54946,4105,2019925433,901,3000,970,820,21,830,221511650099646806222282198977638,233863991549338920,110413971884369311945694016⟩
theorem c180 : b180.Checked := ⟨valid75000_54946,Grid.audit180,drift52,tail75000,by decide +kernel⟩
def b181 : Book := ⟨Grid.plan181,x75000_54946,4105,2019925433,901,3000,970,820,21,830,218386177628356443516119728399122,233863991549338920,114409661392226253468667296⟩
theorem c181 : b181.Checked := ⟨valid75000_54946,Grid.audit181,drift53,tail75000,by decide +kernel⟩
def b182 : Book := ⟨Grid.plan182,x75000_54946,4105,2019925433,901,3000,970,820,21,830,215260705157066080809957257820606,233863991549338920,123431806678162569488225280⟩
theorem c182 : b182.Checked := ⟨valid75000_54946,Grid.audit182,drift54,tail75000,by decide +kernel⟩
def b183 : Book := ⟨Grid.plan183,x75000_54946,4105,2019925433,901,3000,970,820,21,830,212135232685775718103794787242090,233863991549338920,127854171213192364133848320⟩
theorem c183 : b183.Checked := ⟨valid75000_54946,Grid.audit183,drift55,tail75000,by decide +kernel⟩
def b184 : Book := ⟨Grid.plan184,x75000_54946,4105,2019925433,901,3000,970,820,21,830,209009760214485355397632316663574,233863991549338920,132358338708665555383833600⟩
theorem c184 : b184.Checked := ⟨valid75000_54946,Grid.audit184,drift56,tail75000,by decide +kernel⟩
def b185 : Book := ⟨Grid.plan185,x75000_54946,4105,2019925433,901,3000,970,820,21,830,193195616808270461491229316654258,233863991549338920,114138098590299062925565440⟩
theorem c185 : b185.Checked := ⟨valid75000_54946,Grid.audit185,drift57,tail75000,by decide +kernel⟩
def b186 : Book := ⟨Grid.plan186,x75000_54946,4105,2019925433,901,3000,970,820,21,830,177381473402055567584826316644942,233863991549338920,106879447901115453854160000⟩
theorem c186 : b186.Checked := ⟨valid75000_54946,Grid.audit186,drift58,tail75000,by decide +kernel⟩
def b187 : Book := ⟨Grid.plan187,x75000_54946,4105,2019925433,901,3000,970,820,21,830,161566788485473017288392579159976,233863991549338920,88505082301808252490422400⟩
theorem c187 : b187.Checked := ⟨valid75000_54946,Grid.audit187,drift59,tail75000,by decide +kernel⟩
def b188 : Book := ⟨Grid.plan188,x75000_54946,4105,2019925433,901,3000,970,820,21,830,145752645079258123381989579150660,233863991549338920,78172873294694328047992320⟩
theorem c188 : b188.Checked := ⟨valid75000_54946,Grid.audit188,drift60,tail75000,by decide +kernel⟩
def b189 : Book := ⟨Grid.plan189,x75000_54946,4105,2019925433,901,3000,970,820,21,830,132580656127661076986808961710978,233863991549338920,75342019686249799547150400⟩
theorem c189 : b189.Checked := ⟨valid75000_54946,Grid.audit189,drift61,tail75000,by decide +kernel⟩
def b190 : Book := ⟨Grid.plan190,x75000_54946,4105,2019925433,901,3000,970,820,21,830,119408667176064030591628344271296,233863991549338920,71139328841276752447353600⟩
theorem c190 : b190.Checked := ⟨valid75000_54946,Grid.audit190,drift62,tail75000,by decide +kernel⟩
def b191 : Book := ⟨Grid.plan191,x75000_54946,4105,2019925433,901,3000,970,820,21,830,106244628561792699364224830524596,233863991549338920,75743390365318324727654400⟩
theorem c191 : b191.Checked := ⟨valid75000_54946,Grid.audit191,drift63,tail75000,by decide +kernel⟩
def b192 : Book := ⟨Grid.plan192,x75000_54946,4105,2019925433,901,3000,970,820,21,830,98595140444998643058061373635956,233863991549338920,81860324800409954039672640⟩
theorem c192 : b192.Checked := ⟨valid75000_54946,Grid.audit192,drift64,tail75000,by decide +kernel⟩
def b193 : Book := ⟨Grid.plan193,x75000_54946,4105,2019925433,901,3000,970,820,21,830,91512037526551268237188379465892,233863991549338920,97459915257589197948652800⟩
theorem c193 : b193.Checked := ⟨valid75000_54946,Grid.audit193,drift65,tail75000,by decide +kernel⟩
def b194 : Book := ⟨Grid.plan194,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86170221647538851816630591793828,233863991549338920,102391848807909571979481600⟩
theorem c194 : b194.Checked := ⟨valid75000_54946,Grid.audit194,drift66,tail75000,by decide +kernel⟩
def b195 : Book := ⟨Grid.plan195,x75000_54946,4105,2019925433,901,3000,970,820,21,830,77860549081838250703148041242432,233863991549338920,121174729605566189706424320⟩
theorem c195 : b195.Checked := ⟨valid75000_54946,Grid.audit195,drift67,tail75000,by decide +kernel⟩
def b196 : Book := ⟨Grid.plan196,x75000_54946,4105,2019925433,901,3000,970,820,21,830,87131758711792584836079593091504,233863991549338920,129503905315717598060705280⟩
theorem c196 : b196.Checked := ⟨valid75000_54946,Grid.audit196,drift68,tail75000,by decide +kernel⟩
def b197 : Book := ⟨Grid.plan197,x75000_54946,4105,2019925433,901,3000,970,820,21,830,83474365479157694960442072415566,233863991549338920,144582989802129915379920000⟩
theorem c197 : b197.Checked := ⟨valid75000_54946,Grid.audit197,drift69,tail75000,by decide +kernel⟩
def b198 : Book := ⟨Grid.plan198,x75000_54946,4105,2019925433,901,3000,970,820,21,830,81908538805836013171607007183696,233863991549338920,158023785241095455738880000⟩
theorem c198 : b198.Checked := ⟨valid75000_54946,Grid.audit198,drift70,tail75000,by decide +kernel⟩
def b199 : Book := ⟨Grid.plan199,x75000_54946,4105,2019925433,901,3000,970,820,21,830,83377466632168443228755278914984,233863991549338920,154706587232077097350963200⟩
theorem c199 : b199.Checked := ⟨valid75000_54946,Grid.audit199,drift71,tail75000,by decide +kernel⟩
def b200 : Book := ⟨Grid.plan200,x75000_54946,4105,2019925433,901,3000,970,820,21,830,84898657398070543421801539096488,233863991549338920,157702178395902963925601280⟩
theorem c200 : b200.Checked := ⟨valid75000_54946,Grid.audit200,drift72,tail75000,by decide +kernel⟩
def b201 : Book := ⟨Grid.plan201,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86106922293526234266683443438728,233863991549338920,158360394097893596060666880⟩
theorem c201 : b201.Checked := ⟨valid75000_54946,Grid.audit201,drift73,tail75000,by decide +kernel⟩
def b202 : Book := ⟨Grid.plan202,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86198112269271094493790342764298,233863991549338920,160974809183268593772664320⟩
theorem c202 : b202.Checked := ⟨valid75000_54946,Grid.audit202,drift74,tail75000,by decide +kernel⟩
def b203 : Book := ⟨Grid.plan203,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86308046637391207662903638500512,233863991549338920,163427580880489365900249600⟩
theorem c203 : b203.Checked := ⟨valid75000_54946,Grid.audit203,drift75,tail75000,by decide +kernel⟩
def b204 : Book := ⟨Grid.plan204,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86435948041979622617690376914970,233863991549338920,158060412474033597587896320⟩
theorem c204 : b204.Checked := ⟨valid75000_54946,Grid.audit204,drift76,tail75000,by decide +kernel⟩
def b205 : Book := ⟨Grid.plan205,x75000_54946,4105,2019925433,901,3000,970,820,21,830,86505909966411915490119441435924,233863991549338920,159206257111636514440074240⟩
theorem c205 : b205.Checked := ⟨valid75000_54946,Grid.audit205,drift77,tail75000,by decide +kernel⟩
def b206 : Book := ⟨Grid.plan206,x75000_54946,4105,2019925433,901,3000,970,820,21,1050,86580733570193553990817427825082,233863991549338920,166362305762904458492102400⟩
theorem c206 : b206.Checked := ⟨valid75000_54946,Grid.audit206,drift78,tail75000,by decide +kernel⟩
def b207 : Book := ⟨Grid.plan207,x75000_54946,4105,2019925433,901,3000,970,820,21,1050,88106875394966505975417714018804,233863991549338920,161778800300268380708563200⟩
theorem c207 : b207.Checked := ⟨valid75000_54946,Grid.audit207,drift79,tail75000,by decide +kernel⟩
theorem col1_1 : Column 970 1038 820 21 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c174) (Row.single c175)) (Row.extend 3 (Row.single c176) (Row.single c177))) (Row.extend 6 (Row.extend 5 (Row.single c178) (Row.single c179)) (Row.extend 7 (Row.single c180) (Row.single c181)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c182) (Row.single c183)) (Row.extend 11 (Row.single c184) (Row.single c185))) (Row.extend 14 (Row.extend 13 (Row.single c186) (Row.single c187)) (Row.extend 16 (Row.single c188) (Row.single c189))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c190) (Row.single c191)) (Row.extend 28 (Row.single c192) (Row.single c193))) (Row.extend 48 (Row.extend 40 (Row.single c194) (Row.single c195)) (Row.extend 56 (Row.single c196) (Row.single c197)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c198) (Row.single c199)) (Row.extend 72 (Row.single c200) (Row.single c201))) (Row.extend 78 (Row.extend 76 (Row.single c202) (Row.single c203)) (Row.extend 79 (Row.single c204) (Row.single c205)))))),
   (Row.extend 90 (Row.single c206) (Row.single c207))⟩
def b302 : Book := ⟨Grid.plan302,x75000_54946,4105,2019925433,901,3000,970,0,50,830,265642368307605701249768818785984,233863991549338920,178119650426545354468204800⟩
theorem c302 : b302.Checked := ⟨valid75000_54946,Grid.audit302,drift46,tail75000,by decide +kernel⟩
def b303 : Book := ⟨Grid.plan303,x75000_54946,4105,2019925433,901,3000,970,0,50,830,252135600577974685264338202521318,233863991549338920,156464435371021987244342400⟩
theorem c303 : b303.Checked := ⟨valid75000_54946,Grid.audit303,drift47,tail75000,by decide +kernel⟩
def b304 : Book := ⟨Grid.plan304,x75000_54946,4105,2019925433,901,3000,970,0,50,830,238628291337976012888876848781002,233863991549338920,141047327080877872627569600⟩
theorem c304 : b304.Checked := ⟨valid75000_54946,Grid.audit304,drift48,tail75000,by decide +kernel⟩
def b305 : Book := ⟨Grid.plan305,x75000_54946,4105,2019925433,901,3000,970,0,50,830,234348860273209883027212817592336,233863991549338920,146762388110036344727520000⟩
theorem c305 : b305.Checked := ⟨valid75000_54946,Grid.audit305,drift49,tail75000,by decide +kernel⟩
def b306 : Book := ⟨Grid.plan306,x75000_54946,4105,2019925433,901,3000,970,0,50,830,230069970718811409555579523879320,233863991549338920,141367380298217255323224000⟩
theorem c306 : b306.Checked := ⟨valid75000_54946,Grid.audit306,drift50,tail75000,by decide +kernel⟩
def b307 : Book := ⟨Grid.plan307,x75000_54946,4105,2019925433,901,3000,970,0,50,830,225791081164412936083946230166304,233863991549338920,136236251238766955143204800⟩
theorem c307 : b307.Checked := ⟨valid75000_54946,Grid.audit307,drift51,tail75000,by decide +kernel⟩
def b308 : Book := ⟨Grid.plan308,x75000_54946,4105,2019925433,901,3000,970,0,50,830,221511650099646806222282198977638,233863991549338920,131340028827126995814705600⟩
theorem c308 : b308.Checked := ⟨valid75000_54946,Grid.audit308,drift52,tail75000,by decide +kernel⟩
def b309 : Book := ⟨Grid.plan309,x75000_54946,4105,2019925433,901,3000,970,0,50,830,218386177628356443516119728399122,233863991549338920,136495930937523889211642400⟩
theorem c309 : b309.Checked := ⟨valid75000_54946,Grid.audit309,drift53,tail75000,by decide +kernel⟩
def b310 : Book := ⟨Grid.plan310,x75000_54946,4105,2019925433,901,3000,970,0,50,830,215260705157066080809957257820606,233863991549338920,141805701065543118153336000⟩
theorem c310 : b310.Checked := ⟨valid75000_54946,Grid.audit310,drift54,tail75000,by decide +kernel⟩
def b311 : Book := ⟨Grid.plan311,x75000_54946,4105,2019925433,901,3000,970,0,50,830,212135232685775718103794787242090,233863991549338920,147233993357247545458749600⟩
theorem c311 : b311.Checked := ⟨valid75000_54946,Grid.audit311,drift55,tail75000,by decide +kernel⟩
def b312 : Book := ⟨Grid.plan312,x75000_54946,4105,2019925433,901,3000,970,0,50,830,209009760214485355397632316663574,233863991549338920,152749089248123201541998400⟩
theorem c312 : b312.Checked := ⟨valid75000_54946,Grid.audit312,drift56,tail75000,by decide +kernel⟩
def b313 : Book := ⟨Grid.plan313,x75000_54946,4105,2019925433,901,3000,970,0,50,830,193195616808270461491229316654258,233863991549338920,137854835724685358475878400⟩
theorem c313 : b313.Checked := ⟨valid75000_54946,Grid.audit313,drift57,tail75000,by decide +kernel⟩
def b314 : Book := ⟨Grid.plan314,x75000_54946,4105,2019925433,901,3000,970,0,50,830,177381473402055567584826316644942,233863991549338920,123070942297221368663162880⟩
theorem c314 : b314.Checked := ⟨valid75000_54946,Grid.audit314,drift58,tail75000,by decide +kernel⟩
def b315 : Book := ⟨Grid.plan315,x75000_54946,4105,2019925433,901,3000,970,0,50,830,161566788485473017288392579159976,233863991549338920,102380490313465266208512000⟩
theorem c315 : b315.Checked := ⟨valid75000_54946,Grid.audit315,drift59,tail75000,by decide +kernel⟩
def b316 : Book := ⟨Grid.plan316,x75000_54946,4105,2019925433,901,3000,970,0,50,830,145752645079258123381989579150660,233863991549338920,93287297799675178528228800⟩
theorem c316 : b316.Checked := ⟨valid75000_54946,Grid.audit316,drift60,tail75000,by decide +kernel⟩
def b317 : Book := ⟨Grid.plan317,x75000_54946,4105,2019925433,901,3000,970,0,50,830,132580656127661076986808961710978,233863991549338920,86733433165390957975633920⟩
theorem c317 : b317.Checked := ⟨valid75000_54946,Grid.audit317,drift61,tail75000,by decide +kernel⟩
def b318 : Book := ⟨Grid.plan318,x75000_54946,4105,2019925433,901,3000,970,0,50,830,119408667176064030591628344271296,233863991549338920,87054194828506332359923200⟩
theorem c318 : b318.Checked := ⟨valid75000_54946,Grid.audit318,drift62,tail75000,by decide +kernel⟩
def b319 : Book := ⟨Grid.plan319,x75000_54946,4105,2019925433,901,3000,970,0,50,830,106244628561792699364224830524596,233863991549338920,86036488386460610154301440⟩
theorem c319 : b319.Checked := ⟨valid75000_54946,Grid.audit319,drift63,tail75000,by decide +kernel⟩
def b320 : Book := ⟨Grid.plan320,x75000_54946,4105,2019925433,901,3000,970,0,50,830,98595140444998643058061373635956,233863991549338920,93752281734522236357875200⟩
theorem c320 : b320.Checked := ⟨valid75000_54946,Grid.audit320,drift64,tail75000,by decide +kernel⟩
def b321 : Book := ⟨Grid.plan321,x75000_54946,4105,2019925433,901,3000,970,0,50,830,91512037526551268237188379465892,233863991549338920,97911096578411462663961600⟩
theorem c321 : b321.Checked := ⟨valid75000_54946,Grid.audit321,drift65,tail75000,by decide +kernel⟩
def b322 : Book := ⟨Grid.plan322,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86170221647538851816630591793828,233863991549338920,109779441504966175863767040⟩
theorem c322 : b322.Checked := ⟨valid75000_54946,Grid.audit322,drift66,tail75000,by decide +kernel⟩
def b323 : Book := ⟨Grid.plan323,x75000_54946,4105,2019925433,901,3000,970,0,50,830,77860549081838250703148041242432,233863991549338920,121990743853422511476234240⟩
theorem c323 : b323.Checked := ⟨valid75000_54946,Grid.audit323,drift67,tail75000,by decide +kernel⟩
def b324 : Book := ⟨Grid.plan324,x75000_54946,4105,2019925433,901,3000,970,0,50,830,87131758711792584836079593091504,233863991549338920,141708298879985240994566400⟩
theorem c324 : b324.Checked := ⟨valid75000_54946,Grid.audit324,drift68,tail75000,by decide +kernel⟩
def b325 : Book := ⟨Grid.plan325,x75000_54946,4105,2019925433,901,3000,970,0,50,830,83474365479157694960442072415566,233863991549338920,145692342306680375387318400⟩
theorem c325 : b325.Checked := ⟨valid75000_54946,Grid.audit325,drift69,tail75000,by decide +kernel⟩
def b326 : Book := ⟨Grid.plan326,x75000_54946,4105,2019925433,901,3000,970,0,50,830,81908538805836013171607007183696,233863991549338920,159231563837982639107683200⟩
theorem c326 : b326.Checked := ⟨valid75000_54946,Grid.audit326,drift70,tail75000,by decide +kernel⟩
def b327 : Book := ⟨Grid.plan327,x75000_54946,4105,2019925433,901,3000,970,0,50,830,83377466632168443228755278914984,233863991549338920,171253684315621846237939200⟩
theorem c327 : b327.Checked := ⟨valid75000_54946,Grid.audit327,drift71,tail75000,by decide +kernel⟩
def b328 : Book := ⟨Grid.plan328,x75000_54946,4105,2019925433,901,3000,970,0,50,830,84898657398070543421801539096488,233863991549338920,159133980945386397804917760⟩
theorem c328 : b328.Checked := ⟨valid75000_54946,Grid.audit328,drift72,tail75000,by decide +kernel⟩
def b329 : Book := ⟨Grid.plan329,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86106922293526234266683443438728,233863991549338920,175294336986227505217651200⟩
theorem c329 : b329.Checked := ⟨valid75000_54946,Grid.audit329,drift73,tail75000,by decide +kernel⟩
def b330 : Book := ⟨Grid.plan330,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86198112269271094493790342764298,233863991549338920,178049761655533753313462400⟩
theorem c330 : b330.Checked := ⟨valid75000_54946,Grid.audit330,drift74,tail75000,by decide +kernel⟩
def b331 : Book := ⟨Grid.plan331,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86308046637391207662903638500512,233863991549338920,165020478489975254680558080⟩
theorem c331 : b331.Checked := ⟨valid75000_54946,Grid.audit331,drift75,tail75000,by decide +kernel⟩
def b332 : Book := ⟨Grid.plan332,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86435948041979622617690376914970,233863991549338920,159480650349777736911191040⟩
theorem c332 : b332.Checked := ⟨valid75000_54946,Grid.audit332,drift76,tail75000,by decide +kernel⟩
def b333 : Book := ⟨Grid.plan333,x75000_54946,4105,2019925433,901,3000,970,0,50,830,86505909966411915490119441435924,233863991549338920,160741458913416497437731840⟩
theorem c333 : b333.Checked := ⟨valid75000_54946,Grid.audit333,drift77,tail75000,by decide +kernel⟩
def b334 : Book := ⟨Grid.plan334,x75000_54946,4105,2019925433,901,3000,970,0,50,1050,86580733570193553990817427825082,233863991549338920,168017632626541137511315200⟩
theorem c334 : b334.Checked := ⟨valid75000_54946,Grid.audit334,drift78,tail75000,by decide +kernel⟩
def b335 : Book := ⟨Grid.plan335,x75000_54946,4105,2019925433,901,3000,970,0,50,1050,88106875394966505975417714018804,233863991549338920,163364681119560480369331200⟩
theorem c335 : b335.Checked := ⟨valid75000_54946,Grid.audit335,drift79,tail75000,by decide +kernel⟩
theorem col1_2 : Column 970 1038 0 50 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c302) (Row.single c303)) (Row.extend 3 (Row.single c304) (Row.single c305))) (Row.extend 6 (Row.extend 5 (Row.single c306) (Row.single c307)) (Row.extend 7 (Row.single c308) (Row.single c309)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c310) (Row.single c311)) (Row.extend 11 (Row.single c312) (Row.single c313))) (Row.extend 14 (Row.extend 13 (Row.single c314) (Row.single c315)) (Row.extend 16 (Row.single c316) (Row.single c317))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c318) (Row.single c319)) (Row.extend 28 (Row.single c320) (Row.single c321))) (Row.extend 48 (Row.extend 40 (Row.single c322) (Row.single c323)) (Row.extend 56 (Row.single c324) (Row.single c325)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c326) (Row.single c327)) (Row.extend 72 (Row.single c328) (Row.single c329))) (Row.extend 78 (Row.extend 76 (Row.single c330) (Row.single c331)) (Row.extend 79 (Row.single c332) (Row.single c333)))))),
   (Row.extend 90 (Row.single c334) (Row.single c335))⟩
def b430 : Book := ⟨Grid.plan430,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,265642368307605701249768818785984,233863991549338920,225142054408027798627867200⟩
theorem c430 : b430.Checked := ⟨valid75000_54947,Grid.audit430,drift46,tail75000,by decide +kernel⟩
def b431 : Book := ⟨Grid.plan431,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,252135600577974685264338202521318,233863991549338920,200011641870091505140819200⟩
theorem c431 : b431.Checked := ⟨valid75000_54947,Grid.audit431,drift47,tail75000,by decide +kernel⟩
def b432 : Book := ⟨Grid.plan432,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,238628291337976012888876848781002,233863991549338920,182011102824859144984881600⟩
theorem c432 : b432.Checked := ⟨valid75000_54947,Grid.audit432,drift48,tail75000,by decide +kernel⟩
def b433 : Book := ⟨Grid.plan433,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,234348860273209883027212817592336,233863991549338920,181114070791619406225676800⟩
theorem c433 : b433.Checked := ⟨valid75000_54947,Grid.audit433,drift49,tail75000,by decide +kernel⟩
def b434 : Book := ⟨Grid.plan434,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,230069970718811409555579523879320,233863991549338920,169660798309469169258331200⟩
theorem c434 : b434.Checked := ⟨valid75000_54947,Grid.audit434,drift50,tail75000,by decide +kernel⟩
def b435 : Book := ⟨Grid.plan435,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,225791081164412936083946230166304,233863991549338920,180905721962435054893075200⟩
theorem c435 : b435.Checked := ⟨valid75000_54947,Grid.audit435,drift51,tail75000,by decide +kernel⟩
def b436 : Book := ⟨Grid.plan436,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,221511650099646806222282198977638,233863991549338920,175210592317278796273900800⟩
theorem c436 : b436.Checked := ⟨valid75000_54947,Grid.audit436,drift52,tail75000,by decide +kernel⟩
def b437 : Book := ⟨Grid.plan437,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,218386177628356443516119728399122,233863991549338920,181923368841263957549582400⟩
theorem c437 : b437.Checked := ⟨valid75000_54947,Grid.audit437,drift53,tail75000,by decide +kernel⟩
def b438 : Book := ⟨Grid.plan438,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,215260705157066080809957257820606,233863991549338920,188780727541548927625593600⟩
theorem c438 : b438.Checked := ⟨valid75000_54947,Grid.audit438,drift54,tail75000,by decide +kernel⟩
def b439 : Book := ⟨Grid.plan439,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,212135232685775718103794787242090,233863991549338920,175608174744744455462136000⟩
theorem c439 : b439.Checked := ⟨valid75000_54947,Grid.audit439,drift55,tail75000,by decide +kernel⟩
def b440 : Book := ⟨Grid.plan440,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,209009760214485355397632316663574,233863991549338920,181636017495753423794630400⟩
theorem c440 : b440.Checked := ⟨valid75000_54947,Grid.audit440,drift56,tail75000,by decide +kernel⟩
def b441 : Book := ⟨Grid.plan441,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,193195616808270461491229316654258,233863991549338920,178286192342174437696723200⟩
theorem c441 : b441.Checked := ⟨valid75000_54947,Grid.audit441,drift57,tail75000,by decide +kernel⟩
def b442 : Book := ⟨Grid.plan442,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,177381473402055567584826316644942,233863991549338920,160843908423209809882924800⟩
theorem c442 : b442.Checked := ⟨valid75000_54947,Grid.audit442,drift58,tail75000,by decide +kernel⟩
def b443 : Book := ⟨Grid.plan443,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,161566788485473017288392579159976,233863991549338920,136230726442969456297680000⟩
theorem c443 : b443.Checked := ⟨valid75000_54947,Grid.audit443,drift59,tail75000,by decide +kernel⟩
def b444 : Book := ⟨Grid.plan444,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,145752645079258123381989579150660,233863991549338920,129385428525226384819862400⟩
theorem c444 : b444.Checked := ⟨valid75000_54947,Grid.audit444,drift60,tail75000,by decide +kernel⟩
def b445 : Book := ⟨Grid.plan445,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,132580656127661076986808961710978,233863991549338920,119181051763125586057526400⟩
theorem c445 : b445.Checked := ⟨valid75000_54947,Grid.audit445,drift61,tail75000,by decide +kernel⟩
def b446 : Book := ⟨Grid.plan446,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,119408667176064030591628344271296,233863991549338920,113907428789352059512627200⟩
theorem c446 : b446.Checked := ⟨valid75000_54947,Grid.audit446,drift62,tail75000,by decide +kernel⟩
def b447 : Book := ⟨Grid.plan447,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,106244628561792699364224830524596,233863991549338920,104122336923188014087584000⟩
theorem c447 : b447.Checked := ⟨valid75000_54947,Grid.audit447,drift63,tail75000,by decide +kernel⟩
def b448 : Book := ⟨Grid.plan448,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,98595140444998643058061373635956,233863991549338920,129722948958337591463539200⟩
theorem c448 : b448.Checked := ⟨valid75000_54947,Grid.audit448,drift64,tail75000,by decide +kernel⟩
def b449 : Book := ⟨Grid.plan449,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,91512037526551268237188379465892,233863991549338920,134200685361010872061900800⟩
theorem c449 : b449.Checked := ⟨valid75000_54947,Grid.audit449,drift65,tail75000,by decide +kernel⟩
def b450 : Book := ⟨Grid.plan450,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86170221647538851816630591793828,233863991549338920,147677388543454177542389760⟩
theorem c450 : b450.Checked := ⟨valid75000_54947,Grid.audit450,drift66,tail75000,by decide +kernel⟩
def b451 : Book := ⟨Grid.plan451,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,77860549081838250703148041242432,233863991549338920,161428866179789008640839680⟩
theorem c451 : b451.Checked := ⟨valid75000_54947,Grid.audit451,drift67,tail75000,by decide +kernel⟩
def b452 : Book := ⟨Grid.plan452,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,87131758711792584836079593091504,233863991549338920,185152801498031357176953600⟩
theorem c452 : b452.Checked := ⟨valid75000_54947,Grid.audit452,drift68,tail75000,by decide +kernel⟩
def b453 : Book := ⟨Grid.plan453,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83474365479157694960442072415566,233863991549338920,189341555618188321012454400⟩
theorem c453 : b453.Checked := ⟨valid75000_54947,Grid.audit453,drift69,tail75000,by decide +kernel⟩
def b454 : Book := ⟨Grid.plan454,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,81908538805836013171607007183696,233863991549338920,205268632887544990325971200⟩
theorem c454 : b454.Checked := ⟨valid75000_54947,Grid.audit454,drift70,tail75000,by decide +kernel⟩
def b455 : Book := ⟨Grid.plan455,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,83377466632168443228755278914984,233863991549338920,219511895750765653736217600⟩
theorem c455 : b455.Checked := ⟨valid75000_54947,Grid.audit455,drift71,tail75000,by decide +kernel⟩
def b456 : Book := ⟨Grid.plan456,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,84898657398070543421801539096488,233863991549338920,223359691749547505803200000⟩
theorem c456 : b456.Checked := ⟨valid75000_54947,Grid.audit456,drift72,tail75000,by decide +kernel⟩
def b457 : Book := ⟨Grid.plan457,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86106922293526234266683443438728,233863991549338920,223613960632698409536729600⟩
theorem c457 : b457.Checked := ⟨valid75000_54947,Grid.audit457,drift73,tail75000,by decide +kernel⟩
def b458 : Book := ⟨Grid.plan458,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86198112269271094493790342764298,233863991549338920,226667150314281107648582400⟩
theorem c458 : b458.Checked := ⟨valid75000_54947,Grid.audit458,drift74,tail75000,by decide +kernel⟩
def b459 : Book := ⟨Grid.plan459,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86308046637391207662903638500512,233863991549338920,229691621145100610610374400⟩
theorem c459 : b459.Checked := ⟨valid75000_54947,Grid.audit459,drift75,tail75000,by decide +kernel⟩
def b460 : Book := ⟨Grid.plan460,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86435948041979622617690376914970,233863991549338920,222320086888173551918092800⟩
theorem c460 : b460.Checked := ⟨valid75000_54947,Grid.audit460,drift76,tail75000,by decide +kernel⟩
def b461 : Book := ⟨Grid.plan461,x75000_54947,4079,2019925433,901,3000,1000,0,0,830,86505909966411915490119441435924,233863991549338920,223700110792762109188723200⟩
theorem c461 : b461.Checked := ⟨valid75000_54947,Grid.audit461,drift77,tail75000,by decide +kernel⟩
def b462 : Book := ⟨Grid.plan462,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,86580733570193553990817427825082,233863991549338920,235903206923722930141488000⟩
theorem c462 : b462.Checked := ⟨valid75000_54947,Grid.audit462,drift78,tail75000,by decide +kernel⟩
def b463 : Book := ⟨Grid.plan463,x75000_54947,4079,2019925433,901,3000,1000,0,0,1050,88106875394966505975417714018804,233863991549338920,210574428711143352452812800⟩
theorem c463 : b463.Checked := ⟨valid75000_54947,Grid.audit463,drift79,tail75000,by decide +kernel⟩
theorem col1_3 : Column 1000 1467 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c430) (Row.single c431)) (Row.extend 3 (Row.single c432) (Row.single c433))) (Row.extend 6 (Row.extend 5 (Row.single c434) (Row.single c435)) (Row.extend 7 (Row.single c436) (Row.single c437)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c438) (Row.single c439)) (Row.extend 11 (Row.single c440) (Row.single c441))) (Row.extend 14 (Row.extend 13 (Row.single c442) (Row.single c443)) (Row.extend 16 (Row.single c444) (Row.single c445))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c446) (Row.single c447)) (Row.extend 28 (Row.single c448) (Row.single c449))) (Row.extend 48 (Row.extend 40 (Row.single c450) (Row.single c451)) (Row.extend 56 (Row.single c452) (Row.single c453)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c454) (Row.single c455)) (Row.extend 72 (Row.single c456) (Row.single c457))) (Row.extend 78 (Row.extend 76 (Row.single c458) (Row.single c459)) (Row.extend 79 (Row.single c460) (Row.single c461)))))),
   (Row.extend 90 (Row.single c462) (Row.single c463))⟩
def b558 : Book := ⟨Grid.plan558,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,265642368307605701249768818785984,233863991549338920,660332248567335322616813184⟩
theorem c558 : b558.Checked := ⟨valid75000_54962,Grid.audit558,drift46,tail75000,by decide +kernel⟩
def b559 : Book := ⟨Grid.plan559,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,252135600577974685264338202521318,233863991549338920,623585875110938020301546880⟩
theorem c559 : b559.Checked := ⟨valid75000_54962,Grid.audit559,drift47,tail75000,by decide +kernel⟩
def b560 : Book := ⟨Grid.plan560,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,238628291337976012888876848781002,233863991549338920,598875327602427727635360768⟩
theorem c560 : b560.Checked := ⟨valid75000_54962,Grid.audit560,drift48,tail75000,by decide +kernel⟩
def b561 : Book := ⟨Grid.plan561,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,234348860273209883027212817592336,233863991549338920,614636201878544510986604544⟩
theorem c561 : b561.Checked := ⟨valid75000_54962,Grid.audit561,drift49,tail75000,by decide +kernel⟩
def b562 : Book := ⟨Grid.plan562,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,230069970718811409555579523879320,233863991549338920,606233531573336038702634496⟩
theorem c562 : b562.Checked := ⟨valid75000_54962,Grid.audit562,drift50,tail75000,by decide +kernel⟩
def b563 : Book := ⟨Grid.plan563,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,225791081164412936083946230166304,233863991549338920,609850254616548368820201216⟩
theorem c563 : b563.Checked := ⟨valid75000_54962,Grid.audit563,drift51,tail75000,by decide +kernel⟩
def b564 : Book := ⟨Grid.plan564,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,221511650099646806222282198977638,233863991549338920,609302429450623460720807424⟩
theorem c564 : b564.Checked := ⟨valid75000_54962,Grid.audit564,drift52,tail75000,by decide +kernel⟩
def b565 : Book := ⟨Grid.plan565,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,218386177628356443516119728399122,233863991549338920,631656277073120182980397824⟩
theorem c565 : b565.Checked := ⟨valid75000_54962,Grid.audit565,drift53,tail75000,by decide +kernel⟩
def b566 : Book := ⟨Grid.plan566,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,215260705157066080809957257820606,233863991549338920,654169133403810416733470208⟩
theorem c566 : b566.Checked := ⟨valid75000_54962,Grid.audit566,drift54,tail75000,by decide +kernel⟩
def b567 : Book := ⟨Grid.plan567,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,212135232685775718103794787242090,233863991549338920,677035951477769951766624384⟩
theorem c567 : b567.Checked := ⟨valid75000_54962,Grid.audit567,drift55,tail75000,by decide +kernel⟩
def b568 : Book := ⟨Grid.plan568,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,209009760214485355397632316663574,233863991549338920,699885209824546469162441472⟩
theorem c568 : b568.Checked := ⟨valid75000_54962,Grid.audit568,drift56,tail75000,by decide +kernel⟩
def b569 : Book := ⟨Grid.plan569,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,193195616808270461491229316654258,233863991549338920,655076403642667369130649216⟩
theorem c569 : b569.Checked := ⟨valid75000_54962,Grid.audit569,drift57,tail75000,by decide +kernel⟩
def b570 : Book := ⟨Grid.plan570,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,177381473402055567584826316644942,233863991549338920,623999751131367418325197824⟩
theorem c570 : b570.Checked := ⟨valid75000_54962,Grid.audit570,drift58,tail75000,by decide +kernel⟩
def b571 : Book := ⟨Grid.plan571,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,161566788485473017288392579159976,233863991549338920,569163672880848028886992128⟩
theorem c571 : b571.Checked := ⟨valid75000_54962,Grid.audit571,drift59,tail75000,by decide +kernel⟩
def b572 : Book := ⟨Grid.plan572,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,145752645079258123381989579150660,233863991549338920,567672831818861447757192192⟩
theorem c572 : b572.Checked := ⟨valid75000_54962,Grid.audit572,drift60,tail75000,by decide +kernel⟩
def b573 : Book := ⟨Grid.plan573,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,132580656127661076986808961710978,233863991549338920,363328329315403421186543424⟩
theorem c573 : b573.Checked := ⟨valid75000_54962,Grid.audit573,drift61,tail75000,by decide +kernel⟩
def b574 : Book := ⟨Grid.plan574,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,119408667176064030591628344271296,233863991549338920,356302305187098152677869312⟩
theorem c574 : b574.Checked := ⟨valid75000_54962,Grid.audit574,drift62,tail75000,by decide +kernel⟩
def b575 : Book := ⟨Grid.plan575,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,106244628561792699364224830524596,233863991549338920,380956117962326355962997120⟩
theorem c575 : b575.Checked := ⟨valid75000_54962,Grid.audit575,drift63,tail75000,by decide +kernel⟩
def b576 : Book := ⟨Grid.plan576,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,98595140444998643058061373635956,233863991549338920,402433747535687227516614528⟩
theorem c576 : b576.Checked := ⟨valid75000_54962,Grid.audit576,drift64,tail75000,by decide +kernel⟩
def b577 : Book := ⟨Grid.plan577,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,91512037526551268237188379465892,233863991549338920,431880417425638310376304512⟩
theorem c577 : b577.Checked := ⟨valid75000_54962,Grid.audit577,drift65,tail75000,by decide +kernel⟩
def b578 : Book := ⟨Grid.plan578,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86170221647538851816630591793828,233863991549338920,529563283891613932623344640⟩
theorem c578 : b578.Checked := ⟨valid75000_54962,Grid.audit578,drift66,tail75000,by decide +kernel⟩
def b579 : Book := ⟨Grid.plan579,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,77860549081838250703148041242432,233863991549338920,595996700126192013171575808⟩
theorem c579 : b579.Checked := ⟨valid75000_54962,Grid.audit579,drift67,tail75000,by decide +kernel⟩
def b580 : Book := ⟨Grid.plan580,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,87131758711792584836079593091504,233863991549338920,661120663644513147805890048⟩
theorem c580 : b580.Checked := ⟨valid75000_54962,Grid.audit580,drift68,tail75000,by decide +kernel⟩
def b581 : Book := ⟨Grid.plan581,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83474365479157694960442072415566,233863991549338920,692387009315104402995300864⟩
theorem c581 : b581.Checked := ⟨valid75000_54962,Grid.audit581,drift69,tail75000,by decide +kernel⟩
def b582 : Book := ⟨Grid.plan582,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,81908538805836013171607007183696,233863991549338920,754159863454654782875162112⟩
theorem c582 : b582.Checked := ⟨valid75000_54962,Grid.audit582,drift70,tail75000,by decide +kernel⟩
def b583 : Book := ⟨Grid.plan583,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,83377466632168443228755278914984,233863991549338920,812826540485571093105899520⟩
theorem c583 : b583.Checked := ⟨valid75000_54962,Grid.audit583,drift71,tail75000,by decide +kernel⟩
def b584 : Book := ⟨Grid.plan584,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,84898657398070543421801539096488,233863991549338920,844067650681651666892267520⟩
theorem c584 : b584.Checked := ⟨valid75000_54962,Grid.audit584,drift72,tail75000,by decide +kernel⟩
def b585 : Book := ⟨Grid.plan585,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86106922293526234266683443438728,233863991549338920,858489554609511058309598208⟩
theorem c585 : b585.Checked := ⟨valid75000_54962,Grid.audit585,drift73,tail75000,by decide +kernel⟩
def b586 : Book := ⟨Grid.plan586,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86198112269271094493790342764298,233863991549338920,877302872235713842425255168⟩
theorem c586 : b586.Checked := ⟨valid75000_54962,Grid.audit586,drift74,tail75000,by decide +kernel⟩
def b587 : Book := ⟨Grid.plan587,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86308046637391207662903638500512,233863991549338920,897812360867849484104796672⟩
theorem c587 : b587.Checked := ⟨valid75000_54962,Grid.audit587,drift75,tail75000,by decide +kernel⟩
def b588 : Book := ⟨Grid.plan588,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86435948041979622617690376914970,233863991549338920,883195023144558144709382400⟩
theorem c588 : b588.Checked := ⟨valid75000_54962,Grid.audit588,drift76,tail75000,by decide +kernel⟩
def b589 : Book := ⟨Grid.plan589,x75000_54962,3671,2019925433,901,3000,1468,0,0,830,86505909966411915490119441435924,233863991549338920,892194938005503380651698176⟩
theorem c589 : b589.Checked := ⟨valid75000_54962,Grid.audit589,drift77,tail75000,by decide +kernel⟩
def b590 : Book := ⟨Grid.plan590,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,86580733570193553990817427825082,233863991549338920,823050258899881146791779584⟩
theorem c590 : b590.Checked := ⟨valid75000_54962,Grid.audit590,drift78,tail75000,by decide +kernel⟩
def b591 : Book := ⟨Grid.plan591,x75000_54962,3671,2019925433,901,3000,1468,0,0,1050,88106875394966505975417714018804,233863991549338920,912301725174254774329969152⟩
theorem c591 : b591.Checked := ⟨valid75000_54962,Grid.audit591,drift79,tail75000,by decide +kernel⟩
theorem col1_4 : Column 1468 5473 0 0 830 901 3000 :=
  ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c558) (Row.single c559)) (Row.extend 3 (Row.single c560) (Row.single c561))) (Row.extend 6 (Row.extend 5 (Row.single c562) (Row.single c563)) (Row.extend 7 (Row.single c564) (Row.single c565)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c566) (Row.single c567)) (Row.extend 11 (Row.single c568) (Row.single c569))) (Row.extend 14 (Row.extend 13 (Row.single c570) (Row.single c571)) (Row.extend 16 (Row.single c572) (Row.single c573))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c574) (Row.single c575)) (Row.extend 28 (Row.single c576) (Row.single c577))) (Row.extend 48 (Row.extend 40 (Row.single c578) (Row.single c579)) (Row.extend 56 (Row.single c580) (Row.single c581)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c582) (Row.single c583)) (Row.extend 72 (Row.single c584) (Row.single c585))) (Row.extend 78 (Row.extend 76 (Row.single c586) (Row.single c587)) (Row.extend 79 (Row.single c588) (Row.single c589)))))),
   (Row.extend 90 (Row.single c590) (Row.single c591))⟩
end Iris71.Geo.Radial.Quintic.Catalog
end UnitQuinticBooks1
