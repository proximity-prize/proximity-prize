import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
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
