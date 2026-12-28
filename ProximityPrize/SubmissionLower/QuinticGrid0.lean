import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan0 : Page := ⟨88021,28892,580000,1,1,37777996,1038,46438,2910,25,2,337,276,17605⟩
private theorem pq0_0 : plan0.DiagAudit 0 22140 308384212524834923170245460 :=
  Page.packT101_ok 820 [
    [(820,0x76db6db624908928124924924924224908844844224925041141141209128a2f37bd4)],
    [(1450,0xedb6db6d904422422422422422110820820504104104492822504824122520f2fbd3),(1640,0x3b6db6db141028841041041041024a04844925024941124a08a24a2894830f2fbd3)],
    [(1450,0x3b6db6db204a08208208205040a05024a04925024a0822494494184830912f27bd1),(2460,0xedb6db6c4924a04a04a04940924844221108908924a0892892894512912f27bd1)],
    [(1450,0xedb6db6c4924940928124a04924924908921124924941128228928a4122f1fbcf),(3280,0x3b6db6d8844908924924921121028205028141044924a24a25128a2584f1fbcf)],
    [(1450,0x3b6db6db221121124908924224221041041041044860944a0906114832f13bcc),(4100,0xedb6db605041041108221040924924924924940a21208308a0c94514f13bcc)],
    [(1450,0xedb6db6c0a0504110820820502812812492812814492512830912906f0bbca),(4920,0x3b6db6d9128125025024a01121108841108844928224a25128a4192f07bca)],
    [(1450,0x3b6db6d8224940925024924924924844844908928144a0906120c96effbc7),(5740,0xedb6db608844908924841040940940940941044928928a2514522efbbc7)],
    [(1450,0xedb6db641044224844844221041040a0502822112822892912914eefbc4),(6560,0x3b6db6d8128141040a04924921124224908940a24a24a4186194eefbc4)],
    [(1450,0x3b6db6d8940940a05040940924924924924924a21208a2520c96ee3bc1),(7380,0xedb6db621124924921041041028140a0820892824114514522edfbc1)],
    [(1450,0xedb6db621121124924844908841041028208924a25128a28a4ed3bbe),(8200,0x3b6db6d8a05041040924924924224908928144944948a2592ecfbbe)],
    [(1450,0x76db6d9025028208140a0494092490892502892520912c32ebfbba),(9020,0x1db6db621124921041041040a05028141124a24a4192914ebfbba)],
    [(1450,0x1db6db608844924908921108840a0814104494494520ca2eabbb6),(9840,0x76db6d8940a04908924921124221124925125144a4522eabbb6)],
    [(1450,0x76db6d8928128140a04928108924224924a09048948a4e97bb1),(10660,0x1db6db608840a04a05025024924a04a08305209148a2e93bb1)],
    [(1450,0x1db6db6c8208844221108140940924a0504512522914e7bbab),(11480,0xedb6d9121041044208208208141044928945148a4e7bbab)],
    [(1450,0xedb6db044924924921121105040a0884822894914e5fba5),(12300,0x3b6db6c8208908924224221108844941209148a4e5fba5)],
    [(1450,0x3b6db6c4924a04a04924908844208924a25228a4e3fb9e),(13120,0x1db6db208908924924924224224928944a4592e3bb9e)],
    [(1450,0xedb6db204a05028125173e892110890c148248a4e17b95),(13940,0x76db6c8224924924921124224925128a2c96e17b95)],
    [(1450,0x76db6d892814102812492110822492906516debb8b),(14760,0x3b6db628224924224908844845045148b2de7b8b)],
    [(1450,0x3b6db6c4928128124908840a0822830ca4db3b7f),(14133,0x1db6d8925108844208205041128a2916db3b7f)],
    [(1450,0x1db6db20892492110814092494120ca4d73b71),(13313,0xedb6c8924928124924924941861a2d6fb71)],
    [(1450,0xedb6d9025040a0490820814492c96d23b5f),(12493,0x76db645028205028124a08948a4d1fb5f)],
    [(1450,0x76db6db644924204840840a0514bffb1d),(11673,0x3b6db22492814092492506194cb7b48)],
    [(1995,0x76db6db6c492420412410822ae3adc),(10853,0x76d8308208840a04a2524c2fb29)],
    [(2600,0x3b6db6db1081208041294fa7e),(10033,0x1d8a24a0484484824b77b00)],
    [(2600,0x1),(9213,0x1d912494022494a6bac3)],
    [(8393,0x4944208148c7a62)],
    [(7573,0x144925bf9ae)]] (by decide +kernel)
private theorem pq0_1 : plan0.DiagAudit 22140 22622 0 :=
  Page.packT101_ok 482 [
    [(6753,0x1)]] (by decide +kernel)
theorem audit0 : plan0.Audit 0 plan0.stop 308384212524834923170245460 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq0_0 pq0_1) (by decide +kernel)

def plan12 : Page := ⟨88021,28892,440000,13,13,37743196,1038,46438,2910,46,6,742,609,17605⟩
private theorem pq12_0 : plan12.DiagAudit 0 20160 200396019213621022704197184 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6db624a0492102422522d38df7b97)],
    [(1600,0xedb6d8940924204224a2d44dbbb8c),(2880,0x1db6d89249207c924224b2d46db7b8b)],
    [(1600,0x3b6db608924201040a4938d77b7d),(4320,0x76db641118dc20812514d38d73b7d)],
    [(1600,0x1db6d9028120921129a8d27b6d),(5760,0x1db6d91103c92104112d46d1fb6c)],
    [(1600,0x76db140a01021048c4cc3b59),(7200,0x76db2063c20820494938cbfb58)],
    [(1600,0x1db6c892102092534c4fb41),(8640,0x3b6d8a2112104544c47b40)],
    [(1600,0x76db22482412134bc3b23),(10080,0x1db624a2092598bbbb22)],
    [(1600,0x3b6c492082434b17afe),(11520,0x76d914100916b0bafd)],
    [(1600,0xedb30480486a43ad0),(12960,0x1db64502114a33acf)],
    [(1600,0x1db624125d392937a96),(14400,0x76d984092923a94)],
    [(1600,0xedb104027e3a4a),(14493,0x1db22119ce7c7a48)],
    [(1600,0x76c80061f9e5),(13053,0xed9105ff9e2)],
    [(1600,0x1db6c1cf8e6),(11613,0x3b64387955)],
    [(2600,0x3b000),(10173,0x707f)]] (by decide +kernel)
private theorem pq12_1 : plan12.DiagAudit 20160 22622 0 :=
  Page.packT101_ok 2462 [
    [(8733,0x1)]] (by decide +kernel)
theorem audit12 : plan12.Audit 0 plan12.stop 200396019213621022704197184 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq12_0 pq12_1) (by decide +kernel)

def plan13 : Page := ⟨88021,28892,410000,14,14,37740296,1038,46438,2910,50,6,673,552,17605⟩
private theorem pq13_0 : plan13.DiagAudit 0 18720 168268707999857828090838528 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db6db140a04920a393d124a4934da7b86)],
    [(1600,0x1db6d894092482490894936d63b77),(2880,0x1db6d912491cdc924208a2d36d5fb77)],
    [(1600,0x3b6db208920a2cdd025048c6d13b66),(4320,0x76db628214bc140924a29a8d0fb66)],
    [(1600,0x1db6d914090810504536cb3b52),(5760,0x76db200208124a25b4cabb52)],
    [(1600,0x76db644924120928a8c43b3a),(7200,0xedb6009c924924228b8c3bb39)],
    [(1600,0x3b6d8a0492020518bbbb1d),(8640,0x76db32494022526bafb1c)],
    [(1600,0xedb62492082432b13afa),(10080,0x3b6c904412834b07af8)],
    [(1600,0x3b6d912410104a4bace),(11520,0xedb22492432a3bacc)],
    [(1600,0x76d904094ae8e774953a97),(12960,0x3b6c90409293fa95)],
    [(1600,0x76d91040281ba51),(14400,0x1db24090803a4f)],
    [(1600,0x1db6440068b9f7),(14493,0x76c51066f9f4)],
    [(1600,0xedb1047f980),(13053,0x1db2045797c)],
    [(1600,0x76db04d),(11613,0xec1678d3)]] (by decide +kernel)
private theorem pq13_1 : plan13.DiagAudit 18720 22622 0 :=
  Page.packT101_ok 3902 [
    [(10173,0x7000)]] (by decide +kernel)
theorem audit13 : plan13.Audit 0 plan13.stop 168268707999857828090838528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq13_0 pq13_1) (by decide +kernel)

def plan19 : Page := ⟨88021,28892,320000,21,22,37717096,1038,46438,2910,65,12,976,926,15239⟩
private theorem pq19_0 : plan19.DiagAudit 0 17280 134401319415147670761404736 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c50041053ac6fb56)],
    [(1600,0x1db644804d0f292baebffb3f),(2880,0x3b6c081ebc849ab3ebefb3e)],
    [(1600,0xedb1048df20a8b77b25),(4320,0x76d905fe2ab904c8b63b23)],
    [(1600,0xedb1048ff26ffa6ad7b05),(5760,0x3b6c14ba0128abfb02)],
    [(1600,0x76d880004a17ade),(7200,0xedb208169fbadb)],
    [(1600,0xed90195c0092faae),(8640,0x3b6409490faaa)],
    [(1600,0xedb118dc9772817a72),(10080,0x76cc127efa6e)],
    [(1600,0x3b62307936e6bba28),(11520,0x1d990687a22)],
    [(1600,0xed80bae5039c9),(12960,0x3b404c39c2)],
    [(1600,0x7622cb94d),(14400,0x76c273944)],
    [(1600,0x1db0a5),(14493,0x3b099)],
    [(13053,0x7000)]] (by decide +kernel)
private theorem pq19_1 : plan19.DiagAudit 17280 22622 0 :=
  Page.packT101_ok 5342 [
    [(11613,0x1)]] (by decide +kernel)
theorem audit19 : plan19.Audit 0 plan19.stop 134401319415147670761404736 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq19_0 pq19_1) (by decide +kernel)

def plan20 : Page := ⟨88021,28892,320000,23,24,37711296,1038,46438,2910,68,24,1096,1138,13914⟩
private theorem pq20_0 : plan20.DiagAudit 0 15400 155763715975859302184188416 :=
  Page.packT101_ok 1100 [
    [(1100,0x76c074f2c7ca5eeb77b52)],
    [(1750,0xec45b726bc23deb0fb41),(2200,0xec045f221d22beaebb3e)],
    [(1750,0x76c1f7903e633a18ea9bb2e),(3300,0x1d826f1b3d204ea6fb2a)],
    [(1750,0x1d81ef197cadf8a13b17),(4400,0x3803f139c9d8e9e7b13)],
    [(1750,0x76119c927697fafd),(5500,0xec15f8a947af8)],
    [(1750,0x7608bc73708d3ade),(6600,0xe00fc5cf8897ad9)],
    [(1750,0xec28394fe80fabb),(7700,0x1d836767cbab4)],
    [(1750,0xec13f90be72fa91),(8800,0x3a0e5e6dba89)],
    [(1750,0x3b0bbe62ba5f),(9900,0x7605cba56)],
    [(1750,0x3b05de4f7a24),(11000,0xe0483a1a)],
    [(1750,0xec3879dd),(12100,0x1c2ff9d0)],
    [(1750,0x1c1c7987),(13200,0x1c11b977)],
    [(1750,0x3b11b),(14300,0x7107)],
    [(14593,0x7076)]] (by decide +kernel)
private theorem pq20_1 : plan20.DiagAudit 15400 17600 0 :=
  Page.packT101_ok 2200 [
    [(13493,0x800)]] (by decide +kernel)
private theorem pq20_2 : plan20.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 4400 [
    [(11293,0x1)]] (by decide +kernel)
private theorem pq20_3 : plan20.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit20 : plan20.Audit 0 plan20.stop 155763715975859302184188416 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq20_0 pq20_1) (Page.DiagAudit.append pq20_2 pq20_3)) (by decide +kernel)

def plan30 : Page := ⟨88021,28892,398750,61,64,37595296,1038,46438,2910,116,24,708,1561,6537⟩
private theorem pq30_0 : plan30.DiagAudit 0 12600 330820607263294869746860800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6417f91ebca0f31fc8ab5bb25)],
    [(1800,0x1db62075f27fc04a8fafd),(3600,0xed9065e2ef913e5b7a8a63af9)],
    [(1800,0x3b6220b8dee4f380997acb),(5400,0x76c11f8a8e42f9495bac5)],
    [(1800,0xed80cee4e39a5e85ba89),(7200,0x1db020e23f8280fa81)],
    [(2464,0x1db023e27b91be66fa28),(9000,0x1db20663a28)],
    [(10800,0x7624239b0)],
    [(12600,0x1c0eb906)]] (by decide +kernel)
private theorem pq30_1 : plan30.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq30_2 : plan30.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq30_3 : plan30.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit30 : plan30.Audit 0 plan30.stop 330820607263294869746860800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq30_0 pq30_1) (Page.DiagAudit.append pq30_2 pq30_3)) (by decide +kernel)

def plan35 : Page := ⟨88021,28892,440000,72,72,37572096,1038,46438,2910,128,24,661,1561,6112⟩
private theorem pq35_0 : plan35.DiagAudit 0 12600 350928146890768713661555200 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d8000a6f32dc24b27b15)],
    [(1800,0x1db0007bf00f5f2a57aeb),(3600,0x1db10efc11be5bfa8a2bae6)],
    [(1800,0x1db03ae073727dcccf0957ab5),(5400,0x76c1578b0e4379491baaf)],
    [(1800,0x3b601bb8d0e4d399ae813a70),(7200,0x1db02ae247927c7a68)],
    [(9000,0x1db011e21b8fde60ba0b)],
    [(10800,0x7623bb98d)],
    [(12600,0x20678db)]] (by decide +kernel)
private theorem pq35_1 : plan35.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq35_2 : plan35.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq35_3 : plan35.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit35 : plan35.Audit 0 plan35.stop 350928146890768713661555200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq35_0 pq35_1) (Page.DiagAudit.append pq35_2 pq35_3)) (by decide +kernel)

def plan55 : Page := ⟨75000,24618,428165,10,10,39394544,1038,46438,2910,34,6,592,486,15001⟩
private theorem pq55_0 : plan55.DiagAudit 0 18040 105326085731309828208595512 :=
  Page.packT101_ok 820 [
    [(820,0xedb628204840224b31c8e2fbaa)],
    [(1450,0x1db6c8844821025231c8e0fba4),(1640,0x1db6c82040249292899af8e0bba3)],
    [(1450,0x1db6c4940204844b51b54edefb9d),(2460,0x76db22402102524ddadebb9d)],
    [(1450,0x76db14102412494e3adc7b96),(3280,0x76db1245d72104116dcadc3b96)],
    [(1450,0x76db208824121951b3bed9fb8e),(4100,0x3b6c402484114ddad97b8d)],
    [(1450,0x1db6410448fa042495ad6fb85),(4920,0x76d8024204a315ad67b84)],
    [(1450,0x3b6c5024233dd049c8d37b7b),(5740,0x3b6c0c7928121871b19ed33b7a)],
    [(1450,0x76d892410494db0aecffb6f),(6560,0xedb14420506e307ecf7b6e)],
    [(1450,0x1db6409201294acbbb62),(7380,0x1db64484106a2f2ecb3b61)],
    [(1450,0x1db6409258fa054ac6fb53),(8200,0x3b6c512094a2dbec67b52)],
    [(1450,0x1db624926bd1b9e8c8c17b42),(9020,0x76cc940229ac0ec0fb41)],
    [(1450,0xedb040104b8bb3b2e),(9840,0x1db160924c8ba7b2d)],
    [(1450,0x76d8a191c9349d1ab43b17),(10660,0x764890528b33b16)],
    [(1450,0x76c810096abbafc),(11480,0xec910516aabafb)],
    [(1450,0xed890014a1fadc),(12300,0x1d922418a0fada)],
    [(1450,0xed821d9c04967ab5),(12319,0x3b32416953ab3)],
    [(1450,0xed891f3cad7288ba87),(11499,0x76488286fa84)],
    [(1450,0x1db0241b971e77ba4d),(10679,0x1cc8275ba49)],
    [(1450,0x76c14b8c9e50f9c1),(9859,0x3b126039ff)],
    [(2175,0x3b054e36b963),(9039,0xe443f99e)],
    [(2600,0x3b02a),(8219,0x21cb918)],
    [(7399,0x84a)]] (by decide +kernel)
private theorem pq55_1 : plan55.DiagAudit 18040 19275 0 :=
  Page.packT101_ok 1235 [
    [(6579,0x1)]] (by decide +kernel)
theorem audit55 : plan55.Audit 0 plan55.stop 105326085731309828208595512 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq55_0 pq55_1) (by decide +kernel)

def plan66 : Page := ⟨75000,24618,274792,33,40,39307544,1038,46438,2910,72,12,668,988,8328⟩
private theorem pq66_0 : plan66.DiagAudit 0 12960 90314597202142516315545600 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db6c4820008aac23b41)],
    [(1600,0x3b6c880098ee498b83b21),(2880,0x3b6c489ae37782528b6bb1f)],
    [(1600,0xedb12013ce408abfaf8),(4320,0xedb02ce1db92498aa3af6)],
    [(1600,0x1db607dc805e7829c7ac5),(5760,0xedb304889a7ac1)],
    [(1600,0x3b6c40221cb570893a83),(7200,0x3b66490863a7e)],
    [(1600,0xedb003bf956e703a2c),(8640,0xed9026c7a25)],
    [(1913,0x3b6c0df8b0e4af9ae),(10080,0x3b2249f9ae)],
    [(11520,0x76c193906)],
    [(12960,0x802)]] (by decide +kernel)
private theorem pq66_1 : plan66.DiagAudit 12960 17280 0 :=
  Page.packT101_ok 4320 [
    [(11659,0x1)]] (by decide +kernel)
private theorem pq66_2 : plan66.DiagAudit 17280 18720 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq66_3 : plan66.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit66 : plan66.Audit 0 plan66.stop 90314597202142516315545600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq66_0 pq66_1) (Page.DiagAudit.append pq66_2 pq66_3)) (by decide +kernel)

def plan71 : Page := ⟨75000,24618,352544,65,68,39226344,1038,46438,2910,102,24,552,1251,5424⟩
private theorem pq71_0 : plan71.DiagAudit 0 12100 141065076876650107346668800 :=
  Page.packT101_ok 1100 [
    [(1100,0xed81ff03b7946e68796afbb1c)],
    [(1750,0x3b602af909e5a784a67aff),(2200,0x7601cf8d6e4ef9aa33afa)],
    [(1750,0x76c1838257cc9f29bbadd),(3300,0xec07f889e3d78697bad7)],
    [(1750,0x7621d78e2e54b9c5e8f3ab5),(4400,0x3b02fe28f848a7aad)],
    [(1750,0x1d808de417981e807a84),(5500,0xec10b807aba7b)],
    [(1827,0x3b023e29f92de6dfa47),(6600,0x3b1067fa3e)],
    [(7700,0x3b625139f3)],
    [(8800,0xe4347996)],
    [(9900,0x1c0f791e)],
    [(11000,0x87d)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq71_1 : plan71.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq71_2 : plan71.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq71_3 : plan71.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit71 : plan71.Audit 0 plan71.stop 141065076876650107346668800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq71_0 pq71_1) (Page.DiagAudit.append pq71_2 pq71_3)) (by decide +kernel)

def plan106 : Page := ⟨52000,17068,267891,77,78,41497051,1038,46438,2910,79,12,386,947,3480⟩
private theorem pq106_0 : plan106.DiagAudit 0 7700 22684085701869144402234000 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6d880096ee414adfaf9)],
    [(1750,0x3b6c081a5c95ce68b909fbac9),(2200,0x76d9840969d3ac4)],
    [(1750,0xedb1007c728bc1e5e8dfa8b),(3300,0x1db324848aba85)],
    [(1750,0x3b6c03d704a3981e777a3c),(4400,0x76cc90733a34)],
    [(5500,0xedb105479c9)],
    [(6600,0x7662a7936)],
    [(7700,0x85d)]] (by decide +kernel)
private theorem pq106_1 : plan106.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq106_2 : plan106.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq106_3 : plan106.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit106 : plan106.Audit 0 plan106.stop 22684085701869144402234000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq106_0 pq106_1) (Page.DiagAudit.append pq106_2 pq106_3)) (by decide +kernel)

def plan113 : Page := ⟨37000,12145,214381,7,8,45501607,1038,46438,2910,17,3,293,241,7401⟩
private theorem pq113_0 : plan113.DiagAudit 0 8740 2381029759898421061729560 :=
  Page.packT101_ok 460 [
    [(460,0xedb62502412494d5ad9fb8d)],
    [(920,0xedb6410242397d14a3ad73b85)],
    [(1380,0x3b6cc20490492dbad43b7c)],
    [(1250,0x3b6c502482424db10ed0fb71),(1840,0x1db144908229d8d07b71)],
    [(1250,0x76d8242f3a04129bacd3b66),(2300,0x3b645040245caccbb65)],
    [(1250,0x1db6281209094ac8fb58),(2760,0x76cc841029bac87b58)],
    [(1250,0x3b608222bc921bac43b49),(3220,0xed98441293ac3bb49)],
    [(1250,0x76c5024b4f4138bebb38),(3680,0xed8928ac7453abe3b37)],
    [(1250,0x1db224024a8b8bb25),(4140,0x3b628824c6b7fb24)],
    [(1250,0x3b64480118b1bb0e),(4600,0x3b22513ee8a8b0fb0d)],
    [(1250,0x76c500096a97af3),(5060,0x1c904036a8baf2)],
    [(1250,0x76c482603a29ffad4),(5520,0x38a24249efad2)],
    [(1250,0xed891d1c8494faae),(5980,0x72409493baac)],
    [(1250,0x1db104acf487ba81),(6166,0xe2882863a7f)],
    [(1250,0x1db2143c173e77ba4b),(5706,0x1c502763a48)],
    [(1250,0xec091ce643a07),(5246,0x520623a03)],
    [(1250,0x1d90abe4b39af),(4786,0xb04879ab)],
    [(4326,0xec253932)],
    [(3866,0x707c)]] (by decide +kernel)
private theorem pq113_1 : plan113.DiagAudit 8740 9509 0 :=
  Page.packT101_ok 769 [
    [(3406,0x1)]] (by decide +kernel)
theorem audit113 : plan113.Audit 0 plan113.stop 2381029759898421061729560 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq113_0 pq113_1) (by decide +kernel)

def plan136 : Page := ⟨88021,28892,505000,9,9,36816141,1038,46614,2847,40,12,1128,926,17605⟩
private theorem pq136_0 : plan136.DiagAudit 0 21600 274781745299900526248727936 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c882507a05ab0ebe3b3bede7bad)],
    [(1600,0x3b624100b8b83b29edafba4),(2880,0x1d8900a3f0928aeb6bb25eda7ba4)],
    [(1600,0x76c4800a6b17b14ed73b9b),(4320,0x7640915e448afbb0fed6bb9a)],
    [(1600,0x76c853f2026a9fafbed2bb8f),(5760,0xec80dde038a7faf6ed23b8e)],
    [(1600,0x1d9104b9712adfecd7b81),(7200,0x1d889de0a49efadaeccbb80)],
    [(1600,0xecc3df20ccf4977abfec73b71),(8640,0x3b054e09494bab8ec67b70)],
    [(1600,0x76424b805a98ebffb5d),(10080,0x1d890a290ebefb5c)],
    [(1600,0xec4119e1a6beb6fb45),(11520,0x39125a61eb5bb43)],
    [(1600,0x1d90c8e0234eac3b26),(12960,0x7221229eaabb24)],
    [(1600,0x3b01d1cb6789ebaff),(14400,0xe601e4e9cfafc)],
    [(1600,0x760f7c86708dbacd),(14493,0x1c878f88b7ac9)],
    [(1600,0xec247936e77ba89),(13053,0x710747a84)],
    [(1600,0x3b054e45f9e2),(11613,0xe0553a23)],
    [(2600,0x3b0e8),(10173,0x1c26b992)],
    [(8733,0x895)]] (by decide +kernel)
private theorem pq136_1 : plan136.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit136 : plan136.Audit 0 plan136.stop 274781745299900526248727936 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq136_0 pq136_1) (by decide +kernel)

def plan145 : Page := ⟨88021,28892,350000,18,18,36790041,1038,46614,2847,59,24,1500,1231,17605⟩
private theorem pq145_0 : plan145.DiagAudit 0 17280 173934748309619311898834304 :=
  Page.packT101_ok 1440 [
    [(1440,0xec06bf2b5d268ebbfb69)],
    [(1600,0x1c04b7243c23feb43b56),(2880,0x1d838f201da2eeb1fb54)],
    [(1600,0x3b01c3c211eab3b40),(4320,0x3810f177d1fdea8bb3d)],
    [(1600,0x3b097e4df9dbea0fb25),(5760,0x3b06be44f9c4e9dfb21)],
    [(1600,0x76081c76f694bb05),(7200,0xe01bc183e913b00)],
    [(1600,0xec25f955e863add),(8640,0x716823ad8)],
    [(1600,0x1c0c38ffe74faad),(10080,0x3b0dae6ffaa6)],
    [(1600,0x3b098e603a71),(11520,0xe05a3a68)],
    [(1600,0x7016e46ba25),(12960,0x1c3f3a1a)],
    [(1600,0x1c2639c4),(14400,0x1c1c79b6)],
    [(1600,0x3b146),(14493,0x7133)],
    [(1600,0x7099),(13053,0x87e)]] (by decide +kernel)
private theorem pq145_1 : plan145.DiagAudit 17280 22622 0 :=
  Page.packT101_ok 5342 [
    [(11613,0x800)]] (by decide +kernel)
theorem audit145 : plan145.Audit 0 plan145.stop 173934748309619311898834304 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq145_0 pq145_1) (by decide +kernel)

def plan149 : Page := ⟨88021,28892,320000,25,28,36761041,1038,46614,2847,72,24,1300,1468,12800⟩
private theorem pq149_0 : plan149.DiagAudit 0 17280 187780868758943503966347264 :=
  Page.packT101_ok 1440 [
    [(1440,0x76008cf315d274eba7b56)],
    [(1600,0x3b60bfc6b729fc248eb1fb3f),(2880,0xec4587259d235eaf7b3b)],
    [(1600,0xec4457217cc77aa7bb23),(4320,0x1d82ef1c7c1ffea4fb1f)],
    [(1600,0x3b0179ca4f49bbb01),(5760,0x3b08de4879c0e987afc)],
    [(1600,0x760bfc7c708d7ad7),(7200,0x7604dc647a897ad1)],
    [(1600,0xec25f941e7c3aa4),(8640,0x3b10773a9d)],
    [(1600,0xec07f8dce673a64),(10080,0x3b0aee60fa5a)],
    [(1600,0x3b05de4d3a12),(11520,0xe2453a06)],
    [(1600,0xec2bb9a9),(12960,0x1c213999)],
    [(1761,0x3b113),(14400,0x7106)],
    [(14493,0x7034)],
    [(13053,0x1)]] (by decide +kernel)
private theorem pq149_1 : plan149.DiagAudit 17280 21600 0 :=
  Page.packT101_ok 4320 [
    [(11613,0x1)]] (by decide +kernel)
private theorem pq149_2 : plan149.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit149 : plan149.Audit 0 plan149.stop 187780868758943503966347264 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq149_0 (Page.DiagAudit.append pq149_1 pq149_2)) (by decide +kernel)

def plan159 : Page := ⟨88021,28892,413750,65,66,36650841,1038,46614,2847,120,24,733,1664,6366⟩
private theorem pq159_0 : plan159.DiagAudit 0 12600 347241989495506323536208000 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8004178337c26b5bb23)],
    [(1800,0x1db1007d7067f94a93afb),(3600,0xed8878e32f920e5dfa8a63af6)],
    [(1800,0x1db0127c76728fcd27299bac8),(5400,0xed80b7e45b9695fac2)],
    [(1800,0x3b621db8dae5079aae85fa86),(7200,0x1db032e27392813a7e)],
    [(9000,0x1db02ae28791ae667a25)],
    [(10800,0x76442b9ad)],
    [(12600,0x1c0f3902)]] (by decide +kernel)
private theorem pq159_1 : plan159.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq159_2 : plan159.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq159_3 : plan159.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit159 : plan159.Audit 0 plan159.stop 347241989495506323536208000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq159_0 pq159_1) (Page.DiagAudit.append pq159_2 pq159_3)) (by decide +kernel)

def plan169 : Page := ⟨88021,28892,456154,78,78,36616041,1038,46614,2847,135,24,650,1604,5849⟩
private theorem pq169_0 : plan169.DiagAudit 0 12600 387685681745441629199299200 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6244e70483807c7a4b33b14)],
    [(1800,0x76d8818fc8872b7c02a63ae9),(3600,0x1db600131e603a6a33ae4)],
    [(1800,0x1db0007ef2a1cd370963ab3),(5400,0x3b603dc0c8e47f84923aac)],
    [(1800,0x3b6021f8e3e5079a2e81ba6d),(7200,0x1db044e29b847cfa64)],
    [(9000,0x3b6037c45f2613a06)],
    [(10800,0x7643bf986)],
    [(12600,0x205f8d1)]] (by decide +kernel)
private theorem pq169_1 : plan169.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq169_2 : plan169.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq169_3 : plan169.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit169 : plan169.Audit 0 plan169.stop 387685681745441629199299200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq169_0 pq169_1) (Page.DiagAudit.append pq169_2 pq169_3)) (by decide +kernel)

def plan174 : Page := ⟨75000,24618,494200,1,1,38951316,1038,46614,2847,21,5,948,777,15001⟩
private theorem pq174_0 : plan174.DiagAudit 0 18000 160081466541163534191870000 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c9040a04841065a8e5aefbbd4)],
    [(1800,0xed91409248250693adbcf8edbbcf),(3600,0x3b624a04924245a925aedbbcf)],
    [(1800,0x1db14422092112cc92b8eeebbbc9),(5400,0x3b64504102496554d03daeb7bc9)],
    [(1800,0x76c512412420d376b7fee8fbc1),(7200,0x76c8a0492494d58d57b7eee8bbc1)],
    [(1800,0x1db124920925376b6cee57bb8),(9000,0x1db1250248694acf7b6bee53bb7)],
    [(1800,0x76c8904840b76b53ee0bbab),(10800,0x764504092625c9eb51ee07baa)],
    [(1800,0xed8920840c6bd7b31eda3b99),(12600,0x3b144921192b2eed9fb98)],
    [(1800,0x3b624929dc932affed07b7d),(12019,0x1c58249362fbed03b7d)],
    [(1800,0x3b204025ab0ec0fb50),(10219,0x76448462aaec03b4f)],
    [(2600,0xec04f720bcb7f0937abf),(8419,0xa24cbaaa17af2)]] (by decide +kernel)
private theorem pq174_1 : plan174.DiagAudit 18000 19275 34416664163634485772000 :=
  Page.packT101_ok 1275 [
    [(6619,0x104c39e0)]] (by decide +kernel)
theorem audit174 : plan174.Audit 0 plan174.stop 160115883205327168677642000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq174_0 pq174_1) (by decide +kernel)

def plan178 : Page := ⟨75000,24618,443076,5,5,38939716,1038,46614,2847,30,12,997,818,15001⟩
private theorem pq178_0 : plan178.DiagAudit 0 18700 120222414342074161547936352 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d89002aaf3b18edafbb0)],
    [(1750,0x1d8025efa8a9fb08ed83baa),(2200,0xec0cba1ffcb8a7fb03ed7bba9)],
    [(1750,0x1d89055fa6a3faf5ed53ba3),(3300,0x3b12507b6a1faf1ed47ba2)],
    [(1750,0x3b024c3949d7ae1ed17b9b),(4400,0x7644249b3adced0fb9a)],
    [(1750,0x3b200baf6967acaecd7b91),(5500,0xec80893fac4eccbb90)],
    [(1750,0x7620a5728e3ab0ec8fb86),(6600,0x1c8148b7aa9ec7fb85)],
    [(1750,0xe208d70853a93ec37b7a),(7700,0x1d88281fa8bec27b79)],
    [(1750,0x1d88e4e2271ebd3b6b),(8800,0x7302a68ebc3b69)],
    [(1750,0x1c8537261d24aeb5fb59),(9900,0x3b2231e240eb4bb57)],
    [(1750,0x701e3ca1dead7b43),(11000,0xe24a10eabbb41)],
    [(1750,0x388a6e5179e7ea2fb28),(12100,0x1c41d8ea0fb26)],
    [(1750,0xe099c7c7695fb06),(12519,0x1c8194e93bb03)],
    [(1750,0x384c7285fad9),(11419,0x70682fad5)],
    [(1750,0x1c06f8eee70fa9e),(10319,0xe26d3a98)],
    [(2250,0x703be4efa41),(9219,0x124efa41)],
    [(2600,0x70e4),(8119,0x220b9bb)],
    [(7019,0x8c4)]] (by decide +kernel)
private theorem pq178_1 : plan178.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    [(5919,0x1)]] (by decide +kernel)
theorem audit178 : plan178.Audit 0 plan178.stop 120222414342074161547936352 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq178_0 pq178_1) (by decide +kernel)

def plan180 : Page := ⟨75000,24618,434555,7,7,38933916,1038,46614,2847,34,12,1067,875,15001⟩
private theorem pq180_0 : plan180.DiagAudit 0 17600 110413902088799709737553216 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d882018ac3b0aed73ba2)],
    [(1750,0x1db10024a63af7ed3bb9a),(2200,0x1d81bf0498a43af2ed33b99)],
    [(1750,0x3b100149fbae2ed03b91),(3300,0x7624169d7addecf7b90)],
    [(1750,0x3b100c77698bacbecbfb86),(4400,0x76441495fac5ecb3b85)],
    [(1750,0x3b223df90907ab1ec6fb7a),(5500,0xec4848dbaaaec63b79)],
    [(1750,0xec461702a93ec17b6c),(6600,0x3902aa8bec07b6b)],
    [(1750,0x1c4900e5271ebb3b5c),(7700,0x3b106268eb9fb5a)],
    [(1750,0x1d88c4e124beb3bb49),(8800,0x39925be241eb27b47)],
    [(1750,0x1d8108e64ba1eeab3b32),(9900,0xe24a12ea97b2f)],
    [(1750,0x7005579eaea0bb15),(11000,0xe801dce9efb13)],
    [(1750,0x760ddc8676947af3),(12100,0x1c8797a923af0)],
    [(1750,0x1c45af0857ac8),(12519,0x71482bac4)],
    [(1750,0x1c123907e727a90),(11419,0x50ede6efa8b)],
    [(1750,0x7090e5a3a46),(10319,0xe055ba3f)],
    [(9219,0x1c3279d5)],
    [(2600,0x7031),(8119,0x934)]] (by decide +kernel)
private theorem pq180_1 : plan180.DiagAudit 17600 19275 69795569602208140800 :=
  Page.packT101_ok 1675 [
    [(7019,0x80a)]] (by decide +kernel)
theorem audit180 : plan180.Audit 0 plan180.stop 110413971884369311945694016 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq180_0 pq180_1) (by decide +kernel)

def plan189 : Page := ⟨75000,24618,306745,17,18,38902016,1038,46614,2847,49,12,1157,950,15001⟩
private theorem pq189_0 : plan189.DiagAudit 0 14400 75342019686249799547150400 :=
  Page.packT101_ok 1800 [
    [(1800,0xed8a00026ad3ec87b68)],
    [(1800,0x1db1009d7252a0ebe7b4b),(3600,0x76c8826a98ebd3b4a)],
    [(1800,0x3b6246c7271c9ab1bb26),(5400,0x76c9119e9257eb03b24)],
    [(1800,0xed8026dcd278a1baf5),(7200,0x76448a9fbaf2)],
    [(1800,0x3b016dc1b1e8c7ab3),(9000,0xed01289faaf)],
    [(1800,0x76027792ee707a58),(10800,0x3b106d3a53)],
    [(1800,0x3b079e49f9d9),(12600,0xe24539d1)],
    [(1800,0xec11391e),(12019,0x1c09b912)]] (by decide +kernel)
private theorem pq189_1 : plan189.DiagAudit 14400 19275 0 :=
  Page.packT101_ok 4875 [
    [(10219,0x7000)]] (by decide +kernel)
theorem audit189 : plan189.Audit 0 plan189.stop 75342019686249799547150400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq189_0 pq189_1) (by decide +kernel)

def plan210 : Page := ⟨52000,17068,313107,3,3,40822828,1038,46614,2847,18,6,667,547,10401⟩
private theorem pq210_0 : plan210.DiagAudit 0 13200 19864734768710053208474400 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d902090a2c4ec2fb4dee23bb9)],
    [(1750,0x1d9024b7f422a8ebd3b3bedf3bb2),(2200,0x3b2280492a1ebc3b39edebbb1)],
    [(1750,0x7624105287eb67b26edb7ba9),(3300,0xecc840bab53b24edb3ba8)],
    [(1750,0x1c890036ae7b0eed6fb9e),(4400,0xec4924a59ead3b0aed6bb9d)],
    [(1750,0xe4861725eba6a53af0ed17b90),(5500,0x3b120a6a37aeced0fb8f)],
    [(1750,0x72201299bacbecabb7f),(6600,0x71448fa497bac6eca3b7e)],
    [(1750,0xe40153ea29dec23b68),(7700,0x1c482893a97ec17b67)],
    [(1750,0x1c80f8e1a62eb6bb4a),(8800,0x398dfe9259eb5bb48)],
    [(1750,0x3b120bc212ea6fb1f),(8269,0xe24a07ea57b1d)],
    [(1750,0x760ddc83f4903add),(7169,0x2876f88dfada)],
    [(6069,0x398d3e673a67)],
    [(2600,0x2127942),(4969,0x216f971)]] (by decide +kernel)
private theorem pq210_1 : plan210.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    [(3869,0x1)]] (by decide +kernel)
theorem audit210 : plan210.Audit 0 plan210.stop 19864734768710053208474400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq210_0 pq210_1) (by decide +kernel)

def plan232 : Page := ⟨52000,17068,253292,69,72,40622728,1038,46614,2847,74,24,529,1227,3671⟩
private theorem pq232_0 : plan232.DiagAudit 0 8200 25198428654956257546811520 :=
  Page.packT101_ok 820 [
    [(820,0x1c04071f7cbdf6a1fb0d)],
    [(1450,0xec0cb8b6e4f79c9e96baed),(1640,0x760e7c817890fae4)],
    [(1450,0x3b065e3db98be89bac6),(2460,0xe02dc5876833abc)],
    [(1450,0x7006e28b942e7a7a97),(3280,0x1d8287272ba8b)],
    [(1450,0xec0ff8ede687a5e),(4100,0x3b0a8e5efa50)],
    [(1880,0x3b067e4c3a06),(4920,0xe446fa06)],
    [(5740,0xec28f9aa)],
    [(6560,0x2013934)],
    [(7380,0x895)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq232_1 : plan232.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq232_2 : plan232.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq232_3 : plan232.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit232 : plan232.Audit 0 plan232.stop 25198428654956257546811520 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq232_0 pq232_1) (Page.DiagAudit.append pq232_2 pq232_3)) (by decide +kernel)

def plan240 : Page := ⟨37000,12145,218584,5,6,45038079,1038,46614,2847,15,6,544,446,7401⟩
private theorem pq240_0 : plan240.DiagAudit 0 9300 3108153894254800154003520 :=
  Page.packT101_ok 620 [
    [(620,0x3b20016a3faf4ed47ba0)],
    [(1240,0x1d88c8e4ce789d3adeed0bb97)],
    [(1200,0x3b2040f92953ac5ecc3b8c),(1860,0x7608aff892fabfecb7b8b)],
    [(1200,0xec0008c7aa9ec6fb80),(2480,0x1cc1289baa2ec63b7f)],
    [(1200,0x1c8110e2a89ec13b72),(3100,0x3b10aa81ec03b71)],
    [(1200,0xec46af2b1e264eba3b61),(3720,0x3a0b9e625beb93b5f)],
    [(1200,0x1cc48f239d239eb23b4c),(4340,0x7220bda2feb0fb4b)],
    [(1200,0x711afca07ea87b33),(4960,0x73177d1fbea6fb31)],
    [(1200,0x3b084e49b9cbe9cbb14),(5580,0x1c41bce9abb12)],
    [(1200,0x1c068748e3aed),(6200,0x1c2d3970e8bfae9)],
    [(1200,0x1c193928e7bfab9),(5946,0x94793ab5)],
    [(1200,0x70b5e64ba76),(5326,0xe060fa70)],
    [(1250,0x700ce433a11),(4706,0x1c3efa0c)],
    [(4086,0x2097970)],
    [(3466,0x841)]] (by decide +kernel)
private theorem pq240_1 : plan240.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    [(2846,0x1)]] (by decide +kernel)
theorem audit240 : plan240.Audit 0 plan240.stop 3108153894254800154003520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq240_0 pq240_1) (by decide +kernel)

def plan245 : Page := ⟨37000,12145,151328,17,20,44997479,1038,46614,2847,24,6,631,517,7401⟩
private theorem pq245_0 : plan245.DiagAudit 0 7380 1976354243423391184798080 :=
  Page.packT101_ok 820 [
    [(820,0x1db1200062b6ec2bb58)],
    [(1450,0x1db620169e5284eb8bb3b),(1640,0xecc90627beb77b39)],
    [(1450,0x76c856f05df9aac3b15),(2460,0x3b320aaaa7b13)],
    [(1450,0xed88a6e45b849c7ae5),(3280,0xec4889a7ae2)],
    [(1450,0x3b113dc8ef288baa6),(4100,0x1d81285faa2)],
    [(1450,0x762253926e6efa53),(4920,0x7106b7a4d)],
    [(1450,0x3b086e4cb9e2),(5740,0xe047f9da)],
    [(1450,0xec1c7943),(6406,0x1c15f938)],
    [(1450,0x3b05d),(5586,0x84d)]] (by decide +kernel)
private theorem pq245_1 : plan245.DiagAudit 7380 9509 0 :=
  Page.packT101_ok 2129 [
    [(4766,0x800)]] (by decide +kernel)
theorem audit245 : plan245.Audit 0 plan245.stop 1976354243423391184798080 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq245_0 pq245_1) (by decide +kernel)

def plan248 : Page := ⟨37000,12145,135564,33,40,44939479,1038,46614,2847,35,9,476,703,4108⟩
private theorem pq248_0 : plan248.DiagAudit 0 5500 2898207488252064330619200 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db10363938e0263eb27b2a)],
    [(1750,0xed80b5e48f869f3aef),(2200,0x7643dba89c3aeb)],
    [(1750,0x1d8085e41f98be84ba9d),(3300,0x390280ba96)],
    [(1750,0xec1038dde5f7a23),(4400,0x76259ba19)],
    [(5500,0xec1d7958)]] (by decide +kernel)
private theorem pq248_1 : plan248.DiagAudit 5500 8800 29529298132061025600 :=
  Page.packT101_ok 3300 [
    [(6646,0x801)]] (by decide +kernel)
private theorem pq248_2 : plan248.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit248 : plan248.Audit 0 plan248.stop 2898237017550196391644800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq248_0 (Page.DiagAudit.append pq248_1 pq248_2)) (by decide +kernel)

def plan251 : Page := ⟨37000,12145,164779,57,64,44869879,1038,46614,2847,48,9,418,878,2891⟩
private theorem pq251_0 : plan251.DiagAudit 0 5500 3887536356065747326035600 :=
  Page.packT101_ok 1100 [
    [(1100,0xedb0236382e1c06ac7b01)],
    [(1750,0x1db60078f293cd1f2977abb),(2200,0x3b64414943ab6)],
    [(1750,0xed822f044f97ce7a7a59),(3300,0x1d884763a51)],
    [(2160,0x76c057899e4a79bd),(4400,0xe24a79bd)],
    [(5500,0x1c04b8d3)]] (by decide +kernel)
private theorem pq251_1 : plan251.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq251_2 : plan251.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq251_3 : plan251.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit251 : plan251.Audit 0 plan251.stop 3887536356065747326035600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq251_0 pq251_1) (Page.DiagAudit.append pq251_2 pq251_3)) (by decide +kernel)

def plan261 : Page := ⟨88021,28892,515000,6,6,36824841,1038,48254,2760,38,10,1823,1495,17605⟩
private theorem pq261_0 : plan261.DiagAudit 0 20400 314519667617547085932305560 :=
  Page.packT101_ok 3400 [
    [(2100,0x3b6442009292d1ec43b4aedffbac),(3400,0xed8800909bac2fb47edf7bac)],
    [(2100,0x3b14022e7c956b21ed87b98),(6800,0x1db02fe812138b5fb1eed7fb98)],
    [(2100,0xec50253b92eae9ecdbb7b),(10200,0x1d9104a6a43ae4eccfb7a)],
    [(2100,0x76c0006298ebdbb4e),(13600,0xec8922a91ebcfb4d)],
    [(2100,0x1d826f24c798a43b03),(15293,0x722420eea2bb01)],
    [(2100,0xe429f93ce757a71),(11893,0x702727a6c)]] (by decide +kernel)
private theorem pq261_1 : plan261.DiagAudit 20400 22622 39437110509657131335680 :=
  Page.packT101_ok 2222 [
    [(8493,0x8c8)]] (by decide +kernel)
theorem audit261 : plan261.Audit 0 plan261.stop 314559104728056743063641240 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq261_0 pq261_1) (by decide +kernel)

def plan264 : Page := ⟨88021,28892,505000,9,9,36816141,1038,48254,2760,40,24,1926,1580,17605⟩
private theorem pq264_0 : plan264.DiagAudit 0 21600 322104452658776127822267648 :=
  Page.packT101_ok 1440 [
    [(1440,0xec07ff2883ab2ecf7bad)],
    [(1600,0x1c467707f3a96ecabba5),(2880,0xe22cf94ce7a3a8aec97ba4)],
    [(1600,0x1d84c726bea77ec5bb9b),(4320,0x1c1e791ae6fba6aec3fb9a)],
    [(1600,0x382df201da54ebfbb90),(5760,0x381c71c7ea45ebdbb8e)],
    [(1600,0x380af18bc22ceb8bb82),(7200,0xe149d21beb6bb80)],
    [(1600,0xe105c1ffeb07b72),(8640,0xe0b9c1ebeae3b70)],
    [(1600,0x7035e3fb9cbea73b5f),(10080,0x808e3679b3ea43b5c)],
    [(1600,0x1c2cf98ee9bfb46),(11520,0x1c223973e987b43)],
    [(1600,0x382d7a8e7b28),(12960,0x2097926e8a7b24)],
    [(1600,0x70f0e7e3b02),(14400,0xe8793afc)],
    [(1600,0x7086e69fad1),(14493,0x1263bac9)],
    [(1600,0x1c503a8f),(13053,0x1c47fa84)],
    [(1600,0x1c1cf9f6),(11613,0x221ba23)],
    [(2600,0x710f),(10173,0x7192)],
    [(8733,0x895)]] (by decide +kernel)
private theorem pq264_1 : plan264.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit264 : plan264.Audit 0 plan264.stop 322104452658776127822267648 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq264_0 pq264_1) (by decide +kernel)

def plan269 : Page := ⟨88021,28892,410000,14,14,36801641,1038,48254,2760,50,24,1978,1622,17605⟩
private theorem pq269_0 : plan269.DiagAudit 0 19800 236009951538138204928464384 :=
  Page.packT101_ok 1800 [
    [(1800,0xec074f2e3ea89ec4bb8a)],
    [(1800,0x1c84ff261d25cebcbb78),(3600,0x1d83c721fe24cebafb76)],
    [(1800,0x3824f1cdc228eb33b63),(5400,0x380df17fd215eb0fb60)],
    [(1800,0x3b08ee4eb9eaea7bb48),(7200,0xe0bfd1d4ea4bb44)],
    [(1800,0xe049c70f8997b26),(9000,0xec2d7985e963b21)],
    [(1800,0x383af0883afa),(10800,0x70a83faf4)],
    [(1800,0x3b0d9e727ac0),(12600,0xe26d3ab9)],
    [(1800,0x704ae56ba74),(14400,0x124fba6a)],
    [(1800,0x1c31fa0b),(14493,0x1c2839fe)],
    [(1800,0x7176),(12693,0x7163)],
    [(2295,0x840),(10893,0x870)]] (by decide +kernel)
private theorem pq269_1 : plan269.DiagAudit 19800 22622 0 :=
  Page.packT101_ok 2822 [
    [(9093,0x1)]] (by decide +kernel)
theorem audit269 : plan269.Audit 0 plan269.stop 236009951538138204928464384 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq269_0 pq269_1) (by decide +kernel)

def plan276 : Page := ⟨88021,28892,320000,23,24,36772641,1038,48254,2760,68,24,1703,1768,13914⟩
private theorem pq276_0 : plan276.DiagAudit 0 17500 202074597673444478769225600 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b210bc7d72e3d268eb93b57),(2500,0x1d80cde6257eb6fb54)],
    [(2100,0x76c203905e637a18ea97b2d),(5000,0x3b046e5202ea67b29)],
    [(2100,0x760f5c8a7494baf3),(7500,0xecc737890baee)],
    [(2100,0xec1cb927e787aa1),(10000,0x720733a99)],
    [(2100,0x3b067e513a28),(12500,0xe0493a1d)],
    [(2100,0x1c157970),(15000,0x1c08b95d)],
    [(13893,0x7012)]] (by decide +kernel)
private theorem pq276_1 : plan276.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 5000 [
    [(11393,0x1)]] (by decide +kernel)
private theorem pq276_2 : plan276.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit276 : plan276.Audit 0 plan276.stop 202074597673444478769225600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq276_0 (Page.DiagAudit.append pq276_1 pq276_2)) (by decide +kernel)

def plan277 : Page := ⟨88021,28892,320000,25,28,36761041,1038,48254,2760,72,24,1400,1580,12800⟩
private theorem pq277_0 : plan277.DiagAudit 0 16200 200452031173771483899613824 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d820715bc8e731bca75ebabb56)],
    [(1800,0x760a1c647285ca3eeafbb38),(3600,0xec44df233da29eacfb35)],
    [(1800,0x1d83271d1cb7f8a23b13),(5400,0x1d816f171c1e1e9efb0e)],
    [(1800,0x760f9c8870917ae3),(7200,0x7607fc707a8d7add)],
    [(1800,0xec26b943e7cbaa5),(9000,0x3b10773a9d)],
    [(1800,0x1c0078c2e61ba52),(10800,0x7605aba47)],
    [(1800,0x7014e3df9e2),(12600,0xec3479d3)],
    [(1800,0x1c0bf945),(14400,0x3b12f)],
    [(14493,0x7034)]] (by decide +kernel)
private theorem pq277_1 : plan277.DiagAudit 16200 21600 0 :=
  Page.packT101_ok 5400 [
    [(12693,0x1)]] (by decide +kernel)
private theorem pq277_2 : plan277.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit277 : plan277.Audit 0 plan277.stop 200452031173771483899613824 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq277_0 (Page.DiagAudit.append pq277_1 pq277_2)) (by decide +kernel)

def plan292 : Page := ⟨88021,28892,442692,73,73,36630541,1038,48254,2760,129,48,703,1671,6065⟩
private theorem pq292_0 : plan292.DiagAudit 0 14300 407917875189897350904120000 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d82e71c1cb474a2fb1e)],
    [(1750,0x380f7153c9c709a7b06),(2200,0x3b07ce4439aae93bafd)],
    [(1750,0x3b06ce40b99fe90faeb),(3300,0x7038e357978e893ae0)],
    [(1750,0x7027e31b96ae863acc),(4400,0xec24f93ee7d3abf)],
    [(1750,0xec20792fe79baa7),(5500,0x1c11b8fce6fba98)],
    [(1750,0x1c0cb8ebe6b7a7c),(6600,0x3b0b1e5ffa6a)],
    [(2286,0x3b089e56fa3c),(7700,0x7041e4d7a34)],
    [(8800,0xec3839f4)],
    [(9900,0x1c1d39a6)],
    [(11000,0x7146)],
    [(12100,0x8cd)],
    [(13200,0x82b)],
    [(14300,0x1)]] (by decide +kernel)
private theorem pq292_1 : plan292.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(14593,0x1)]] (by decide +kernel)
private theorem pq292_2 : plan292.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq292_3 : plan292.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit292 : plan292.Audit 0 plan292.stop 407917875189897350904120000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq292_0 pq292_1) (Page.DiagAudit.append pq292_2 pq292_3)) (by decide +kernel)

def plan301 : Page := ⟨88021,28892,493000,91,100,48989430,1038,48254,2760,148,48,812,2163,5418⟩
private theorem pq301_0 : plan301.DiagAudit 0 12960 379252819897950127392506880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c0738a0e4a39b5e927adf)],
    [(1600,0x3b051e38b978e857ab8),(2880,0x7022e2e3953e7dbaac)],
    [(1600,0xec243930e763a89),(4320,0xec17f905e6d3a7a)],
    [(1600,0x1c0bf8dce647a50),(5760,0x3b0a9e597a3f)],
    [(1943,0x3b06ae4c3a03),(7200,0x702ae4139f6)],
    [(8640,0xec23399b)],
    [(10080,0x7127)],
    [(11520,0x88c)],
    [(12960,0x1)]] (by decide +kernel)
private theorem pq301_1 : plan301.DiagAudit 12960 17280 0 :=
  Page.packT101_ok 4320 [
    [(15933,0x1)]] (by decide +kernel)
private theorem pq301_2 : plan301.DiagAudit 17280 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq301_3 : plan301.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit301 : plan301.Audit 0 plan301.stop 379252819897950127392506880 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq301_0 pq301_1) (Page.DiagAudit.append pq301_2 pq301_3)) (by decide +kernel)

def plan304 : Page := ⟨75000,24618,451597,3,3,38945516,1038,48254,2760,26,12,1641,1347,15001⟩
private theorem pq304_0 : plan304.DiagAudit 0 18000 141035895427512928095417600 :=
  Page.packT101_ok 1800 [
    [(1800,0x1cc001265eb27b27edefbbf)],
    [(1800,0xecc4df25afaaaa7b0fedb3bb6),(3600,0x1c43e705234ea8bb0bedabbb6)],
    [(1800,0x760008a13af3ed67bad),(5400,0xe20989efaeeed5fbac)],
    [(1800,0x7620b2f8963ad0ed07ba0),(7200,0x1c416937acaecffb9f)],
    [(1800,0xe248ef288baa6ec93b90),(9000,0x1d892857a9eec83b8f)],
    [(1800,0x388c4e1a70ebfbb7b),(10800,0x7322a66ebe7b7a)],
    [(1800,0x382971dbca2aeb2bb5d),(12600,0x7419fd21deb13b5b)],
    [(1800,0x7067e4639cbea0bb31),(12019,0xe63ef9b9e9e7b2f)],
    [(1800,0x383870857aeb),(10219,0xa681bae6)],
    [(2600,0x80be443a25),(8419,0x124f3a5d)]] (by decide +kernel)
private theorem pq304_1 : plan304.DiagAudit 18000 19275 11431653364944532152000 :=
  Page.packT101_ok 1275 [
    [(6619,0x8e9)]] (by decide +kernel)
theorem audit304 : plan304.Audit 0 plan304.stop 141047327080877872627569600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq304_0 pq304_1) (by decide +kernel)

def plan318 : Page := ⟨75000,24618,289704,19,20,38896216,1038,48254,2760,52,24,1817,1491,15001⟩
private theorem pq318_0 : plan318.DiagAudit 0 14400 87054194828506332359923200 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d83071efca2eeb33b5f)],
    [(1800,0x3b096e4f79e8ea63b40),(3600,0x760c3c9cfea2fb3c)],
    [(1800,0xe03dc6c7895fb17),(5400,0xec293974e91bb12)],
    [(1800,0x1c16b92ce817ae1),(7200,0x7267c3ada)],
    [(1800,0x70a7e66fa99),(9000,0xe0603a8f)],
    [(1800,0xec43fa35),(10800,0x1c3aba28)],
    [(1800,0x1c12f9a8),(12600,0x2053995)],
    [(1800,0x70d4),(12019,0x8b6)]] (by decide +kernel)
private theorem pq318_1 : plan318.DiagAudit 14400 19275 0 :=
  Page.packT101_ok 4875 [
    [(10219,0x800)]] (by decide +kernel)
theorem audit318 : plan318.Audit 0 plan318.stop 87054194828506332359923200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq318_0 pq318_1) (by decide +kernel)

def plan324 : Page := ⟨75000,24618,322189,49,56,38791816,1038,48254,2760,92,24,791,1482,6576⟩
private theorem pq324_0 : plan324.DiagAudit 0 10800 141708298879985240994566400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b00de464f062f98affb24)],
    [(1800,0x76c0607257ccd74a07af5),(3600,0xec05b885e3dba89c3aee)],
    [(1800,0xec0f38b4e4bf9ade8c3ab6),(5400,0x76c1c38486faad)],
    [(1800,0x3b019e297933e71fa60),(7200,0x3b106afa55)],
    [(2425,0x3b06ce46f9da),(9000,0xe24479da)],
    [(10800,0x1c0bb926)]] (by decide +kernel)
private theorem pq324_1 : plan324.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x800)]] (by decide +kernel)
private theorem pq324_2 : plan324.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq324_3 : plan324.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit324 : plan324.Audit 0 plan324.stop 141708298879985240994566400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq324_0 pq324_1) (Page.DiagAudit.append pq324_2 pq324_3)) (by decide +kernel)

def plan334 : Page := ⟨75000,24618,395557,81,90,49018430,1038,48254,2760,118,48,731,1843,4884⟩
private theorem pq334_0 : plan334.DiagAudit 0 9900 168017632626541137511315200 :=
  Page.packT101_ok 1100 [
    [(1100,0x702ae33f97ae8bfae8)],
    [(1750,0xec233941e7ffac6),(2200,0x1c14f910e767ab9)],
    [(1750,0x1c0ff8ffe727a9f),(3300,0x3b0c7e677a8f)],
    [(1750,0x3b0b3e62fa70),(4400,0x7071e55fa5d)],
    [(1750,0x705ae50ba39),(5500,0x700be413a22)],
    [(2367,0x1c3479e1),(6600,0x1c2839da)],
    [(7700,0x1c093982)],
    [(8800,0x7113)],
    [(9900,0x883)]] (by decide +kernel)
private theorem pq334_1 : plan334.DiagAudit 9900 12100 0 :=
  Page.packT101_ok 2200 [
    [(12100,0x1)]] (by decide +kernel)
private theorem pq334_2 : plan334.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq334_3 : plan334.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq334_4 : plan334.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit334 : plan334.Audit 0 plan334.stop 168017632626541137511315200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq334_0 pq334_1) (Page.DiagAudit.append pq334_2 (Page.DiagAudit.append pq334_3 pq334_4))) (by decide +kernel)

def plan342 : Page := ⟨52000,17068,301292,7,7,40811228,1038,48254,2760,24,12,1139,934,10401⟩
private theorem pq342_0 : plan342.DiagAudit 0 12960 20126191889353764680801280 :=
  Page.packT101_ok 1440 [
    [(1440,0xe20887087baa7eca7b98)],
    [(1600,0x388c0e2277ec23b86),(2880,0x3b10747a6dec0fb85)],
    [(1600,0x383071fbd23eeb7fb70),(4320,0x721bbea31eb63b6e)],
    [(1600,0x7612fc1f7eaabb52),(5760,0x1c11e7ea8bb50)],
    [(1600,0xe236799de99fb2a),(7200,0x1c2df988e973b26)],
    [(1600,0x3824f0833af1),(8640,0xa67f7aec)],
    [(1600,0x7084e633a9b),(8429,0x105dfa94)],
    [(1600,0x1c31fa11),(6989,0x228fa05)],
    [(5549,0x8e9)]] (by decide +kernel)
private theorem pq342_1 : plan342.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit342 : plan342.Audit 0 plan342.stop 20126191889353764680801280 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq342_0 pq342_1) (by decide +kernel)

def plan350 : Page := ⟨52000,17068,212677,17,18,40779328,1038,48254,2760,34,12,1169,959,10401⟩
private theorem pq350_0 : plan350.DiagAudit 0 10080 12966391526795583756088320 :=
  Page.packT101_ok 1440 [
    [(1440,0x76008b7317da7bebcbb5f)],
    [(1600,0xec0557257c235eaf3b3c),(2880,0x7621a25eacfb39)],
    [(1600,0x1d811f169ca3f89dbb0c),(4320,0xec41c8e9afb08)],
    [(1600,0x7019e30796be867aca),(5760,0x3b1282bac4)],
    [(1600,0x1c0338d3e677a6c),(7200,0x70ade623a65)],
    [(1600,0xec3b79e5),(8640,0x1c33f9da)],
    [(1600,0x3b115),(8429,0x7103)]] (by decide +kernel)
private theorem pq350_1 : plan350.DiagAudit 10080 13364 0 :=
  Page.packT101_ok 3284 [
    [(6989,0x800)]] (by decide +kernel)
theorem audit350 : plan350.Audit 0 plan350.stop 12966391526795583756088320 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq350_0 pq350_1) (by decide +kernel)

def plan352 : Page := ⟨52000,17068,189046,21,24,40761928,1038,48254,2760,38,12,1011,959,9003⟩
private theorem pq352_0 : plan352.DiagAudit 0 10080 13136720198424812188254720 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db1197c9af343da7febb7b54)],
    [(1600,0x76c462f279c234eacbb2b),(2880,0x3b405222eaa3b27)],
    [(1600,0x3b017bca37498faf2),(4320,0x1d88a95faee)],
    [(1600,0x3b013e2cb954e7e7aa3),(5760,0x3b027a3a9c)],
    [(1600,0x3b0a3e59ba30),(7200,0x7076e537a26)],
    [(1600,0xec233983),(8640,0x1c197974)],
    [(1600,0x7064),(8429,0x84b)]] (by decide +kernel)
private theorem pq352_1 : plan352.DiagAudit 10080 13364 0 :=
  Page.packT101_ok 3284 [
    [(6989,0x1)]] (by decide +kernel)
theorem audit352 : plan352.Audit 0 plan352.stop 13136720198424812188254720 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq352_0 pq352_1) (by decide +kernel)

def plan354 : Page := ⟨52000,17068,189046,29,32,40738728,1038,48254,2760,46,24,977,1279,6519⟩
private theorem pq354_0 : plan354.DiagAudit 0 8800 16369728833933970696643200 :=
  Page.packT101_ok 1100 [
    [(1100,0x703ee3df9b5e9efb3a)],
    [(1750,0x1d84e70903b17),(2200,0x1c13b93ae8a3b10)],
    [(1750,0x1c0b390fe7e7aea),(3300,0xe276fae1)],
    [(1750,0x709fe687ab0),(4400,0xe25f7aa4)],
    [(1750,0x7010e4cfa64),(5500,0x1c413a54)],
    [(1750,0x1c2939ff),(6600,0x21939e9)],
    [(1832,0x716e),(7700,0x7155)],
    [(8800,0x87a)]] (by decide +kernel)
private theorem pq354_1 : plan354.DiagAudit 8800 12100 0 :=
  Page.packT101_ok 3300 [
    [(8269,0x1)]] (by decide +kernel)
private theorem pq354_2 : plan354.DiagAudit 12100 13200 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq354_3 : plan354.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit354 : plan354.Audit 0 plan354.stop 16369728833933970696643200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq354_0 pq354_1) (Page.DiagAudit.append pq354_2 pq354_3)) (by decide +kernel)

def plan357 : Page := ⟨52000,17068,223384,49,56,40669128,1038,48254,2760,64,12,659,1234,4559⟩
private theorem pq357_0 : plan357.DiagAudit 0 8640 20526952438950280330383360 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c40bfe4a7f331c88b2fb16)],
    [(1600,0xedb110fc6bf05f790a0badb),(2880,0xed81a724889dfad6)],
    [(1600,0x3b622678f7e5639bbe887a89),(4320,0x76c812847a82)],
    [(1600,0x1db040e2c7924e66ba15),(5760,0xed90fde60fa0b)],
    [(7200,0x7682c7958)],
    [(8640,0x82c)]] (by decide +kernel)
private theorem pq357_1 : plan357.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq357_2 : plan357.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq357_3 : plan357.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit357 : plan357.Audit 0 plan357.stop 20526952438950280330383360 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq357_0 pq357_1) (Page.DiagAudit.append pq357_2 pq357_3)) (by decide +kernel)

def plan383 : Page := ⟨37000,12145,207235,91,100,48989430,1038,48254,2760,62,12,263,700,2278⟩
private theorem pq383_0 : plan383.DiagAudit 0 4920 4729525166869244070669360 :=
  Page.packT101_ok 820 [
    [(820,0xed81872343921e5d7829fbad8)],
    [(1450,0x3b10cbc5f7233cbbf08efaa0),(1640,0x76c4848a3a98)],
    [(1450,0x76c10b8a7e43b978e79ba58),(2460,0x1d91073ba4d)],
    [(1633,0x7601e78f1e5b79ee),(3280,0x3b1256f9ec)],
    [(4100,0x7642ff969)],
    [(4920,0x70ad)]] (by decide +kernel)
private theorem pq383_1 : plan383.DiagAudit 4920 7380 0 :=
  Page.packT101_ok 2460 [
    [(7226,0x1)]] (by decide +kernel)
private theorem pq383_2 : plan383.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq383_3 : plan383.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit383 : plan383.Audit 0 plan383.stop 4729525166869244070669360 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq383_0 pq383_1) (Page.DiagAudit.append pq383_2 pq383_3)) (by decide +kernel)

def plan386 : Page := ⟨88021,28892,530000,3,3,36833541,1467,48284,3000,30,24,587,482,17605⟩
private theorem pq386_0 : plan386.DiagAudit 0 20400 424927501449266972124067296 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c463f083fab5ed3fbc5),(3400,0x205670807aaeed33bc4)],
    [(2100,0x1c17b911e71ba7eecb7bb8),(6800,0x381e706d7a74eca7bb8)],
    [(2100,0xe141e235ebffba7),(10200,0x1c6227ebe7ba5)],
    [(2100,0x103ab9d1eaf3b8b),(13600,0x381beeacfb8a)],
    [(2100,0x20bb93ee953b5d),(15293,0x7121e91bb5a)],
    [(2100,0x841e677b00),(11893,0x806e60baf9)]] (by decide +kernel)
private theorem pq386_1 : plan386.DiagAudit 20400 22622 557359561041763923007488 :=
  Page.packT101_ok 2222 [
    [(8493,0x9cc)]] (by decide +kernel)
theorem audit386 : plan386.Audit 0 plan386.stop 425484861010308736047074784 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq386_0 pq386_1) (by decide +kernel)

def plan388 : Page := ⟨88021,28892,520000,5,5,36827741,1467,48284,3000,35,24,704,578,17605⟩
private theorem pq388_0 : plan388.DiagAudit 0 20400 395776224899739869295226944 :=
  Page.packT101_ok 3400 [
    [(2100,0xe233f96be827aa9ecffbb6),(3400,0xe023c58f27ebaa0ecefbb6)],
    [(2100,0x3810ae6e3a6aec5bba5),(6800,0x381bf2697a5eec47ba4)],
    [(2100,0xe119c217eb7fb8d),(10200,0x1c1a08eb63b8b)],
    [(2100,0x1c30b9a6ea3fb67),(13600,0x1c27b990ea17b65)],
    [(2100,0xe8857b28),(15293,0x70dee813b24)],
    [(2100,0x1c503aac),(11893,0x1c483aa2)]] (by decide +kernel)
private theorem pq388_1 : plan388.DiagAudit 20400 22622 217983449830769721229824 :=
  Page.packT101_ok 2222 [
    [(8493,0x92a)]] (by decide +kernel)
theorem audit388 : plan388.Audit 0 plan388.stop 395994208349570639016456768 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq388_0 pq388_1) (by decide +kernel)

def plan393 : Page := ⟨88021,28892,502500,10,10,36813241,1467,48284,3000,40,24,704,578,17605⟩
private theorem pq393_0 : plan393.DiagAudit 0 20400 409891380772727414848780224 :=
  Page.packT101_ok 3400 [
    [(2100,0xec087728afabbed0bbb0),(3400,0x760b9c7674867ab1ecfbbaf)],
    [(2100,0x1d847f25dea73ec4fb9a),(6800,0x1c19390ce6e3a66ec37b99)],
    [(2100,0x3b09ee55ba12eb43b79),(10200,0x1c1200eb1fb77)],
    [(2100,0x1c2c398be9b7b46),(13600,0x1c213971e983b42)],
    [(2100,0x70c1e753aed),(15293,0xe6703ae7)],
    [(2100,0x1c323a41),(11893,0x227fa33)]] (by decide +kernel)
private theorem pq393_1 : plan393.DiagAudit 20400 22622 7959528730714377890304 :=
  Page.packT101_ok 2222 [
    [(8493,0x83e)]] (by decide +kernel)
theorem audit393 : plan393.Audit 0 plan393.stop 409899340301458129226670528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq393_0 pq393_1) (by decide +kernel)

def plan401 : Page := ⟨88021,28892,350000,18,18,36790041,1467,48284,3000,59,24,1101,903,17605⟩
private theorem pq401_0 : plan401.DiagAudit 0 17800 266346859706442795410747712 :=
  Page.packT101_ok 4450 [
    [(2200,0xec15382b5da68ebbfb69),(4450,0xec0838a8e2a59eb9fb67)],
    [(2200,0x3b08fe4c39d5e9fbb22),(8900,0xec41bfe9cfb1f)],
    [(2200,0x1c0678ede717aa3),(13350,0x7606c7a9c)],
    [(2200,0x1c1bb9a5),(15543,0x2113996)]] (by decide +kernel)
private theorem pq401_1 : plan401.DiagAudit 17800 22622 0 :=
  Page.packT101_ok 4822 [
    [(11093,0x800)]] (by decide +kernel)
theorem audit401 : plan401.Audit 0 plan401.stop 266346859706442795410747712 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq401_0 pq401_1) (by decide +kernel)

def plan425 : Page := ⟨88021,28892,456154,78,78,36616041,1467,48284,3000,135,48,293,723,5849⟩
private theorem pq425_0 : plan425.DiagAudit 0 12500 550182288879349430589782400 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d831f1cbcb5f6a23b17),(2500,0x3815f167c9ff49c7b10)],
    [(2100,0x3b05ee3d3990e8cfada),(5000,0x701de2ef95ee857ad0)],
    [(2100,0xec15f908e70ba85),(7500,0x1c0238c5e667a76)],
    [(10000,0xec3ab9f3)],
    [(12500,0x712a)]] (by decide +kernel)
private theorem pq425_1 : plan425.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq425_2 : plan425.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq425_3 : plan425.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit425 : plan425.Audit 0 plan425.stop 550182288879349430589782400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq425_0 pq425_1) (Page.DiagAudit.append pq425_2 pq425_3)) (by decide +kernel)

def plan430 : Page := ⟨75000,24618,494200,1,1,38951316,1467,48284,3000,21,24,500,410,15001⟩
private theorem pq430_0 : plan430.DiagAudit 0 17500 224670217309244578336651200 :=
  Page.packT101_ok 2500 [
    [(2100,0x40f8e703a8bed2bbd4),(2500,0x408f06c7a83ed1fbd4)],
    [(2100,0x70aee613a5eecc7bcd),(5000,0xe05cba54ecb3bcc)],
    [(2100,0x10a5da26ec3fbc4),(7500,0x1248fa19ec2bbc3)],
    [(2100,0x1c3739deeb8bbb7),(10000,0x389cceb6fbb6)],
    [(2100,0x217397cea8bba3),(12500,0x4963ea5fba1)],
    [(2100,0x70ede907b82),(12119,0x8c6e8c3b7f)],
    [(2100,0x1c667b3f),(9619,0x1c5dfb37)]] (by decide +kernel)
private theorem pq430_1 : plan430.DiagAudit 17500 19275 471837098783220291216000 :=
  Page.packT101_ok 1775 [
    [(7119,0xa57)]] (by decide +kernel)
theorem audit430 : plan430.Audit 0 plan430.stop 225142054408027798627867200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq430_0 pq430_1) (by decide +kernel)

def plan438 : Page := ⟨75000,24618,430295,9,9,38928116,1467,48284,3000,34,24,682,560,15001⟩
private theorem pq438_0 : plan438.DiagAudit 0 17000 188727161523922305495436800 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c18790de6efa6dec6bba9),(3400,0x1c0d38eae693a60ec53ba7)],
    [(2100,0xe0f3c20ceb67b8c),(6800,0x1c19faeb47b8b)],
    [(2100,0x1c25b984e9e7b60),(10200,0x1c1a796ae9b7b5c)],
    [(2100,0x70b9e793b12),(13600,0x88fe743b0c)],
    [(2100,0x1c37fa77),(11019,0x22dfa6b)]] (by decide +kernel)
private theorem pq438_1 : plan438.DiagAudit 17000 19275 53566017626622130156800 :=
  Page.packT101_ok 2275 [
    [(2600,0x1),(7619,0x8a6)]] (by decide +kernel)
theorem audit438 : plan438.Audit 0 plan438.stop 188780727541548927625593600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq438_0 pq438_1) (by decide +kernel)

def plan441 : Page := ⟨75000,24618,400473,12,12,38919416,1467,48284,3000,37,24,751,616,15001⟩
private theorem pq441_0 : plan441.DiagAudit 0 17000 178286192342174437696723200 :=
  Page.packT101_ok 3400 [
    [(2100,0x1d83af235ea6dec53ba0),(3400,0x3822f26a7a5eec37b9f)],
    [(2100,0x707ae4f3a02eb2fb7e),(6800,0x1c51eeeb07b7c)],
    [(2100,0x1c20396be977b47),(10200,0x3814de93bb43)],
    [(2100,0x7083e6c3ae5),(13600,0x14663ade)],
    [(2100,0x21e7a21),(11019,0x2127a12)]] (by decide +kernel)
private theorem pq441_1 : plan441.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit441 : plan441.Audit 0 plan441.stop 178286192342174437696723200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq441_0 pq441_1) (by decide +kernel)

def plan443 : Page := ⟨75000,24618,349348,14,14,38913616,1467,48284,3000,43,24,852,700,15001⟩
private theorem pq443_0 : plan443.DiagAudit 0 17000 136230726442969456297680000 :=
  Page.packT101_ok 3400 [
    [(2100,0x382671e1d241ebabb81),(3400,0x380b718de230eb8fb7f)],
    [(2100,0x703ce3ff9c6ea47b51),(6800,0x1d81aeea17b4e)],
    [(2100,0x1c093915e82fb03),(10200,0xea7e7afd)],
    [(2100,0x1c4d7a79),(13600,0x1c45fa6f)],
    [(2100,0x716c),(11019,0x7157)]] (by decide +kernel)
private theorem pq443_1 : plan443.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit443 : plan443.Audit 0 plan443.stop 136230726442969456297680000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq443_0 pq443_1) (by decide +kernel)

def plan445 : Page := ⟨75000,24618,306745,17,18,38902016,1467,48284,3000,49,24,750,616,15001⟩
private theorem pq445_0 : plan445.DiagAudit 0 17000 119181051763125586057526400 :=
  Page.packT101_ok 3400 [
    [(2100,0x3b01e3ca32eb57b69),(3400,0x380d7187da1feb33b67)],
    [(2100,0x702ce3a39a8e9b7b2d),(6800,0x1d818de97fb28)],
    [(2100,0x3b0dce73bac7),(10200,0xe26e3abf)],
    [(2100,0x1c31ba0f),(13600,0x1c27fa02)],
    [(2100,0x709b),(11019,0x87d)]] (by decide +kernel)
private theorem pq445_1 : plan445.DiagAudit 17000 19275 0 :=
  Page.packT101_ok 2275 [
    [(7619,0x1)]] (by decide +kernel)
theorem audit445 : plan445.Audit 0 plan445.stop 119181051763125586057526400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq445_0 pq445_1) (by decide +kernel)

def plan448 : Page := ⟨75000,24618,272662,25,28,38873016,1467,48284,3000,61,48,682,770,10907⟩
private theorem pq448_0 : plan448.DiagAudit 0 12600 129722948958337591463539200 :=
  Page.packT101_ok 1800 [
    [(1800,0x38107a907b52)],
    [(1800,0x70cae7e7b2e),(3600,0x7094e763b25)],
    [(1800,0x7051e687aff),(5400,0x80ce5dfaf3)],
    [(1800,0x1c4c7ac0),(7200,0x1c3efab0)],
    [(1800,0x1c283a69),(9000,0x215ba54)],
    [(1800,0x71f0),(10800,0x71d1)],
    [(1800,0x713e),(12600,0x90f)]] (by decide +kernel)
private theorem pq448_1 : plan448.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(12019,0x800)]] (by decide +kernel)
private theorem pq448_2 : plan448.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit448 : plan448.Audit 0 plan448.stop 129722948958337591463539200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq448_0 (Page.DiagAudit.append pq448_1 pq448_2)) (by decide +kernel)

def plan455 : Page := ⟨75000,24618,352544,65,68,38757016,1467,48284,3000,102,48,339,770,5424⟩
private theorem pq455_0 : plan455.DiagAudit 0 10800 219511895750765653736217600 :=
  Page.packT101_ok 1800 [
    [(1800,0xe0a5c7ef49a7b22)],
    [(1800,0xec247953e883af3),(3600,0x1c14f920e7f7ae7)],
    [(1800,0x1c01f8e0e70fab3),(5400,0x709fe65baa4)],
    [(1800,0x704be533a5e),(7200,0xec443a48)],
    [(9000,0x1c1579c8)],
    [(10800,0x90a)]] (by decide +kernel)
private theorem pq455_1 : plan455.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq455_2 : plan455.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq455_3 : plan455.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit455 : plan455.Audit 0 plan455.stop 219511895750765653736217600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq455_0 pq455_1) (Page.DiagAudit.append pq455_2 pq455_3)) (by decide +kernel)

def plan456 : Page := ⟨75000,24618,365325,69,72,38745416,1467,48284,3000,107,48,265,616,5295⟩
private theorem pq456_0 : plan456.DiagAudit 0 10800 223359691749547505803200000 :=
  Page.packT101_ok 1800 [
    [(1800,0xe0bfc8270997b1a)],
    [(1800,0xec263955e873ae9),(3600,0x1c16f922e7e3add)],
    [(1800,0x1c03f8e2e6fbaa8),(5400,0x70a0e647a98)],
    [(1906,0x7048e50ba4d),(7200,0xec427a3a)],
    [(9000,0x1c1339b6)],
    [(10800,0x8f3)]] (by decide +kernel)
private theorem pq456_1 : plan456.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq456_2 : plan456.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq456_3 : plan456.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit456 : plan456.Audit 0 plan456.stop 223359691749547505803200000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq456_0 pq456_1) (Page.DiagAudit.append pq456_2 pq456_3)) (by decide +kernel)

def plan457 : Page := ⟨75000,24618,377204,73,74,38739616,1467,48284,3000,110,48,323,770,5168⟩
private theorem pq457_0 : plan457.DiagAudit 0 10800 223613960632698409536729600 :=
  Page.packT101_ok 1800 [
    [(1800,0xe0c7c83f098bb15)],
    [(1800,0xec26f954e863ae2),(3600,0x1c17b921e7d7ad6)],
    [(1800,0x1c04b8e2e6efaa0),(5400,0x70a0e637a90)],
    [(2033,0x7042e4e7a40),(7200,0xec417a31)],
    [(9000,0x1c11f9ab)],
    [(10800,0x8e6)]] (by decide +kernel)
private theorem pq457_1 : plan457.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq457_2 : plan457.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq457_3 : plan457.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit457 : plan457.Audit 0 plan457.stop 223613960632698409536729600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq457_0 pq457_1) (Page.DiagAudit.append pq457_2 pq457_3)) (by decide +kernel)

def plan460 : Page := ⟨75000,24618,390969,79,79,38725116,1467,48284,3000,117,48,248,616,4949⟩
private theorem pq460_0 : plan460.DiagAudit 0 10800 222320086888173551918092800 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b06de42b9aee96bb08)],
    [(1800,0xec27b952e83fad3),(3600,0x1c18b91ee7afac6)],
    [(1800,0x1c05b8dee6c3a8e),(5400,0x709ce607a7d)],
    [(2252,0x7033e48fa24),(7200,0x1c3dfa1a)],
    [(9000,0x1c0d7990)],
    [(10800,0x8c2)]] (by decide +kernel)
private theorem pq460_1 : plan460.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq460_2 : plan460.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq460_3 : plan460.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit460 : plan460.Audit 0 plan460.stop 222320086888173551918092800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq460_0 pq460_1) (Page.DiagAudit.append pq460_2 pq460_3)) (by decide +kernel)

def plan474 : Page := ⟨52000,17068,295384,11,11,40799628,1467,48284,3000,24,24,416,341,10401⟩
private theorem pq474_0 : plan474.DiagAudit 0 12960 29895232960467738202268160 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c3739d3eb3fba6)],
    [(1600,0x1c1ff98bea7fb95),(2880,0x496dea47b92)],
    [(1600,0x2033934e98fb7e),(4320,0x710fe94bb7b)],
    [(1600,0x70c9e863b60),(5760,0x89ae80fb5b)],
    [(1600,0x83fe6e7b36),(7200,0x1c673b30)],
    [(1600,0x1c4ebaf9),(8640,0x244faf0)],
    [(1600,0x221ba9c),(8429,0x213ba8e)],
    [(1600,0x7205),(6989,0x9eb)],
    [(5549,0x8a9)]] (by decide +kernel)
private theorem pq474_1 : plan474.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit474 : plan474.Audit 0 plan474.stop 29895232960467738202268160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq474_0 pq474_1) (by decide +kernel)

def plan490 : Page := ⟨52000,17068,267891,77,78,40605328,1467,48284,3000,79,24,174,427,3480⟩
private theorem pq490_0 : plan490.DiagAudit 0 7200 36507486992236021178006400 :=
  Page.packT101_ok 1800 [
    [(1800,0x76031c46f209cbf74a03b02)],
    [(1800,0x3b05de3ab97be84baaf),(3600,0x3b127dfaa4)],
    [(1921,0x1c0378bce5bfa2d),(5400,0xe0537a22)],
    [(7200,0x1c0f394f)]] (by decide +kernel)
private theorem pq490_1 : plan490.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq490_2 : plan490.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq490_3 : plan490.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit490 : plan490.Audit 0 plan490.stop 36507486992236021178006400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq490_0 pq490_1) (Page.DiagAudit.append pq490_2 pq490_3)) (by decide +kernel)

def plan500 : Page := ⟨37000,12145,184956,13,16,45009079,1467,48284,3000,19,12,337,276,7401⟩
private theorem pq500_0 : plan500.DiagAudit 0 8640 4409385123681478620057600 :=
  Page.packT101_ok 1440 [
    [(1440,0x3820f1d7da48ebdfb8e)],
    [(1600,0x7052e45f9e0eabbb6a),(2880,0x2c1c9ea8bb68)],
    [(1600,0x1c1a3954e91bb33),(4320,0x4133e8dbb2f)],
    [(1600,0x7088e6b7ad9),(5760,0x10653ad2)],
    [(1600,0x1c2e7a3d),(6386,0x2243a30)],
    [(1600,0x7121),(4946,0x908)]] (by decide +kernel)
private theorem pq500_1 : plan500.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    [(3506,0x1)]] (by decide +kernel)
theorem audit500 : plan500.Audit 0 plan500.stop 4409385123681478620057600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq500_0 pq500_1) (by decide +kernel)

def plan523 : Page := ⟨88021,28892,470000,12,12,36807441,5473,48752,4404,43,48,3521,2890,17605⟩
private theorem pq523_0 : plan523.DiagAudit 0 12000 934475143049355434630400000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c1eb9c1eaebba8)]] (by decide +kernel)
private theorem pq523_1 : plan523.DiagAudit 12000 22622 269276228408123654247843840 :=
  Page.packT101_ok 10622 [
    [(16893,0x1c3dfaf8)]] (by decide +kernel)
theorem audit523 : plan523.Audit 0 plan523.stop 1203751371457479088878243840 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq523_0 pq523_1) (by decide +kernel)

def plan529 : Page := ⟨88021,28892,350000,18,18,36790041,5473,48752,4404,59,48,3521,2890,17605⟩
private theorem pq529_0 : plan529.DiagAudit 0 12000 805207539286654635523392000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c11f954e9c3b6a)]] (by decide +kernel)
private theorem pq529_1 : plan529.DiagAudit 12000 22622 96540969516796148171563008 :=
  Page.packT101_ok 10622 [
    [(16893,0x720c)]] (by decide +kernel)
theorem audit529 : plan529.Audit 0 plan529.stop 901748508803450783694955008 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq529_0 pq529_1) (by decide +kernel)

def plan531 : Page := ⟨88021,28892,320000,21,22,36778441,5473,48752,4404,65,48,3048,2890,15239⟩
private theorem pq531_0 : plan531.DiagAudit 0 12000 865920335407634984685120000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c17f95ee98fb5c)]] (by decide +kernel)
private theorem pq531_1 : plan531.DiagAudit 12000 22622 67721533207808709263417856 :=
  Page.packT101_ok 10622 [
    [(16893,0x71bb)]] (by decide +kernel)
theorem audit531 : plan531.Audit 0 plan531.stop 933641868615443693948537856 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq531_0 pq531_1) (by decide +kernel)

def plan532 : Page := ⟨88021,28892,320000,23,24,36772641,5473,48752,4404,68,48,2783,2890,13914⟩
private theorem pq532_0 : plan532.DiagAudit 0 12000 922849930301803487039232000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c1cb968e997b57)]] (by decide +kernel)
private theorem pq532_1 : plan532.DiagAudit 12000 22622 61192926353143130568523776 :=
  Page.packT101_ok 10622 [
    [(16893,0x71a0)]] (by decide +kernel)
theorem audit532 : plan532.Audit 0 plan532.stop 984042856654946617607755776 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq532_0 pq532_1) (by decide +kernel)

def plan534 : Page := ⟨88021,28892,320000,29,32,36749441,5473,48752,4404,78,48,2207,2890,11035⟩
private theorem pq534_0 : plan534.DiagAudit 0 12000 1182784086314323828549632000 :=
  Page.packT101_ok 12000 [
    [(12000,0xec2cf990e9cfb4d)]] (by decide +kernel)
private theorem pq534_1 : plan534.DiagAudit 12000 22622 33464612682043073043628032 :=
  Page.packT101_ok 10622 [
    [(16893,0x7138)]] (by decide +kernel)
theorem audit534 : plan534.Audit 0 plan534.stop 1216248698996366901593260032 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq534_0 pq534_1) (by decide +kernel)

def plan538 : Page := ⟨88021,28892,350625,45,48,36703041,5473,48752,4404,101,48,1559,2890,7792⟩
private theorem pq538_0 : plan538.DiagAudit 0 16800 988667380250292167071113600 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b048e3f79b6e9d7b2e)],
    [(16800,0x1c2ab9f7)]] (by decide +kernel)
private theorem pq538_1 : plan538.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit538 : plan538.Audit 0 plan538.stop 988667380250292167071113600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq538_0 pq538_1) (by decide +kernel)

def plan541 : Page := ⟨88021,28892,392000,57,60,36668241,5473,48752,4404,114,48,1376,2890,6878⟩
private theorem pq541_0 : plan541.DiagAudit 0 16800 1232927329453116247782720000 :=
  Page.packT101_ok 8400 [
    [(8400,0x76119c977aa03b27)],
    [(16800,0x1c27f9e1)]] (by decide +kernel)
private theorem pq541_1 : plan541.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit541 : plan541.Audit 0 plan541.stop 1232927329453116247782720000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq541_0 pq541_1) (by decide +kernel)

def plan547 : Page := ⟨88021,28892,440000,72,72,36633441,5473,48752,4404,128,48,1223,2890,6112⟩
private theorem pq547_0 : plan547.DiagAudit 0 16800 1465502086362887361074764800 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d813f173ca6f6a0bb1c)],
    [(16800,0x1c2779c6)]] (by decide +kernel)
private theorem pq547_1 : plan547.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit547 : plan547.Audit 0 plan547.stop 1465502086362887361074764800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq547_0 pq547_1) (by decide +kernel)

def plan555 : Page := ⟨88021,28892,461538,80,80,36610241,5473,48752,4404,138,48,1154,2890,5770⟩
private theorem pq555_0 : plan555.DiagAudit 0 16800 1585359269809461481943865600 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0199cac769fbb11)],
    [(16800,0x1c2439ac)]] (by decide +kernel)
private theorem pq555_1 : plan555.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit555 : plan555.Audit 0 plan555.stop 1585359269809461481943865600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq555_0 pq555_1) (by decide +kernel)

def plan573 : Page := ⟨75000,24618,306745,17,18,38902016,5473,48752,4404,49,48,3001,2462,15001⟩
private theorem pq573_0 : plan573.DiagAudit 0 16800 363328329315403421186543424 :=
  Page.packT101_ok 8400 [
    [(8400,0x70e9e93bb6a)],
    [(16219,0x213fa83)]] (by decide +kernel)
private theorem pq573_1 : plan573.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    [(7819,0x1)]] (by decide +kernel)
theorem audit573 : plan573.Audit 0 plan573.stop 363328329315403421186543424 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq573_0 pq573_1) (by decide +kernel)

def plan580 : Page := ⟨75000,24618,322189,49,56,38791816,5473,48752,4404,92,48,1316,2462,6576⟩
private theorem pq580_0 : plan580.DiagAudit 0 16800 661120663644513147805890048 :=
  Page.packT101_ok 8400 [
    [(8400,0x1d8597694fb25)],
    [(16219,0x716a)]] (by decide +kernel)
private theorem pq580_1 : plan580.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit580 : plan580.Audit 0 plan580.stop 661120663644513147805890048 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq580_0 pq580_1) (by decide +kernel)

def plan593 : Page := ⟨52000,17068,327876,2,2,40825728,5473,48752,4404,17,48,2081,1707,10401⟩
private theorem pq593_0 : plan593.DiagAudit 0 8400 97616957094433417515033600 :=
  Page.packT101_ok 8400 [
    [(8400,0x2977bc1)]] (by decide +kernel)
private theorem pq593_1 : plan593.DiagAudit 8400 13364 22991075115560429947776000 :=
  Page.packT101_ok 4964 [
    [(8669,0x7352)]] (by decide +kernel)
theorem audit593 : plan593.Audit 0 plan593.stop 120608032209993847462809600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq593_0 pq593_1) (by decide +kernel)

def plan615 : Page := ⟨52000,17068,244430,65,68,40634328,5473,48752,4404,71,24,753,1707,3761⟩
private theorem pq615_0 : plan615.DiagAudit 0 12400 120874083366015046325847552 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d828f1b3cb278a0fb11)],
    [(10869,0x70f2)]] (by decide +kernel)
private theorem pq615_1 : plan615.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit615 : plan615.Audit 0 plan615.stop 120874083366015046325847552 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq615_0 pq615_1) (by decide +kernel)

def plan626 : Page := ⟨37000,12145,212279,9,10,45026479,5473,48752,4404,17,24,1481,1215,7401⟩
private theorem pq626_0 : plan626.DiagAudit 0 6200 18740699222249589117811200 :=
  Page.packT101_ok 6200 [
    [(6200,0x7135ea63b97)]] (by decide +kernel)
private theorem pq626_1 : plan626.DiagAudit 6200 9509 1219875704977477315000320 :=
  Page.packT101_ok 3309 [
    [(5946,0x7274)]] (by decide +kernel)
theorem audit626 : plan626.Audit 0 plan626.stop 19960574927227066432811520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq626_0 pq626_1) (by decide +kernel)

def plan634 : Page := ⟨37000,12145,158946,49,56,44893079,5473,48752,4404,45,48,649,1215,3244⟩
private theorem pq634_0 : plan634.DiagAudit 0 6800 19180024436927364137510400 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c50fb0c),(3400,0x2433aff)],
    [(2257,0x71d3),(6800,0x9b7)]] (by decide +kernel)
private theorem pq634_1 : plan634.DiagAudit 6800 9509 0 :=
  Page.packT101_ok 2709 [
    [(5346,0x1)]] (by decide +kernel)
theorem audit634 : plan634.Audit 0 plan634.stop 19180024436927364137510400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq634_0 pq634_1) (by decide +kernel)

def plan635 : Page := ⟨37000,12145,164779,57,64,44869879,5473,48752,4404,48,48,579,1215,2891⟩
private theorem pq635_0 : plan635.DiagAudit 0 6800 20954960688279344261424000 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c573b0a),(3400,0x1c49bafd)],
    [(6800,0x71ae)]] (by decide +kernel)
private theorem pq635_1 : plan635.DiagAudit 6800 9509 0 :=
  Page.packT101_ok 2709 [
    [(5346,0x1)]] (by decide +kernel)
theorem audit635 : plan635.Audit 0 plan635.stop 20954960688279344261424000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq635_0 pq635_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
