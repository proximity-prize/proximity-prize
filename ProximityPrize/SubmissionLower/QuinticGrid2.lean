import ProximityPrize.SubmissionLower.Iris7112

set_option linter.all false
set_option Elab.async false

section UnitQuinticGrid2
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan1 : Page := ⟨88021,28892,555000,2,2,37775096,1124,46438,2910,28,2,319,262,17605⟩
private theorem pq1_0 : plan1.DiagAudit 0 22140 271593257998109315203530080 :=
  Page.packT101_ok 820 [
    [(820,0x76db6db6c8924940924940924924924921124224844924a08860a2512894506f0fbca)],
    [(1450,0x1db6db6db221121124908924224221108208208208221125044944a0c228a2f03bc8),(1640,0x76db6db62820820884110820820492812492492494104494114120912584f03bc8)],
    [(1450,0x76db6db6c0a0820820820820820502812812494094104492512824494894ef7bc5),(2460,0x1db6db6d8924940940940a04924908908844224224a05124a2512522514ef7bc5)],
    [(1450,0x1db6db6d892494092812812494092490892422492492510c144a25144a2eebbc3),(3280,0x76db6db644844924924908921028205028141041109028944945128a2eebbc3)],
    [(1450,0x76db6db641121124921124844844208828208208844941128928a2894edfbc0),(4100,0x1db6db6d8141041044208205024924924908a04941125048228a2514edfbc0)],
    [(1450,0x1db6db6d8128208208208205040940924a04924a08224a0904824512ecfbbd),(4920,0x76db6db624925024a04924844221108208221124a08928a0914194ecfbbc)],
    [(1450,0x76db6db644924928124924924924844844221124941125144948a2ebfbb9),(5740,0x1db6db6d9041121124220a05024a04925024a0884814512894522ebfbb9)],
    [(1450,0x1db6db6d814422110884422104102814094094110904184512914eafbb5),(6560,0xedb6db640928140a04908924221121108924928928309128a4eafbb5)],
    [(1450,0xedb6db624a0494094094092492490892112492822512522522e9bbb1),(7380,0x3b6db6d9108924841040a05028125024a0822494494830c32e9bbb1)],
    [(1450,0x3b6db6d8208844908908844208205025028208941144a28a2e87bad),(8200,0xedb6db625028124924844921108844844925124a2896124e87bac)],
    [(1450,0xedb6db624925025028124924924844844924a08a0c244b2e6fba7),(9020,0x3b6db6d8221108128140a04928124928144228928a2914e6fba7)],
    [(1450,0x76db6db208221121108208205024a0494104504830c94e57ba2),(9840,0x1db6db62492422110890822104104110894430912914e57ba2)],
    [(1450,0x1db6db6c4224a0492492490884420820892506114896e3bb9b),(10660,0x76db6db201124924924924921124924944944a4522e37b9b)],
    [(1450,0x76db6db140a0814102812492492422492822894896e1bb94),(11480,0x1db6db601fd12502502812812492502504494512922e17b94)],
    [(1450,0x3b6db6c0a0884422110502812492494112522522df3b8c),(12300,0xedb6db124a08141041028140941044944a4514df3b8c)],
    [(1450,0xedb6db641124224908841025024a0512514516dcbb82),(13120,0x76db6c8a05044208208205040a21144a28b2dc7b82)],
    [(1450,0x76db6d8224224924844205025025045128b2d97b77),(13940,0x3b6db624a08208841028140a0892522524d97b77)],
    [(1450,0x3b6db6c884492484420812502494494522d5fb6b),(14760,0xedb6d8228128208140928125045064b2d5bb6a)],
    [(1450,0x76db6d8a08844221024a37fd124924a28a4d1bb5b),(14133,0x76db6c822492492492492114112922d17b5b)],
    [(1450,0x76db6d8940940924924205028928a2cc7b49),(13313,0x3b6db648141041040a04a0892922cc3b48)],
    [(1450,0x3b6db6c820884102810884112894c63b32),(12493,0x1db6db308208908208141128a4c5fb31)],
    [(1450,0xedb6db6d9124208105199e8124a0afbadf),(11673,0x1db6d9205040a04a04944a4bdfb14)],
    [(1995,0x3b6db6db644204904120929aba90),(10853,0x3b6c4a0884104094432b37aee)],
    [(2600,0xedb6db6c4908020807cba1f),(10033,0x762822492420892a57abb)],
    [(2600,0x1),(9213,0xe282248410491ba71)],
    [(8393,0x28924847339ff)],
    [(7573,0x4a03b792f)]] (by decide +kernel)
private theorem pq1_1 : plan1.DiagAudit 22140 22622 0 :=
  Page.packT101_ok 482 [
    [(6753,0x1)]] (by decide +kernel)
theorem audit1 : plan1.Audit 0 plan1.stop 271593257998109315203530080 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq1_0 pq1_1) (by decide +kernel)

def plan9 : Page := ⟨88021,28892,502500,10,10,37751896,1124,46438,2910,40,6,664,544,17605⟩
private theorem pq9_0 : plan9.DiagAudit 0 20900 246049304212144075663264188 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6db141040924140941a4a2ae57bad)],
    [(1750,0xedb6c492490810884524a36e33ba7),(2200,0x1db6d822480492424196d48e33ba7)],
    [(1750,0x1db6d8a08204840925249c6e0fba0),(3300,0x3b6d89408dbe8140928a6a38e0bb9f)],
    [(1750,0x76db22422100820522dbade7b97),(4400,0xedb625001040a08a4dbade3b97)],
    [(1750,0xedb6c892482482832a2adb7b8e),(5500,0x3b6d8901108141169cadb3b8d)],
    [(1750,0x3b6d9124840204a4638d7fb83),(6600,0x76db02104092513148d7bb83)],
    [(1750,0x76db20884020492daad43b77),(7700,0xedb009e8924908949c8d3bb76)],
    [(1750,0x1db6c4a01020a0d38cfbb69),(8800,0x3b6d914102430db8cf3b68)],
    [(1750,0x76d8a0490414546ca7b58),(9900,0xedb060a049294aca3b57)],
    [(1750,0xedb22804012538c4bb45),(11000,0x3b62892414546c3fb44)],
    [(1750,0x3b6c102402844bd7b2e),(12100,0x76d912482928bcfb2d)],
    [(1750,0x1db6250d3e8a8f24a6b53b12),(13200,0x1db244124b6b47b11)],
    [(1750,0xedb2041329d16ab3af0),(14300,0x3b64492118aa7aef)],
    [(1750,0x3b6c8100869f3ac7),(14593,0xed9120a49dfac5)],
    [(1750,0x76cc11ebc82903a94),(13493,0x3b160208eba92)],
    [(1750,0x1db2038b827d7a52),(12393,0x3b22896747bba4f)],
    [(1750,0x3b6d80a4e44b984),(11293,0x1d90262b9f8)],
    [(2600,0x76c0f38c3),(10193,0xe240397f)],
    [(9093,0x20b38c8)]] (by decide +kernel)
private theorem pq9_1 : plan9.DiagAudit 20900 22622 0 :=
  Page.packT101_ok 1722 [
    [(7993,0x1)]] (by decide +kernel)
theorem audit9 : plan9.Audit 0 plan9.stop 246049304212144075663264188 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq9_0 pq9_1) (by decide +kernel)

def plan18 : Page := ⟨88021,28892,340000,19,20,37722896,1124,46438,2910,61,12,889,730,17605⟩
private theorem pq18_0 : plan18.DiagAudit 0 16500 137599247613397880223978528 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db621004049ae8eca3b63)],
    [(1750,0x3b6c8124b39053ac53b54),(2200,0x3b6c40c1e484a2caec47b52)],
    [(1750,0x3b6c88250f8292b5ebfbb42),(3300,0x76d8089e08462aeebebb41)],
    [(1750,0xedb22317900aab93b2e),(4400,0xedb04ae412928eeb83b2d)],
    [(1750,0x1db60082f5ca6b1fb18),(5500,0x3b6005d104b8b0bb16)],
    [(1750,0x3b6c40066fa6a9bafd),(6600,0xed992428a83afb)],
    [(1750,0x76d8820fc06a03ade),(7700,0x1db320989e7adb)],
    [(1750,0xedb1049384953aba),(8800,0x3b66086933ab7)],
    [(1750,0x1db100a370883a8f),(9900,0x76c88285fa8c)],
    [(1750,0x1db103e796de793a5d),(11000,0xed910767a58)],
    [(1750,0x76c011de677a21),(12100,0xed9107e643a1b)],
    [(1750,0xed88bce5239d8),(13200,0x3b324e79d1)],
    [(1750,0x3b6038797f),(14300,0x764337977)],
    [(1750,0xec17b90f),(14593,0xec117905)],
    [(1750,0x3b082),(13493,0x7075)]] (by decide +kernel)
private theorem pq18_1 : plan18.DiagAudit 16500 18700 0 :=
  Page.packT101_ok 2200 [
    [(12393,0x7000)]] (by decide +kernel)
private theorem pq18_2 : plan18.DiagAudit 18700 22622 0 :=
  Page.packT101_ok 3922 [
    [(10193,0x1)]] (by decide +kernel)
theorem audit18 : plan18.Audit 0 plan18.stop 137599247613397880223978528 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq18_0 (Page.DiagAudit.append pq18_1 pq18_2)) (by decide +kernel)

def plan34 : Page := ⟨88021,28892,436250,71,71,37574996,1124,46438,2910,127,24,690,1617,6145⟩
private theorem pq34_0 : plan34.DiagAudit 0 12600 345870848346912319059518400 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6c43a7240b94ae016b27b15)],
    [(1800,0xed8114dc7a7065b92a57aeb),(3600,0x1db00317918e5b79aa2bae6)],
    [(1800,0x3b602338e3e0cc70957ab6),(5400,0xed80aee42f8691baaf)],
    [(1800,0x3b6015c0cee4cb999e813a71),(7200,0x1db027e23f827c7a69)],
    [(9000,0x1db010e21b8fee60fa0c)],
    [(10800,0x7623bf98f)],
    [(12600,0x206b8dd)]] (by decide +kernel)
private theorem pq34_1 : plan34.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq34_2 : plan34.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq34_3 : plan34.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit34 : plan34.Audit 0 plan34.stop 345870848346912319059518400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq34_0 pq34_1) (Page.DiagAudit.append pq34_2 pq34_3)) (by decide +kernel)

def plan37 : Page := ⟨88021,28892,445385,74,74,37566296,1124,46438,2910,130,24,634,1521,6019⟩
private theorem pq37_0 : plan37.DiagAudit 0 14400 333937523996583957363444480 :=
  Page.packT101_ok 1440 [
    [(1440,0x76d8000a97335c24b27b14)],
    [(1600,0xedb10f3c02b9c04a83af2),(2880,0xedb1133c137e62398a57aee)],
    [(1600,0x1db10307913e59f829c3aca),(4320,0x76c00e8e4ff9498bac5)],
    [(1600,0x3b6205f7231cbaf08dba99),(5760,0x76c0b788ae3a78489ba93)],
    [(1600,0x76d80bae47b986e7c3a5d),(7200,0xed80bf101c7672773a55)],
    [(8640,0x3b6021c4270607a08)],
    [(10080,0x76243b9a6)],
    [(11520,0x1c1df926)],
    [(12960,0x875)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq37_1 : plan37.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq37_2 : plan37.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq37_3 : plan37.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit37 : plan37.Audit 0 plan37.stop 333937523996583957363444480 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq37_0 pq37_1) (Page.DiagAudit.append pq37_2 pq37_3)) (by decide +kernel)

def plan40 : Page := ⟨88021,28892,453462,77,77,37557596,1124,46438,2910,134,24,579,1419,5890⟩
private theorem pq40_0 : plan40.DiagAudit 0 14400 339399121357867221004078080 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6244472443955e014b17b0f)],
    [(1600,0x76d80191c15ee6af92a73aed),(2880,0xed8803af939e62796a43ae8)],
    [(1600,0x1db10ebc62705a3809afac4),(4320,0x76c00eae4ff94977abe)],
    [(1600,0x3b620607231cb9f08c7a92),(5760,0xed808ce3a784883a8b)],
    [(1600,0x76d80bae473981e7aba55),(7200,0x1db019e1ff90757a4c)],
    [(8640,0x1db009e1f38f6e5e79fe)],
    [(10080,0x76241799a)],
    [(11520,0x1c1af918)],
    [(12960,0x863)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq40_1 : plan40.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq40_2 : plan40.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq40_3 : plan40.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit40 : plan40.Audit 0 plan40.stop 339399121357867221004078080 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq40_0 pq40_1) (Page.DiagAudit.append pq40_2 pq40_3)) (by decide +kernel)

def plan45 : Page := ⟨88021,28892,493000,91,100,48989430,1124,46438,2910,148,24,609,1622,5418⟩
private theorem pq45_0 : plan45.DiagAudit 0 12600 322329299430891197369721600 :=
  Page.packT101_ok 1800 [
    [(1800,0xed81008cf2c1c02a37ada)],
    [(1800,0x76d812f22f790ae0d572947aa6),(3600,0x3b6c00dbe4b79490faa0)],
    [(1800,0x1db602878f7e53f9a9e81ba65),(5400,0xed8866e303a07d7a5e)],
    [(1800,0xed887de37b942e6a7a13),(7200,0x76c0db8264fa09)],
    [(9000,0x1db3044f99b)],
    [(10800,0xec197904)],
    [(12600,0x828)]] (by decide +kernel)
private theorem pq45_1 : plan45.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq45_2 : plan45.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq45_3 : plan45.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit45 : plan45.Audit 0 plan45.stop 322329299430891197369721600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq45_0 pq45_1) (Page.DiagAudit.append pq45_2 pq45_3)) (by decide +kernel)

def plan65 : Page := ⟨75000,24618,272662,29,32,39330744,1124,46438,2910,66,24,956,1251,9403⟩
private theorem pq65_0 : plan65.DiagAudit 0 12100 83520289137730431915667200 :=
  Page.packT101_ok 1100 [
    [(1100,0x7602b792ee6cba39eb0bb43)],
    [(1750,0x3b06ae3cf8aa7fb2c),(2200,0x1d8197183c9f6ea4fb28)],
    [(1750,0x1d80f7161ca2789e3b11),(3300,0x3b077e4679c0e9a7b0c)],
    [(1750,0x760c7c80f492baf0),(4400,0xe041c67fa8e7aeb)],
    [(1750,0x7009e2d3961e853aca),(5500,0x1d83d74803ac3)],
    [(1750,0xec167914e757a9b),(6600,0x398e9e6f7a93)],
    [(1750,0x3b0b9e62ba63),(7700,0x3b085e5bba59)],
    [(1750,0x704ae4bfa1e),(8800,0xe4437a11)],
    [(1750,0xec3039c7),(9900,0x1c2539b7)],
    [(2248,0x1c02f945),(11000,0x7145)],
    [(12100,0x70ac)]] (by decide +kernel)
private theorem pq65_1 : plan65.DiagAudit 12100 14300 0 :=
  Page.packT101_ok 2200 [
    [(12519,0x800)]] (by decide +kernel)
private theorem pq65_2 : plan65.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(10319,0x1)]] (by decide +kernel)
private theorem pq65_3 : plan65.DiagAudit 17600 18700 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq65_4 : plan65.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit65 : plan65.Audit 0 plan65.stop 83520289137730431915667200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq65_0 pq65_1) (Page.DiagAudit.append pq65_2 (Page.DiagAudit.append pq65_3 pq65_4))) (by decide +kernel)

def plan75 : Page := ⟨75000,24618,386381,77,78,39197344,1124,46438,2910,114,24,465,1138,5018⟩
private theorem pq75_0 : plan75.DiagAudit 0 12100 148238875288765597400196000 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db10bbc02a5c12ac3b09)],
    [(1750,0x1db10d1c116e5bf82a2baea),(2200,0x76c00e3e503989f3ae4)],
    [(1750,0x1db10e9c68f261cc97097bac6),(3300,0x76c0d3896e3eb94937abf)],
    [(1750,0x1db01ee20b8e8e5439bbe8aba9b),(4400,0x1db03de2a78485fa93)],
    [(1750,0x76c097893e40f975e7b3a67),(5500,0x3b6091c647275ba5e)],
    [(2233,0x3b015e247910e64ba1d),(6600,0x3b20623a1d)],
    [(7700,0x3b604a79ce)],
    [(8800,0xec2cb96b)],
    [(9900,0x205b8ec)],
    [(11000,0x83f)],
    [(12100,0x1)]] (by decide +kernel)
private theorem pq75_1 : plan75.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq75_2 : plan75.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq75_3 : plan75.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit75 : plan75.Audit 0 plan75.stop 148238875288765597400196000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq75_0 pq75_1) (Page.DiagAudit.append pq75_2 pq75_3)) (by decide +kernel)

def plan80 : Page := ⟨52000,17068,342646,1,1,41720351,1124,46438,2910,15,3,383,316,10401⟩
private theorem pq80_0 : plan80.DiagAudit 0 12880 20667893670125767083488040 :=
  Page.packT101_ok 460 [
    [(460,0xedb20884414022496218a48edfbcc)],
    [(920,0x1db644924840a04a29351c8ed3bca)],
    [(1250,0x1db62492812104106528ab8ec7bc8),(1380,0x3b6c904110502512936e48ec7bc8)],
    [(1250,0x3b6c4a08140221129351caebbbc5),(1840,0x76d8a2112102824536ddaebbbc5)],
    [(1250,0x76c504420810892928a4aeafbc3),(2300,0xed8a2112484112935248eabbc3)],
    [(1250,0xed904490812492926e4ae9fbc0),(2760,0xed8a24924208949455b89ee9fbc0)],
    [(1250,0xedb22422412492926acae8fbbd),(3220,0xedb224924221145b8e384ee8fbbd)],
    [(1250,0xed912422412492cc55b7fee7fbba),(3680,0x3b66112490822598e4ae7bbba)],
    [(1250,0x3b608924204848a6e4ae6bbb7),(4140,0x76cc22484104526ec8e67bb7)],
    [(1250,0x3b6c822420422518a5ae57bb3),(4600,0x76c5044204a0d28da5f8e53bb3)],
    [(1250,0x76d90441248413324ae3fbaf),(5060,0x76c892812492937236aee3fbaf)],
    [(1250,0x76c9028105025a72363ee27baa),(5520,0x1db14492104196e5ae23baa)],
    [(1250,0xed822490484527235aee0bba5),(5980,0x3b64814092516e5ae07ba5)],
    [(1250,0x1db141021025272350edebb9f),(6440,0x76251210283325ade7b9f)],
    [(1250,0x1db608904828a55b45edcbb99),(6900,0x7628924208b52b44edc7b99)],
    [(1250,0x3b608920908972339eda3b92),(7360,0xec8921105272337ed9fb91)],
    [(1250,0x76c112410515232bed77b89),(7820,0x1d8a24204b4d797ad6fb89)],
    [(1250,0xed910810496ab1bed43b80),(8280,0x1db240921236318ed3bb7f)],
    [(1250,0x1db12482416a308ed07b74),(8740,0x3b660a04332305ecffb74)],
    [(1250,0x3b62490414daf2ecbfb67),(8329,0x76290242322efecb7b66)],
    [(1250,0xed82208094ac6bb57),(7869,0x1c8a0492e2d5ec63b56)],
    [(1250,0xed8904996e8bac07b44),(7409,0x7324828d8bfbb43)],
    [(1250,0x3b6248043ab8bb2b),(6949,0x3b04119aed28feb7fb2a)],
    [(1475,0x762412b5c38adbb0a),(6489,0x1c90fee838adbb0a)],
    [(6029,0x3b20816a07ae0)],
    [(5569,0xe80848e7aa5)],
    [(5109,0x50073fa4d)],
    [(2600,0x800),(4649,0x124879b9)]] (by decide +kernel)
private theorem pq80_1 : plan80.DiagAudit 12880 13364 32552536156585353216 :=
  Page.packT101_ok 484 [
    [(4189,0x876)]] (by decide +kernel)
theorem audit80 : plan80.Audit 0 plan80.stop 20667926222661923668841256 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq80_0 pq80_1) (by decide +kernel)

def plan83 : Page := ⟨52000,17068,310153,4,4,41711651,1124,46438,2910,19,3,428,351,10401⟩
private theorem pq83_0 : plan83.DiagAudit 0 12880 15776150409153029074419300 :=
  Page.packT101_ok 460 [
    [(460,0x76db22422490812494524e28e6fbb3)],
    [(920,0xedb62492492414094524dbae5fbaf)],
    [(1250,0x1db6c4a05024205044b4db8e4bbac),(1380,0x3b6d912814092492924e36e47bac)],
    [(1250,0x3b6d8a08140220a0916d48e37ba8),(1840,0x76db124a0812492916dc6e33ba8)],
    [(1250,0x76d8941040841041969c8e1fba3),(2300,0xedb224a05024928a6a3ae1fba3)],
    [(1250,0xedb305040908208a4db8e07b9f),(2760,0x1db64492812492524e2ae07b9f)],
    [(1250,0x1db625028108128349c8defb9a),(3220,0x3b6c1128121124b4a3adebb99)],
    [(1250,0x1db6c4940908124a663add3b94),(3680,0x76d8a24908828a6648dcfb94)],
    [(1250,0x3b6d8240220908a2e2adb3b8e),(4140,0xed8928840a05169c8dafb8e)],
    [(1250,0x76d8a0884020824d48d8fb87),(4600,0x1db044a04908a49cad8fb87)],
    [(1250,0xedb24092482494d48d6bb80),(5060,0x3b628224140a4a38d67b80)],
    [(1250,0x1db608908108229c8d43b78),(5520,0x3b6c8924921149c8d3fb78)],
    [(1250,0x3b6c4a01024865bad17b6f),(5980,0x76d9205021149bad13b6f)],
    [(1250,0x76d9040840229b8ce3b65),(6440,0xed8a4102492d48cdfb65)],
    [(1250,0xedb14092084938cabb5a),(6900,0x1db2250248654aca7b59)],
    [(1250,0x1db22810490946c6bb4d),(7360,0x3b62892420ccac67b4c)],
    [(1250,0x3b6289048259ac27b3f),(7820,0x76c4a04925aac1fb3e)],
    [(1250,0x76c902090536bd3b2e),(8280,0xed8a0812538bcbb2d)],
    [(1250,0xed920410518b77b1b),(8740,0x3b240921a6b6bb1a)],
    [(1250,0x1db04410118b0bb04),(8329,0x7628204a8affb03)],
    [(1250,0x3b60880488a8bae9),(7869,0xec902428a7fae8)],
    [(1250,0x3b624928bc869f3ac9),(7409,0x1d8924249e3ac8)],
    [(1250,0x76c82205c1293baa2),(6949,0x3b12422927aa0)],
    [(1475,0x1db1137c0283fa6e),(6489,0xe410283fa6e)],
    [(6029,0xec890717a2e)],
    [(5569,0x2d0eee58b9d8)],
    [(5109,0x1635395b)],
    [(4649,0x88d)]] (by decide +kernel)
private theorem pq83_1 : plan83.DiagAudit 12880 13364 0 :=
  Page.packT101_ok 484 [
    [(4189,0x1)]] (by decide +kernel)
theorem audit83 : plan83.Audit 0 plan83.stop 15776150409153029074419300 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq83_0 pq83_1) (by decide +kernel)

def plan88 : Page := ⟨52000,17068,298338,9,9,41697151,1124,46438,2910,24,6,460,378,10401⟩
private theorem pq88_0 : plan88.DiagAudit 0 12420 15202388624472379178419560 :=
  Page.packT101_ok 460 [
    [(460,0x1db124820976b31edabb9c)],
    [(920,0x1db640900a52b27ed8fb97)],
    [(1250,0x1db040820b6b6bb1ded6bb91),(1380,0x76c8840976b19ed67b91)],
    [(1250,0x1db144020a8b33b11ed47b8b),(1840,0x3b62504663b36b0ded43b8a)],
    [(1250,0x3b641100e414eb04ed23b84),(2300,0x76c4a0126adbb01ed1bb84)],
    [(1250,0x3b12492de496ab3af7ecf7b7d),(2760,0x76c512116a97af3ecefb7c)],
    [(1250,0x76c42221c84aae8eccbb75),(3220,0xed8a0496a4fae4ecc3b74)],
    [(1250,0x1db20012a2d8ec9bb6c),(3680,0x1d984096a03ad4ec8fb6b)],
    [(1250,0xed8a00ba74a2c7ec63b63),(4140,0x3b64412e2c2ec5bb62)],
    [(1250,0x1db0209adea2b5ec2bb58),(4600,0x3b244a074a2afec1fb57)],
    [(1250,0x1db0249af09aa0ebe7b4c),(5060,0x76c490a29aebdbb4b)],
    [(1250,0x76c400528aeba3b3f),(5520,0xec9025a83eb93b3e)],
    [(1250,0x3b2117c94be5272eb53b31),(5980,0x1d902226beb43b2f)],
    [(1250,0x76c4124e4a57eafbb20),(6440,0x1d912124feaebb1f)],
    [(1250,0x1d901f5c1aa9bb0e),(6900,0x3b121231ea87b0c)],
    [(1250,0x1db004eb96a2fafa),(7360,0x76409aa1baf8)],
    [(1250,0x3b1131c069b7ae2),(7820,0xec81899fae0)],
    [(1250,0x7620a97492fac8),(8280,0x1c886913ac5)],
    [(1250,0x76208f70893aa9),(8740,0x1d812873aa6)],
    [(1250,0x76238f96ce7e3a86),(8329,0x39027bfa82)],
    [(1250,0xe427f931e717a5c),(7869,0x7026efa58)],
    [(1250,0x1d80ebe627a2b),(7409,0x7305f7a26)],
    [(1250,0x3b098e50b9f1),(6949,0xe04cf9ea)],
    [(6489,0x7016e3679a1)],
    [(6029,0x1c193943)],
    [(5569,0x70c6)],
    [(5109,0x80e)]] (by decide +kernel)
private theorem pq88_1 : plan88.DiagAudit 12420 13364 0 :=
  Page.packT101_ok 944 [
    [(4649,0x1)]] (by decide +kernel)
theorem audit88 : plan88.Audit 0 plan88.stop 15202388624472379178419560 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq88_0 pq88_1) (by decide +kernel)

def plan93 : Page := ⟨52000,17068,224492,15,16,41676851,1124,46438,2910,31,6,438,360,10401⟩
private theorem pq93_0 : plan93.DiagAudit 0 10540 9836363520137835520016640 :=
  Page.packT101_ok 620 [
    [(620,0xedb14082092e2ffece7b6e)],
    [(1240,0x1db64410412a2ebeca7b62)],
    [(1200,0x3b6c88049c1e93ac5bb54),(1860,0xedb141025cac4fb53)],
    [(1200,0x76d90041092bbec0bb44),(2480,0x1db324828d8bfbb43)],
    [(1200,0xedb0436f90128babb32),(3100,0xed8a4423a09a99eb9fb30)],
    [(1200,0x3b628000a8b43b1d),(3720,0x76cc824bab33b1b)],
    [(1200,0x76c880026acbb05),(4340,0xed8a2046ab7b03)],
    [(1200,0x76c81251c16a43ae9),(4960,0x1db12428a2fae7)],
    [(1200,0xed880523929a7aca),(5580,0x3b6241698fac7)],
    [(1200,0x1db020b7708f3aa5),(6200,0x7664128d7aa2)],
    [(1200,0x1db054e49672827a79),(6820,0x76488bf4807a76)],
    [(1200,0x76c0155e733a46),(7440,0x1d90270fa42)],
    [(1200,0x762213904e61ba0a),(8060,0x1d90f1e5eba05)],
    [(1200,0x1d90a4e4c79c1),(8680,0x76048f9bb)],
    [(1200,0x76232b968),(8389,0xe62eb962)],
    [(1200,0xec1338fd),(7769,0x1c0df8f4)],
    [(1200,0x3b073),(7149,0x7067)]] (by decide +kernel)
private theorem pq93_1 : plan93.DiagAudit 10540 11780 0 :=
  Page.packT101_ok 1240 [
    [(6529,0x7000)]] (by decide +kernel)
private theorem pq93_2 : plan93.DiagAudit 11780 13364 0 :=
  Page.packT101_ok 1584 [
    [(5289,0x1)]] (by decide +kernel)
theorem audit93 : plan93.Audit 0 plan93.stop 9836363520137835520016640 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq93_0 (Page.DiagAudit.append pq93_1 pq93_2)) (by decide +kernel)

def plan94 : Page := ⟨52000,17068,212677,17,18,41671051,1124,46438,2910,34,6,542,445,10401⟩
private theorem pq94_0 : plan94.DiagAudit 0 9840 9174699480780313782106896 :=
  Page.packT101_ok 820 [
    [(820,0x76db124125f3a05bac97b5b)],
    [(1450,0x1db624904c3f413ac33b47),(1640,0x76d8a409094ac27b46)],
    [(1450,0x76db120804aabbfb30),(2460,0x1db22882538bafb2f)],
    [(1450,0xedb120958e498b37b15),(3280,0x3b62c124aab27b13)],
    [(1450,0x1db604914e096a97af4),(4100,0xed892498a83af2)],
    [(1450,0x3b64462f25bf929d7acd),(4920,0xed921ffd089c3aca)],
    [(1450,0x76c81241cbef48f7a9d),(5740,0x3b664148dba9a)],
    [(1450,0xedb104a398fe7e3a63),(6560,0xec5027c3a5f)],
    [(1450,0x3b602ff931e697a1b),(7380,0x1d91066fa17)],
    [(1450,0xed80bce4f79c1),(8200,0x7244c79bb)],
    [(1450,0x7622e794d),(8869,0xe82a3946)],
    [(1450,0xec01f8b5),(8049,0x3b0ac)]] (by decide +kernel)
private theorem pq94_1 : plan94.DiagAudit 9840 11480 0 :=
  Page.packT101_ok 1640 [
    [(7229,0x3b000)]] (by decide +kernel)
private theorem pq94_2 : plan94.DiagAudit 11480 13364 0 :=
  Page.packT101_ok 1884 [
    [(5589,0x1)]] (by decide +kernel)
theorem audit94 : plan94.Audit 0 plan94.stop 9174699480780313782106896 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq94_0 (Page.DiagAudit.append pq94_1 pq94_2)) (by decide +kernel)

def plan123 : Page := ⟨37000,12145,164779,57,64,45339207,1124,46438,2910,48,12,367,771,2891⟩
private theorem pq123_0 : plan123.DiagAudit 0 5740 3589078670393860766009760 :=
  Page.packT101_ok 820 [
    [(820,0x76c0447054f86a53aff)],
    [(1450,0xec042f1ebcb3f2957ace),(1640,0x76449df8917ac8)],
    [(1450,0x1d8080e3fb980e817a8e),(2460,0x1d9827c7a86)],
    [(1450,0x76c1eb90be683a3b),(3280,0x390dce617a30)],
    [(1840,0x3b046e3df9bc),(4100,0xe63df9bc)],
    [(4920,0x1c0b391a)],
    [(5740,0x822)]] (by decide +kernel)
private theorem pq123_1 : plan123.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq123_2 : plan123.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq123_3 : plan123.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit123 : plan123.Audit 0 plan123.stop 3589078670393860766009760 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq123_0 pq123_1) (Page.DiagAudit.append pq123_2 pq123_3)) (by decide +kernel)

def plan130 : Page := ⟨88021,28892,530000,3,3,36833541,1124,46614,2847,30,12,1004,824,17605⟩
private theorem pq130_0 : plan130.DiagAudit 0 22000 297167745238978049514781872 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d9104b47462b4ec13b4fee43bc5)],
    [(1750,0x76400262a4ebdfb45ee27bc1),(2200,0x1d901c7c9cf49a9cebcbb42ee23bc1)],
    [(1750,0xec8100caba3b3aee0bbbd),(3300,0x72030b82628aeb8fb37ee07bbd)],
    [(1750,0x1cc8043ab63b2eedebbb8),(4400,0x76427f809a76eb4fb2aede7bb8)],
    [(1750,0x760878f05269eb1fb20edc7bb3),(5500,0x1c43c7012ab03b1dedbfbb3)],
    [(1750,0x398009aacfb11ed9fbae),(6600,0x1d827704aaab3b0ded97bad)],
    [(1750,0x1d9005b3a8a7bb01ed6fba7),(7700,0x702038a5bafced67ba7)],
    [(1750,0x730008a1baeeed3bba0),(8800,0x76241a9fbae9ed33b9f)],
    [(1750,0x3b10483949afad9ed03b97),(9900,0x7244239898bad3ecf7b97)],
    [(1750,0x7200b2f4937ac1ecbfb8d),(11000,0xec80690fabbecb3b8d)],
    [(1750,0xec460f06aa5ec6fb82),(12100,0x1c88487fa9eec5fb81)],
    [(1750,0x1c4905e6285ec0fb74),(13200,0x38827dba7debffb73)],
    [(1750,0x38029fda60eba3b63),(14300,0x7302256eb8fb61)],
    [(1750,0x1d841f223d234eb1bb4e),(14593,0xe21a28eb03b4c)],
    [(1750,0x7118fc1feea73b33),(13493,0xe14bc9efea57b31)],
    [(1750,0x706be4479bbe9a3b10),(12393,0xe43d39a8e97bb0d)],
    [(1750,0xec13790ce74baa1),(11293,0x706857adc)],
    [(2600,0x7061e50fa32),(10193,0xe06c7a96)],
    [(9093,0x14463a28)],
    [(7993,0x95d)]] (by decide +kernel)
private theorem pq130_1 : plan130.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    [(6893,0x1)]] (by decide +kernel)
theorem audit130 : plan130.Audit 0 plan130.stop 297167745238978049514781872 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq130_0 pq130_1) (by decide +kernel)

def plan133 : Page := ⟨88021,28892,515000,6,6,36824841,1124,46614,2847,38,12,1128,926,17605⟩
private theorem pq133_0 : plan133.DiagAudit 0 21600 263815912512254885179898880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db22080929eebafb33edd7bac)],
    [(1600,0x76c802046b53b22eda3ba5),(2880,0x7640127e0c8b3bb1eed9fba4)],
    [(1600,0xecc1009aaf3b0eed6bb9c),(4320,0x76c00f8e0aaad7b0aed63b9b)],
    [(1600,0x1d890018a83af8ed2bb91),(5760,0xec50c4e0a8a63af3ed23b91)],
    [(1600,0xec8547258b96a03adeecdfb85),(7200,0x1d8888e8169dfad9ecd3b84)],
    [(1600,0x3b1432f826ac0ec87b77),(8640,0x3b045e414947abaec7bb76)],
    [(1600,0x762095be629dec1bb65),(10080,0x1d882a296ec0fb64)],
    [(1600,0x76408e731be275eb9fb50),(11520,0x3a10626ceb8bb4f)],
    [(1600,0x1d80299d244eb03b36),(12960,0x7221a3aeaefb34)],
    [(1600,0x7603f78aa47b15),(14400,0xe401fcea2fb13)],
    [(1600,0x71137c967695baea),(14493,0x3888937ae7)],
    [(1600,0xe02ff962e823ab0),(13053,0x3b127f7aac)],
    [(1600,0x3b09ce56ba21),(11613,0x70c7e63fa59)],
    [(2600,0x1c14f949),(10173,0x1c3b39db)],
    [(8733,0x900)]] (by decide +kernel)
private theorem pq133_1 : plan133.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit133 : plan133.Audit 0 plan133.stop 263815912512254885179898880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq133_0 pq133_1) (by decide +kernel)

def plan139 : Page := ⟨88021,28892,470000,12,12,36807441,1124,46614,2847,43,12,1215,997,17605⟩
private theorem pq139_0 : plan139.DiagAudit 0 21600 269295088545689634609579072 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d882400cab0ebdbb37edcfba7)],
    [(1800,0x3b64402038b57b1ded83b9a),(3600,0x1db12478f412ab3bb19ed7bb99)],
    [(1800,0x76c480416abbafeed23b8a),(5400,0x76c452720a8a9baf9ed1bb8a)],
    [(1800,0xed9004bbf2aad8ecb3b77),(7200,0xed824708169dbad2eca7b76)],
    [(1800,0x76400062aaec23b5f),(9000,0x7624848f7aa3ec13b5d)],
    [(1800,0x3b623338339da72eb73b3f),(10800,0x1d9105a68eb5fb3e)],
    [(1800,0xec466727fc22bea8fb16),(12600,0x3b22121fea73b14)],
    [(1800,0x3b1195ca676967adf),(14400,0x1cc16943adc)],
    [(1800,0x3b02ee31395ce7dba93),(14493,0x1d852727aba8e)],
    [(1800,0x380b8e5b3a24),(12693,0x709ae56fa1e)],
    [(2295,0xec147933),(10893,0x1c1ff970)],
    [(9093,0x833)]] (by decide +kernel)
private theorem pq139_1 : plan139.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit139 : plan139.Audit 0 plan139.stop 269295088545689634609579072 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq139_0 pq139_1) (by decide +kernel)

def plan148 : Page := ⟨88021,28892,320000,23,24,36772641,1124,46614,2847,68,24,1277,1326,13914⟩
private theorem pq148_0 : plan148.DiagAudit 0 16200 179857426183544651448819456 :=
  Page.packT101_ok 1800 [
    [(1800,0x76007bf2dfd267eb8fb56)],
    [(1800,0xec050f247c22feae3b3a),(3600,0x1d83a71f7d21ceabbb36)],
    [(1800,0x1d81df193cacfaa0fb16),(5400,0x3801f131c9d5e9dbb11)],
    [(1800,0x760b9c7d72907ae7),(7200,0x1c07f888cbae2)],
    [(1800,0xec217938e7c3aac),(9000,0x3b10773aa5)],
    [(1800,0x3b0bae623a5e),(10800,0x7605bfa54)],
    [(1800,0x7012e4039f5),(12600,0xec37f9e9)],
    [(1800,0x1c117965),(14400,0x1c053953)],
    [(14493,0x7075)]] (by decide +kernel)
private theorem pq148_1 : plan148.DiagAudit 16200 21600 0 :=
  Page.packT101_ok 5400 [
    [(12693,0x800)]] (by decide +kernel)
private theorem pq148_2 : plan148.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit148 : plan148.Audit 0 plan148.stop 179857426183544651448819456 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq148_0 (Page.DiagAudit.append pq148_1 pq148_2)) (by decide +kernel)

def plan153 : Page := ⟨88021,28892,329167,41,44,36714641,1124,46614,2847,94,24,925,1664,8029⟩
private theorem pq153_0 : plan153.DiagAudit 0 15000 278368557383981892430334400 :=
  Page.packT101_ok 2500 [
    [(2100,0xed88a4e3fb95ae427aeb73b38),(2500,0x3b0033b92ee5a69eb4bb35)],
    [(2100,0x3b10f7c717297cdbf6a57b03),(5000,0x76c0f38a9e46faaa27aff)],
    [(2100,0xed8227179c9bf08dbab9),(7500,0xed886897ab2)],
    [(2100,0x76c21f919e6c3a4d),(10000,0x3b20663a43)],
    [(12500,0xec317999)],
    [(15000,0x87b)]] (by decide +kernel)
private theorem pq153_1 : plan153.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq153_2 : plan153.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq153_3 : plan153.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit153 : plan153.Audit 0 plan153.stop 278368557383981892430334400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq153_0 pq153_1) (Page.DiagAudit.append pq153_2 pq153_3)) (by decide +kernel)

def plan168 : Page := ⟨88021,28892,453462,77,77,36618941,1124,46614,2847,134,24,684,1674,5890⟩
private theorem pq168_0 : plan168.DiagAudit 0 12600 383022848312542115304552000 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b6204c7247b8351c16b33b14)],
    [(1800,0xedb000877069f90a63aea),(3600,0xedb0127c12fe5ff96a33ae5)],
    [(1800,0x76c01f9153c7df29fcd2f2963ab3),(5400,0x3b621c38c6e47b86927aad)],
    [(1800,0x1db02ae2178e2e5079a2e81fa6e),(7200,0x1db042e293827cfa65)],
    [(9000,0x3b6039c4670613a07)],
    [(10800,0x7643c3988)],
    [(12600,0x20678d3)]] (by decide +kernel)
private theorem pq168_1 : plan168.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq168_2 : plan168.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq168_3 : plan168.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit168 : plan168.Audit 0 plan168.stop 383022848312542115304552000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq168_0 pq168_1) (Page.DiagAudit.append pq168_2 pq168_3)) (by decide +kernel)

def plan172 : Page := ⟨88021,28892,464231,81,90,49018430,1124,46614,2847,139,48,926,2332,5732⟩
private theorem pq172_0 : plan172.DiagAudit 0 12600 375326053591059858941193600 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b080e4479a8e917ae5)],
    [(1800,0x7017e2d7958e80fab3),(3600,0xec20f92de78faa8)],
    [(1800,0x1c11b8f8e6cba76),(5400,0x1c01b8c2e62fa67)],
    [(1800,0x3b080e53ba27),(7200,0x703be473a14)],
    [(9000,0x1c2439a7)],
    [(10800,0x7115)],
    [(12600,0x83f)]] (by decide +kernel)
private theorem pq172_1 : plan172.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq172_2 : plan172.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq172_3 : plan172.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit172 : plan172.Audit 0 plan172.stop 375326053591059858941193600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq172_0 pq172_1) (Page.DiagAudit.append pq172_2 pq172_3)) (by decide +kernel)

def plan176 : Page := ⟨75000,24618,451597,3,3,38945516,1124,46614,2847,26,6,997,818,15001⟩
private theorem pq176_0 : plan176.DiagAudit 0 18000 127672484972374015399224000 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b62890810822db8d4bb7bee7fbbe)],
    [(1800,0x76d9124124149a61deb6bee4fbb6),(3600,0xed892490822d48cf3b6aee4fbb6)],
    [(1800,0x3b625024124b76b58ee17bac),(5400,0x3b62502492948c93b57ee13bac)],
    [(1800,0x76c812410936c27b41edcfba0),(7200,0xecc92104538c1bb3fedcbb9f)],
    [(1800,0xed8940808a8b97b23ed73b90),(9000,0x3b628840a56b20ed6fb8f)],
    [(1800,0x76c810484eafcecfbb7a),(10800,0xecc924232af9ecf7b7a)],
    [(1800,0xed821d3c82aac9ec57b5c),(12600,0x3b24412aac4ec4fb5b)],
    [(1800,0x3b22096de527feb6bb30),(12019,0x1d8a20cab5bb2f)],
    [(1800,0x1db104eb869f7ae8),(10219,0x7244939a9e3ae6)],
    [(2600,0xec1d38fbe61ba17),(8419,0x510733a5d)]] (by decide +kernel)
private theorem pq176_1 : plan176.DiagAudit 18000 19275 5727115649419893122400 :=
  Page.packT101_ok 1275 [
    [(6619,0x20138e9)]] (by decide +kernel)
theorem audit176 : plan176.Audit 0 plan176.stop 127678212088023435292346400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq176_0 pq176_1) (by decide +kernel)

def plan183 : Page := ⟨75000,24618,428165,10,10,38925216,1124,46614,2847,34,12,1032,847,15001⟩
private theorem pq183_0 : plan183.DiagAudit 0 18720 127854171213192364133848320 :=
  Page.packT101_ok 1440 [
    [(1440,0x764082e3d1ab37b20edafbab)],
    [(1600,0xec84472018ab7b07ed6bba0),(2880,0xec88c1e0a8a93b02ed5fba0)],
    [(1600,0x3b00014a23aeaed17b94),(4320,0x1d907ae4289fbae3ed0bb93)],
    [(1600,0x3b1048792977ac7ecb3b84),(5760,0x3b027e414947ac0eca3b83)],
    [(1600,0xec0948e6a9eec37b71),(7200,0xec882877a96ec27b70)],
    [(1600,0x1cc0fbe1a6deba3b59),(8640,0x3b202a63eb8fb58)],
    [(1600,0x1c44ff247d232eaebb3b),(10080,0x7621225ead3b39)],
    [(1600,0x70181ca9faa03b14),(11520,0xec09d9e9e3b11)],
    [(1600,0xe085c73748dbadf),(12960,0x39088afadb)],
    [(1600,0x1c15f913e74fa97),(11659,0x398f9e713a91)],
    [(1600,0x706be52ba2e),(10219,0xe24d7a26)],
    [(8779,0x1c15397e)],
    [(7339,0x83d)]] (by decide +kernel)
private theorem pq183_1 : plan183.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    [(5899,0x1)]] (by decide +kernel)
theorem audit183 : plan183.Audit 0 plan183.stop 127854171213192364133848320 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq183_0 pq183_1) (by decide +kernel)

def plan185 : Page := ⟨75000,24618,400473,12,12,38919416,1124,46614,2847,37,12,1124,921,15001⟩
private theorem pq185_0 : plan185.DiagAudit 0 17280 114138098590299062925565440 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b640917e0a8b03b12ed7bb9f)],
    [(1600,0x76c81265c88a77af6ed2bb93),(2880,0xed88b6e426a4faf1ed1fb92)],
    [(1600,0x1d810543929d3ad6eccbb83),(4320,0x1d8869e4869a7acfecbbb82)],
    [(1600,0x7620173e6aafec57b70),(5760,0x3b010e4848e3aa7ec47b6f)],
    [(1600,0x7642f792be6281ebc7b59),(7200,0x1d9906a77ebb3b57)],
    [(1600,0x1d88d7e0a49eb1bb3c),(8640,0x3b20523deb03b3a)],
    [(1600,0x7603db98a43b17),(10080,0x76241f7ea27b14)],
    [(1600,0x7610dc8df6937ae6),(11520,0x1c87ffa90fae2)],
    [(1600,0xec27f948e7d7aa5),(12960,0x7047a7aa0)],
    [(1600,0x3b0bde60ba4c),(11659,0x709de5c3a45)],
    [(1600,0xec3839cd),(10219,0x1c31f9c3)],
    [(8779,0x70f7)]] (by decide +kernel)
private theorem pq185_1 : plan185.DiagAudit 17280 19275 0 :=
  Page.packT101_ok 1995 [
    [(7339,0x1)]] (by decide +kernel)
theorem audit185 : plan185.Audit 0 plan185.stop 114138098590299062925565440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq185_0 pq185_1) (by decide +kernel)

def plan191 : Page := ⟨75000,24618,272662,21,24,38884616,1124,46614,2847,55,12,972,921,12984⟩
private theorem pq191_0 : plan191.DiagAudit 0 14400 75743390365318324727654400 :=
  Page.packT101_ok 1800 [
    [(1800,0xedb200004dac63b5c)],
    [(1800,0xed8923ef801a99ebb3b3a),(3600,0x1db020e102628feb9bb38)],
    [(1800,0x3b6047170663a6acbb0e),(5400,0x1db1082aaafb0b)],
    [(1800,0x76d80253cc8f299fad3),(7200,0x76802497bacf)],
    [(1800,0x1db0131c87f0813a81),(9000,0xed8847e3a7c)],
    [(1800,0x76c17b8ece5f3a0f),(10800,0x3b125afa08)],
    [(1800,0x3b007e2df969),(12600,0xec27b95e)],
    [(1800,0x3b063),(12019,0x7053)]] (by decide +kernel)
private theorem pq191_1 : plan191.DiagAudit 14400 19275 0 :=
  Page.packT101_ok 4875 [
    [(10219,0x800)]] (by decide +kernel)
theorem audit191 : plan191.Audit 0 plan191.stop 75743390365318324727654400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq191_0 pq191_1) (by decide +kernel)

def plan192 : Page := ⟨75000,24618,272662,25,28,38873016,1124,46614,2847,61,24,1161,1311,10907⟩
private theorem pq192_0 : plan192.DiagAudit 0 13200 81860324800409954039672640 :=
  Page.packT101_ok 1100 [
    [(1100,0xec04e7247ca3beb27b4e)],
    [(1750,0xec16b8e9e5eba10eaa3b39),(2200,0x1d810f171d1f8ea6fb35)],
    [(1750,0x388a7e5079dfea0bb20),(3300,0x760ddc9c4e9cfb1b)],
    [(1750,0x760b7c7ff2957b02),(4400,0x1c0678a917afd)],
    [(1750,0x7002e2d3968e88badf),(5500,0x3b0683fad8)],
    [(1750,0xec17391ee79bab4),(6600,0x72073faac)],
    [(1750,0x3b0c6e67fa80),(7700,0xe0613a76)],
    [(1750,0x705de52ba40),(8800,0xe44a7a34)],
    [(1750,0xec38b9f2),(9900,0x1c2e79e2)],
    [(1750,0x1c17b98e),(11000,0x1c0a397b)],
    [(1844,0x3b107),(12100,0x70f4)],
    [(12519,0x7039)]] (by decide +kernel)
private theorem pq192_1 : plan192.DiagAudit 13200 15400 0 :=
  Page.packT101_ok 2200 [
    [(11419,0x800)]] (by decide +kernel)
private theorem pq192_2 : plan192.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 3300 [
    [(9219,0x1)]] (by decide +kernel)
private theorem pq192_3 : plan192.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit192 : plan192.Audit 0 plan192.stop 81860324800409954039672640 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq192_0 pq192_1) (Page.DiagAudit.append pq192_2 pq192_3)) (by decide +kernel)

def plan201 : Page := ⟨75000,24618,377204,73,74,38739616,1124,46614,2847,110,24,647,1540,5168⟩
private theorem pq201_0 : plan201.DiagAudit 0 11520 158360394097893596060666880 :=
  Page.packT101_ok 1440 [
    [(1440,0xec42d703fb952e6a396adfb10)],
    [(1600,0x1db1151c8172bfcdf72a13ae8),(2880,0x7621d38d2e4cf8a9dbae2)],
    [(1600,0x3b6081c51f211cb7f091fab6),(4320,0x1db069e34b948d7aaf)],
    [(1600,0xed809ee43b983e7efa77),(5760,0x76c16f82793a6d)],
    [(2193,0x76c1eb8fee61ba1a),(7200,0x1d90e4e5fba1a)],
    [(8640,0x7623e79ab)],
    [(10080,0x1c10b915)],
    [(11520,0x837)]] (by decide +kernel)
private theorem pq201_1 : plan201.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq201_2 : plan201.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq201_3 : plan201.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit201 : plan201.Audit 0 plan201.stop 158360394097893596060666880 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq201_0 pq201_1) (Page.DiagAudit.append pq201_2 pq201_3)) (by decide +kernel)

def plan206 : Page := ⟨75000,24618,395557,81,90,49018430,1124,46614,2847,118,48,693,1747,4884⟩
private theorem pq206_0 : plan206.DiagAudit 0 9900 166362305762904458492102400 :=
  Page.packT101_ok 1100 [
    [(1100,0x7022e327977e8b7ae7)],
    [(1750,0xec21793de7f7ac6),(2200,0x1c12f90be767ab9)],
    [(1750,0x1c0df8fae71fa9e),(3300,0x3b0c1e677a8f)],
    [(1750,0x3b0aee61fa6f),(4400,0x706be55fa5d)],
    [(1750,0x7054e4fba37),(5500,0x7003e413a22)],
    [(2367,0x1c3339e0),(6600,0x1c2839da)],
    [(7700,0x1c093982)],
    [(8800,0x7113)],
    [(9900,0x883)]] (by decide +kernel)
private theorem pq206_1 : plan206.DiagAudit 9900 12100 0 :=
  Page.packT101_ok 2200 [
    [(12100,0x1)]] (by decide +kernel)
private theorem pq206_2 : plan206.DiagAudit 12100 15400 0 :=
  Page.packT101_ok 3300 [
    [(12519,0x1)]] (by decide +kernel)
private theorem pq206_3 : plan206.DiagAudit 15400 18700 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq206_4 : plan206.DiagAudit 18700 19275 0 :=
  Page.packT101_ok 575 [
    []] (by decide +kernel)
theorem audit206 : plan206.Audit 0 plan206.stop 166362305762904458492102400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq206_0 pq206_1) (Page.DiagAudit.append pq206_2 (Page.DiagAudit.append pq206_3 pq206_4))) (by decide +kernel)

def plan209 : Page := ⟨52000,17068,327876,2,2,40825728,1124,46614,2847,17,6,740,607,10401⟩
private theorem pq209_0 : plan209.DiagAudit 0 13200 21738215656280756237668800 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d910482a2ceec57b56ee43bc0)],
    [(1750,0x1d8a1c3c909ab4ec03b46ee17bba),(2200,0x3b240926aafebf3b44ee13bb9)],
    [(1750,0x3b22494de4c8b9fb34ede3bb2),(3300,0x7644829a90eb8fb31eddfbb1)],
    [(1750,0xec49042ab2fb1eeda7ba8),(4400,0x1d8904bab1bb1bed9fba8)],
    [(1750,0x1d910028aa7b03ed5bb9d),(5500,0x1d9108242ea8faffed53b9c)],
    [(1750,0x3b120149ffae2ecfbb8e),(6600,0x7420989e3addecf3b8e)],
    [(1750,0x7620974eaab8ec83b7b),(7700,0xe641490fab3ec77b7a)],
    [(1750,0x1c411fe2a83ebdfb61),(8800,0x5206a7bebcfb60)],
    [(1750,0x388265ca3aeaffb3c),(8269,0x61235da30eaebb3a)],
    [(1750,0x7214fc9dfa9b7b03),(7169,0x1c41c3e993b00)],
    [(6069,0x71075fa9b)],
    [(2600,0x2287992),(4969,0x22c79be)]] (by decide +kernel)
private theorem pq209_1 : plan209.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    [(3869,0x1)]] (by decide +kernel)
theorem audit209 : plan209.Audit 0 plan209.stop 21738215656280756237668800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq209_0 pq209_1) (by decide +kernel)

def plan219 : Page := ⟨52000,17068,277661,12,12,40796728,1124,46614,2847,25,12,911,747,10401⟩
private theorem pq219_0 : plan219.DiagAudit 0 12300 18769114088388244197106896 :=
  Page.packT101_ok 820 [
    [(820,0x3b119dca474913ac2ece7b9e)],
    [(1450,0xe208cf0883aa6ec9bb93),(1640,0x1d90483fa9bec87b92)],
    [(1450,0x760b7c16de7e3a86ec3fb87),(2460,0x3902797a7aec2bb86)],
    [(1450,0x1c4547273e262ebd7b79),(3280,0x1d8919e6dba55ebbfb77)],
    [(1450,0x1d83271fdca39eb63b68),(4100,0x721b5e22aeb43b66)],
    [(1450,0x380bbe587a0aead7b54),(4920,0x1c11f9eab3b51)],
    [(1450,0x706fe4839d4ea33b3b),(5740,0x1c41c0ea0bb38)],
    [(1450,0xe0353995e973b1e),(6560,0x1c2bb97ee943b1a)],
    [(1450,0x383d7288baf9),(7380,0x718853af5)],
    [(1450,0x1c0338f3e777acb),(8200,0xe272fac5)],
    [(1450,0x7086e61fa91),(8869,0x125cba89)],
    [(1450,0x1c46fa44),(8049,0x1c3ffa3b)],
    [(1450,0x1c2339de),(7229,0x219b9d1)],
    [(6409,0x713b)],
    [(5589,0x84e)]] (by decide +kernel)
private theorem pq219_1 : plan219.DiagAudit 12300 13364 0 :=
  Page.packT101_ok 1064 [
    [(4769,0x1)]] (by decide +kernel)
theorem audit219 : plan219.Audit 0 plan219.stop 18769114088388244197106896 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq219_0 pq219_1) (by decide +kernel)

def plan250 : Page := ⟨37000,12145,158946,49,56,44893079,1124,46614,2847,45,9,469,878,3244⟩
private theorem pq250_0 : plan250.DiagAudit 0 5500 3426042618919649267272800 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db20cfc907e006abbb03)],
    [(1750,0x3b621ef826bcca7096babf),(2200,0x76281493baba)],
    [(1750,0xed8096e413974e7a3a5f),(3300,0x1d90075ba57)],
    [(1807,0x76c0c38b7e5039ce),(4400,0x7604af9c7)],
    [(5500,0x1c0738e5)]] (by decide +kernel)
private theorem pq250_1 : plan250.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq250_2 : plan250.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq250_3 : plan250.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit250 : plan250.Audit 0 plan250.stop 3426042618919649267272800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq250_0 pq250_1) (Page.DiagAudit.append pq250_2 pq250_3)) (by decide +kernel)

def plan263 : Page := ⟨88021,28892,507500,8,8,36819041,1124,48254,2760,40,24,1926,1580,17605⟩
private theorem pq263_0 : plan263.DiagAudit 0 21600 311698350972175361216159232 :=
  Page.packT101_ok 1440 [
    [(1440,0xe03b397ee84baa8ecdbbab)],
    [(1600,0xe42f3954e7bfa8cec93ba2),(2880,0xe428793de773a80ec7fba1)],
    [(1600,0xec21b926e723a6eec3fb98),(4320,0x1c1a390ce6cba60ec27b97)],
    [(1600,0x3824f1e5da4bebdfb8d),(5760,0x701abea3cebc3b8b)],
    [(1600,0x70171ca24eb73b80),(7200,0xe12fca12eb53b7e)],
    [(1600,0x7076e4d79f7eaf3b6f),(8640,0x7050e4579e3eacfb6d)],
    [(1600,0x702ae3d79c4ea5fb5c),(10080,0x1c3479adea33b59)],
    [(1600,0x1c2b3988e9afb44),(11520,0x1c20b96ee97bb41)],
    [(1600,0x382af88dbb27),(12960,0x2087923e89fb23)],
    [(1600,0x70efe7dfb02),(14400,0xea793afc)],
    [(1600,0x7087e6a3ad2),(14493,0x12643aca)],
    [(1600,0x1c513a91),(13053,0x1c493a87)],
    [(1600,0x1c1fb9fe),(11613,0x2243a2a)],
    [(2600,0x711e),(10173,0x719d)],
    [(8733,0x8a7)]] (by decide +kernel)
private theorem pq263_1 : plan263.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit263 : plan263.Audit 0 plan263.stop 311698350972175361216159232 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq263_0 pq263_1) (by decide +kernel)

def plan273 : Page := ⟨88021,28892,350000,18,18,36790041,1124,48254,2760,59,24,1812,1486,17605⟩
private theorem pq273_0 : plan273.DiagAudit 0 17500 203763317974746395977915200 :=
  Page.packT101_ok 2500 [
    [(2100,0x760b5c6d72b9da69ebbfb69),(2500,0x1d88afe2a59eb9fb67)],
    [(2100,0x1d832f1ebc21feadfb46),(5000,0x702ee420aeab7b43)],
    [(2100,0x760e7c8c769b7b17),(7500,0x1c81a7e983b12)],
    [(2100,0xec21f946e833ad4),(10000,0x7167ebace)],
    [(2100,0x3b0a1e61fa75),(12500,0x7070e5b7a6c)],
    [(2100,0x1c3239e7),(15000,0x1c2879d9)],
    [(2100,0x7106),(13893,0x70ef)]] (by decide +kernel)
private theorem pq273_1 : plan273.DiagAudit 17500 22622 0 :=
  Page.packT101_ok 5122 [
    [(11393,0x800)]] (by decide +kernel)
theorem audit273 : plan273.Audit 0 plan273.stop 203763317974746395977915200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq273_0 pq273_1) (by decide +kernel)

def plan287 : Page := ⟨88021,28892,413750,65,66,36650841,1124,48254,2760,120,24,920,2088,6366⟩
private theorem pq287_0 : plan287.DiagAudit 0 15000 401827206263998137929059200 :=
  Page.packT101_ok 2500 [
    [(2100,0xed80042b833dc96b5fb24),(2500,0xed881b5c9372e9cbab37b20)],
    [(2100,0x3b6006cf060b82a3bae9),(5000,0x76c44ff1edc18a07ae4)],
    [(2100,0x3b622638f8e5739c2e8afa97),(7500,0x3b609bc12863a8f)],
    [(10000,0x7601ff8fae613a14)],
    [(12500,0xec28b956)],
    [(15000,0x809)]] (by decide +kernel)
private theorem pq287_1 : plan287.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq287_2 : plan287.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq287_3 : plan287.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit287 : plan287.Audit 0 plan287.stop 401827206263998137929059200 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq287_0 pq287_1) (Page.DiagAudit.append pq287_2 pq287_3)) (by decide +kernel)

def plan289 : Page := ⟨88021,28892,428750,69,70,36639241,1124,48254,2760,125,48,719,1671,6214⟩
private theorem pq289_0 : plan289.DiagAudit 0 14300 398772526058578763675918400 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d828f1b1cb1f8a37b22)],
    [(1750,0x38097143c99f29afb0b),(2200,0x3b073e42b9a9e943b02)],
    [(1750,0x3b063e3f799de917af0),(3300,0x702fe33f976e89bae6)],
    [(1750,0x701de303968e86bad1),(4400,0xec23793ce7dbac5)],
    [(1750,0xec1ef92de7a3aad),(5500,0x1c1038fae703a9e)],
    [(1750,0x1c0af8e9e6c3a83),(6600,0x3b0afe607a71)],
    [(2137,0x3b08ce58ba47),(7700,0x7045e4e3a3c)],
    [(8800,0xec3a79fd)],
    [(9900,0x1c1e39b0)],
    [(11000,0x7151)],
    [(12100,0x8da)],
    [(13200,0x83b)],
    [(14300,0x1)]] (by decide +kernel)
private theorem pq289_1 : plan289.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(14593,0x1)]] (by decide +kernel)
private theorem pq289_2 : plan289.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq289_3 : plan289.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit289 : plan289.Audit 0 plan289.stop 398772526058578763675918400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq289_0 pq289_1) (Page.DiagAudit.append pq289_2 pq289_3)) (by decide +kernel)

def plan293 : Page := ⟨88021,28892,445385,74,74,36627641,1124,48254,2760,130,48,780,1875,6019⟩
private theorem pq293_0 : plan293.DiagAudit 0 14300 412348907741244516301683600 :=
  Page.packT101_ok 1100 [
    [(1100,0x1d83071c7cb5f8a33b1d)],
    [(1750,0x3811715bc9d709abb06),(2200,0x3b07fe44b9ace93bafc)],
    [(1750,0x3b070e4179a0e90faea),(3300,0x703ce363979e893adf)],
    [(1750,0x702be32396ce863acb),(4400,0xec257940e7d7abe)],
    [(1750,0xec213931e79faa6),(5500,0x1c1278fee6fba97)],
    [(1750,0x1c0d78ede6bba7b),(6600,0x3b0b2e5ffa69)],
    [(2332,0x3b089e56ba39),(7700,0x7040e4d7a33)],
    [(8800,0xec37b9f2)],
    [(9900,0x1c1d39a4)],
    [(11000,0x7144)],
    [(12100,0x8ca)],
    [(13200,0x827)],
    [(14300,0x1)]] (by decide +kernel)
private theorem pq293_1 : plan293.DiagAudit 14300 17600 0 :=
  Page.packT101_ok 3300 [
    [(14593,0x1)]] (by decide +kernel)
private theorem pq293_2 : plan293.DiagAudit 17600 22000 0 :=
  Page.packT101_ok 1100 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq293_3 : plan293.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    []] (by decide +kernel)
theorem audit293 : plan293.Audit 0 plan293.stop 412348907741244516301683600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq293_0 pq293_1) (Page.DiagAudit.append pq293_2 pq293_3)) (by decide +kernel)

def plan308 : Page := ⟨75000,24618,434555,7,7,38933916,1124,48254,2760,34,12,1685,1383,15001⟩
private theorem pq308_0 : plan308.DiagAudit 0 17500 131338815939777654034864800 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d90001aac7b0aed73ba2),(2500,0x7600dd024a48eaa7b05ed6bba1)],
    [(2100,0x1d891c7c149dfadcecefb8e),(5000,0x7640969b7ad6ece3b8d)],
    [(2100,0xec46ef062a1ec43b73),(7500,0xec88288ba9aec33b72)],
    [(2100,0x1d88d2e1253eb53b4d),(10000,0x7301a48eb3fb4b)],
    [(2100,0x390bde5439e6e9ffb13),(12500,0x1c01d7e9dfb10)],
    [(2100,0xec24f945e7f3ab5),(12119,0x7107bfab1)],
    [(2100,0x7031e46fa0a),(9619,0x1440ba00)]] (by decide +kernel)
private theorem pq308_1 : plan308.DiagAudit 17500 19275 1212887349341779840800 :=
  Page.packT101_ok 1775 [
    [(7119,0x831)]] (by decide +kernel)
theorem audit308 : plan308.Audit 0 plan308.stop 131340028827126995814705600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq308_0 pq308_1) (by decide +kernel)

def plan312 : Page := ⟨75000,24618,426035,11,11,38922316,1124,48254,2760,34,12,1641,1347,15001⟩
private theorem pq312_0 : plan312.DiagAudit 0 17500 152749089248123201541998400 :=
  Page.packT101_ok 2500 [
    [(2100,0x1db043739305d1ab5bb27edc3bae),(2500,0x1d905ce886729275eb3bb22edbbbad)],
    [(2100,0xec48241c24a6faf9ed3fb9a),(5000,0x3b3049aa47af2ed33b99)],
    [(2100,0x3b0243b977eaabbec8fb7f),(7500,0xe6484907ab3ec7fb7d)],
    [(2100,0xe247a72dbda67eb8fb56),(10000,0x1d98cfe625ceb7bb54)],
    [(2100,0x3b0199caefaa1bb18),(12500,0xe641dfe9f7b15)],
    [(2100,0xec22b93ee7d7ab0),(12119,0x72079baaa)],
    [(2100,0x7005e3df9ed),(9619,0x1c36f9e2)]] (by decide +kernel)
private theorem pq312_1 : plan312.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    [(7119,0x1)]] (by decide +kernel)
theorem audit312 : plan312.Audit 0 plan312.stop 152749089248123201541998400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq312_0 pq312_1) (by decide +kernel)

def plan333 : Page := ⟨75000,24618,393262,80,80,38722216,1124,48254,2760,118,24,615,1540,4916⟩
private theorem pq333_0 : plan333.DiagAudit 0 11520 160741458913416497437731840 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c00bae423958e6ab94ab3b02)],
    [(1600,0xec42ff167c84f2c3cde709e3ad8),(2880,0x3b622038d9e4d7869a3ad1)],
    [(1600,0x3b602af90ae5b39d1e8e7aa4),(4320,0xec038f1abc9df4897a9b)],
    [(1600,0x76c0df8a0e42f979e7afa62),(5760,0x3b60bbc677074ba57)],
    [(2445,0x76c1ab8e7e5aba00),(7200,0x3b205aba00)],
    [(8640,0x76438798d)],
    [(10080,0x1c08f8f0)],
    [(11520,0x805)]] (by decide +kernel)
private theorem pq333_1 : plan333.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq333_2 : plan333.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq333_3 : plan333.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit333 : plan333.Audit 0 plan333.stop 160741458913416497437731840 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq333_0 pq333_1) (Page.DiagAudit.append pq333_2 pq333_3)) (by decide +kernel)

def plan336 : Page := ⟨52000,17068,342646,1,1,40828628,1124,48254,2760,15,8,986,809,10401⟩
private theorem pq336_0 : plan336.DiagAudit 0 12600 28707680615910572244988800 :=
  Page.packT101_ok 1800 [
    [(1800,0xe6253905a83eb97b40ee43bcd)],
    [(1800,0x1c854721253eafbb24edfbbc5),(3600,0x39105a4aeae3b21edf7bc4)],
    [(1800,0x7104b79aa37affed9fbb9),(5400,0x73245faaa17afbed97bb9)],
    [(1800,0xe00a3f492facded17ba9),(7200,0x1c816903ac6ed0fba8)],
    [(1800,0x1c465707bfa84ec53b90),(9000,0x60277fa7aec3fb8e)],
    [(1800,0x7116dc211eb07b63),(8069,0x1c0a01eaebb61)],
    [(6269,0x381778837afc)]] (by decide +kernel)
private theorem pq336_1 : plan336.DiagAudit 12600 13364 3116444826495324132864 :=
  Page.packT101_ok 764 [
    [(4469,0x967)]] (by decide +kernel)
theorem audit336 : plan336.Audit 0 plan336.stop 28710797060737067569121664 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq336_0 pq336_1) (by decide +kernel)

def plan343 : Page := ⟨52000,17068,299815,8,8,40808328,1124,48254,2760,24,12,1139,934,10401⟩
private theorem pq343_0 : plan343.DiagAudit 0 12960 20900394741375082609896960 :=
  Page.packT101_ok 1440 [
    [(1440,0xe4287808afab1ecc3b9b)],
    [(1600,0x1c46972bfea81ec3fb8a),(2880,0x1d456f2777a76ec2bb89)],
    [(1600,0x3b0217da47eb97b73),(4320,0x711d5ea3aeb7fb71)],
    [(1600,0x76147c1ffeac3b55),(5760,0x1c09eeeaa3b53)],
    [(1600,0xe03839a3e9afb2c),(7200,0x3818ee983b29)],
    [(1600,0x3826f083baf2),(8640,0xa87ffaed)],
    [(1600,0x7082e62ba9a),(8429,0x105d7a93)],
    [(1600,0x1c2ffa0b),(6989,0x226f9ff)],
    [(5549,0x8da)]] (by decide +kernel)
private theorem pq343_1 : plan343.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit343 : plan343.Audit 0 plan343.stop 20900394741375082609896960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq343_0 pq343_1) (by decide +kernel)

def plan346 : Page := ⟨52000,17068,295384,11,11,40799628,1124,48254,2760,24,12,1047,859,10401⟩
private theorem pq346_0 : plan346.DiagAudit 0 12960 23304516808903806981381120 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b061e0aaf293facded0fba5)],
    [(1600,0x1d8902e6a9cec8bb94),(2880,0x38927ffa91ec73b92)],
    [(1600,0x1c44ef263da60ebdfb7d),(4320,0xe22a52ebc3b7b)],
    [(1600,0x380c4e5aba14eb03b5e),(5760,0x1c1203eadfb5b)],
    [(1600,0x7039e3d79b3e9dfb33),(7200,0x1c33f99ce9afb30)],
    [(1600,0x1c163933e84faf5),(8640,0x9880faf0)],
    [(1600,0x707ce617a96),(8429,0x84ee5b7a8e)],
    [(1600,0x1c29b9f9),(6989,0x21fb9eb)],
    [(5549,0x8a9)]] (by decide +kernel)
private theorem pq346_1 : plan346.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit346 : plan346.Audit 0 plan346.stop 23304516808903806981381120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq346_0 pq346_1) (by decide +kernel)

def plan381 : Page := ⟨37000,12145,186087,73,80,44823479,1124,48254,2760,54,12,370,878,2550⟩
private theorem pq381_0 : plan381.DiagAudit 0 5740 4707852317775199294292400 :=
  Page.packT101_ok 820 [
    [(820,0x1db0034b929e60f84a7bafd)],
    [(1450,0x3b00323929e63b9f5e97facb),(1640,0x76c80693bac4)],
    [(1450,0x76c13f8bbe4a799be847a8a),(2460,0x1d9027eba80)],
    [(1450,0x7602ab928e6b3a34),(3280,0x3b1263fa28)],
    [(4100,0x7643ff9b1)],
    [(4920,0x1c0c7909)],
    [(5740,0x804)]] (by decide +kernel)
private theorem pq381_1 : plan381.DiagAudit 5740 7380 0 :=
  Page.packT101_ok 1640 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq381_2 : plan381.DiagAudit 7380 9020 0 :=
  Page.packT101_ok 820 [
    [],
    []] (by decide +kernel)
private theorem pq381_3 : plan381.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit381 : plan381.Audit 0 plan381.stop 4707852317775199294292400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq381_0 pq381_1) (Page.DiagAudit.append pq381_2 pq381_3)) (by decide +kernel)

def plan387 : Page := ⟨88021,28892,525000,4,4,36830641,1589,48284,3000,32,24,587,482,17605⟩
private theorem pq387_0 : plan387.DiagAudit 0 20400 415198110717644274342294336 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c467f2843ab2ed2bbc0),(3400,0xe01dc5972807aaaed1fbbf)],
    [(2100,0x1c18b911e70fa77ec97bb1),(6800,0x381f706c7a6dec87bb0)],
    [(2100,0xe135d22aebcfb9d),(10200,0x1c221cebb7b9b)],
    [(2100,0x1c36f9c0eaabb7d),(13600,0x1c2e79acea87b7b)],
    [(2100,0x2053924e8ebb48),(15293,0x7105e8afb45)],
    [(2100,0x817e5dbade),(11893,0x1c567ad6)]] (by decide +kernel)
private theorem pq387_1 : plan387.DiagAudit 20400 22622 392942044614181261909248 :=
  Page.packT101_ok 2222 [
    [(8493,0x989)]] (by decide +kernel)
theorem audit387 : plan387.Audit 0 plan387.stop 415591052762258455604203584 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq387_0 pq387_1) (by decide +kernel)

def plan389 : Page := ⟨88021,28892,515000,6,6,36824841,1589,48284,3000,38,24,704,578,17605⟩
private theorem pq389_0 : plan389.DiagAudit 0 20400 376811089780996914908291328 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c067f080fa9fecd3bad),(3400,0xe027c58747cfa96ecc3bac)],
    [(2100,0x382c7205da5cec23b99),(6800,0x381870667a50ec0bb98)],
    [(2100,0x707ee4ffa04eb2fb7c),(10200,0x1c11f4eb0fb7a)],
    [(2100,0x1c2a798ce9cfb50),(13600,0x38175e9a3b4d)],
    [(2100,0x70dae7bfb06),(15293,0xe8777b01)],
    [(2100,0x1c423a77),(11893,0x2397a6c)]] (by decide +kernel)
private theorem pq389_1 : plan389.DiagAudit 20400 22622 94649065223177115205632 :=
  Page.packT101_ok 2222 [
    [(8493,0x8c8)]] (by decide +kernel)
theorem audit389 : plan389.Audit 0 plan389.stop 376905738846220092023496960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq389_0 pq389_1) (by decide +kernel)

def plan410 : Page := ⟨88021,28892,350625,45,48,36703041,1589,48284,3000,101,24,650,1204,7792⟩
private theorem pq410_0 : plan410.DiagAudit 0 13350 410493411741149226557194800 :=
  Page.packT101_ok 4450 [
    [(2200,0xed88042b962e6f3a8b4fb2d),(4450,0x1db0035f933e5a65eb2bb29)],
    [(2200,0x7621d38e3e5579cae90babc),(8900,0x7604fc148cbab5)],
    [(13350,0x3b066e4739d4)]] (by decide +kernel)
private theorem pq410_1 : plan410.DiagAudit 13350 22250 0 :=
  Page.packT101_ok 8900 [
    [(15543,0x1)]] (by decide +kernel)
private theorem pq410_2 : plan410.DiagAudit 22250 22622 0 :=
  Page.packT101_ok 372 [
    []] (by decide +kernel)
theorem audit410 : plan410.Audit 0 plan410.stop 410493411741149226557194800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq410_0 (Page.DiagAudit.append pq410_1 pq410_2)) (by decide +kernel)

def plan431 : Page := ⟨75000,24618,472899,2,2,38948416,1589,48284,3000,24,24,500,410,15001⟩
private theorem pq431_0 : plan431.DiagAudit 0 17500 199723731367810824592492800 :=
  Page.packT101_ok 2500 [
    [(2100,0x50e4e6aba75ecdbbc8),(2500,0x70c9e667a6beccbbc7)],
    [(2100,0xe127ea42ec5fbbe),(5000,0xe0553a36ec4bbbd)],
    [(2100,0x105fca04ebc3bb2),(7500,0x2d9f5ebabbb1)],
    [(2100,0x1c2c79b4eaf3ba0),(10000,0x381a0eacfb9e)],
    [(2100,0x2093948e9cfb85),(12500,0x712de99bb83)],
    [(2100,0x70abe817b59),(12119,0x880e7c7b54)],
    [(2100,0x1c527b01),(9619,0x2493af7)]] (by decide +kernel)
private theorem pq431_1 : plan431.DiagAudit 17500 19275 287910502280680548326400 :=
  Page.packT101_ok 1775 [
    [(7119,0x9e4)]] (by decide +kernel)
theorem audit431 : plan431.Audit 0 plan431.stop 200011641870091505140819200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq431_0 pq431_1) (by decide +kernel)

def plan432 : Page := ⟨75000,24618,451597,3,3,38945516,1589,48284,3000,26,24,500,410,15001⟩
private theorem pq432_0 : plan432.DiagAudit 0 17500 181836346733373370616352000 :=
  Page.packT101_ok 2500 [
    [(2100,0x48d8e677a66eca3bbf),(2500,0xe062fa5cec93bbe)],
    [(2100,0xe103da2fec1bbb3),(5000,0x1c6a22ec03bb2)],
    [(2100,0x1029c1eceb6bba4),(7500,0x389dbeb4fba2)],
    [(2100,0x1c23f995ea83b8e),(10000,0x417fea5bb8c)],
    [(2100,0x7120e93bb6d),(12500,0x7102e907b6a)],
    [(2100,0x10757b37),(12119,0x845e703b32)],
    [(2100,0x1c423ace),(9619,0x237bac3)]] (by decide +kernel)
private theorem pq432_1 : plan432.DiagAudit 17500 19275 174756091485774368529600 :=
  Page.packT101_ok 1775 [
    [(7119,0x987)]] (by decide +kernel)
theorem audit432 : plan432.Audit 0 plan432.stop 182011102824859144984881600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq432_0 pq432_1) (by decide +kernel)

def plan439 : Page := ⟨75000,24618,428165,10,10,38925216,1589,48284,3000,34,24,682,560,15001⟩
private theorem pq439_0 : plan439.DiagAudit 0 17500 175608174744744455462136000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c1db91ee72ba78ec87bac),(2500,0x1c1238fbe6cba6bec6fbaa)],
    [(2100,0x7616bca33ebd3b98),(5000,0x1c2222ebb3b96)],
    [(2100,0x7030e4139dbeadfb7d),(7500,0x389c6eab7b7b)],
    [(2100,0x1c1d3969e997b55),(10000,0x414ce95fb52)],
    [(2100,0xe07cbb19),(12500,0x70a2e777b13)],
    [(2100,0x1c517ab5),(12119,0x1c49baac)],
    [(2100,0x20739fd),(9619,0x71ea)]] (by decide +kernel)
private theorem pq439_1 : plan439.DiagAudit 17500 19275 0 :=
  Page.packT101_ok 1775 [
    [(7119,0x1)]] (by decide +kernel)
theorem audit439 : plan439.Audit 0 plan439.stop 175608174744744455462136000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq439_0 pq439_1) (by decide +kernel)

def plan452 : Page := ⟨75000,24618,322189,49,56,38791816,1589,48284,3000,92,48,329,616,6576⟩
private theorem pq452_0 : plan452.DiagAudit 0 10800 185152801498031357176953600 :=
  Page.packT101_ok 1800 [
    [(1800,0xe01fc66f4973b28)],
    [(1800,0x1c16f931e84baf9),(3600,0x1c06f8fde7bfaee)],
    [(1800,0x70bce6d7abc),(5400,0x7079e623aad)],
    [(1800,0x7023e4fba6a),(7200,0x1c40ba55)],
    [(2425,0x1c1f39e0),(9000,0x21239da)],
    [(10800,0x7126)]] (by decide +kernel)
private theorem pq452_1 : plan452.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x800)]] (by decide +kernel)
private theorem pq452_2 : plan452.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq452_3 : plan452.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit452 : plan452.Audit 0 plan452.stop 185152801498031357176953600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq452_0 pq452_1) (Page.DiagAudit.append pq452_2 pq452_3)) (by decide +kernel)

def plan465 : Page := ⟨52000,17068,327876,2,2,40825728,1589,48284,3000,17,12,591,485,10401⟩
private theorem pq465_0 : plan465.DiagAudit 0 12500 30783090138854649346075200 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c1ff828ebacfed5fbc0),(2500,0x1c87e768c3ac9ed57bc0)],
    [(2100,0x1c277941e79fa8fecbfbb0),(5000,0x710767a87ecb3baf)],
    [(2100,0xe16dda34ebcfb96),(7500,0xe131e228ebbbb95)],
    [(2100,0x1c30b9a6ea43b68),(9569,0x4193ea1bb65)],
    [(2100,0x709de733aff),(7069,0x186dfaf9)]] (by decide +kernel)
private theorem pq465_1 : plan465.DiagAudit 12500 13364 3676006117588121616384 :=
  Page.packT101_ok 864 [
    [(4569,0x912)]] (by decide +kernel)
theorem audit465 : plan465.Audit 0 plan465.stop 30786766144972237467691584 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq465_0 pq465_1) (by decide +kernel)

def plan466 : Page := ⟨52000,17068,313107,3,3,40822828,1589,48284,3000,18,12,591,485,10401⟩
private theorem pq466_0 : plan466.DiagAudit 0 12500 28458235261604470439439168 :=
  Page.packT101_ok 2500 [
    [(2100,0x1c485748c7ac5ed3bbba),(2500,0x3884897abeed2fbb9)],
    [(2100,0x38467075fa7fec87ba6),(5000,0x712723a76ec77ba5)],
    [(2100,0xe137ca1ceb7bb88),(7500,0x1c1a0feb63b86)],
    [(2100,0x1c26b983e9c3b52),(9569,0x21db96de99bb4f)],
    [(2100,0x7064e66bad9),(7069,0x14613ad2)]] (by decide +kernel)
private theorem pq466_1 : plan466.DiagAudit 12500 13364 1490839849259176439808 :=
  Page.packT101_ok 864 [
    [(4569,0x8b5)]] (by decide +kernel)
theorem audit466 : plan466.Audit 0 plan466.stop 28459726101453729615878976 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq466_0 pq466_1) (by decide +kernel)

def plan467 : Page := ⟨52000,17068,310153,4,4,40819928,1589,48284,3000,19,12,591,485,10401⟩
private theorem pq467_0 : plan467.DiagAudit 0 12500 28002722977551319827321792 :=
  Page.packT101_ok 2500 [
    [(2100,0xec20f828cbac3ed2bbb5),(2500,0x390489babced1fbb4)],
    [(2100,0x38130e74fa79ec6bb9f),(5000,0x38918e70fa70ec57b9e)],
    [(2100,0xe127c210eb47b7d),(7500,0x1c1a03eb2fb7c)],
    [(2100,0x1c21b96ee96fb40),(9569,0x4958e943b3d)],
    [(2100,0x83ee5dfab9),(7069,0x1457fab1)]] (by decide +kernel)
private theorem pq467_1 : plan467.DiagAudit 12500 13364 459651074055009288192 :=
  Page.packT101_ok 864 [
    [(4569,0x866)]] (by decide +kernel)
theorem audit467 : plan467.Audit 0 plan467.stop 28003182628625374836609984 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq467_0 pq467_1) (by decide +kernel)

def plan469 : Page := ⟨52000,17068,304246,6,6,40814128,1589,48284,3000,22,24,347,284,10401⟩
private theorem pq469_0 : plan469.DiagAudit 0 12960 28027290623512086381404160 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c2439a0eadbba5)],
    [(1600,0x20e795eea2bb96),(2880,0x4142e9fbb94)],
    [(1600,0x710fe953b83),(4320,0x70eee91bb81)],
    [(1600,0x70afe84fb6a),(5760,0x886e803b67)],
    [(1600,0x14703b49),(7200,0x1c6a3b44)],
    [(1600,0x1c553b19),(8640,0x24d3b12)],
    [(1600,0x22ffad1),(8429,0x2243ac6)],
    [(1600,0x725b),(6989,0xa47)],
    [(5549,0x94a)]] (by decide +kernel)
private theorem pq469_1 : plan469.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit469 : plan469.Audit 0 plan469.stop 28027290623512086381404160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq469_0 pq469_1) (by decide +kernel)

def plan473 : Page := ⟨52000,17068,296861,10,10,40802528,1589,48284,3000,24,24,416,341,10401⟩
private theorem pq473_0 : plan473.DiagAudit 0 12960 28961326986215179851671040 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c32b9c6eb1bba3)],
    [(1600,0x1c1b797eea5bb92),(2880,0x4160ea27b8f)],
    [(1600,0x7128e96fb7b),(4320,0x7103e92bb78)],
    [(1600,0x70bee847b5d),(5760,0x890e7f3b59)],
    [(1600,0x836e6cfb34),(7200,0x1c663b2d)],
    [(1600,0x1c4dfaf8),(8640,0x244baef)],
    [(1600,0x2223a9e),(8429,0x2147a8f)],
    [(1600,0x720a),(6989,0x9f2)],
    [(5549,0x8ba)]] (by decide +kernel)
private theorem pq473_1 : plan473.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    [(4109,0x1)]] (by decide +kernel)
theorem audit473 : plan473.Audit 0 plan473.stop 28961326986215179851671040 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq473_0 pq473_1) (by decide +kernel)

def plan479 : Page := ⟨52000,17068,200861,19,20,40773528,1589,48284,3000,36,24,591,485,10401⟩
private theorem pq479_0 : plan479.DiagAudit 0 10800 17662651608368584271980800 :=
  Page.packT101_ok 1800 [
    [(1800,0x1c2ab98ce9dfb57)],
    [(1800,0x380570867b25),(3600,0x70e1e80fb1f)],
    [(1800,0x7065e66fadc),(5400,0x165f3ad2)],
    [(1800,0x1c39fa6c),(7200,0x22e7a5e)],
    [(1800,0x71ba),(9000,0x71a3)],
    [(1800,0x882),(8069,0x855)]] (by decide +kernel)
private theorem pq479_1 : plan479.DiagAudit 10800 13364 0 :=
  Page.packT101_ok 2564 [
    [(6269,0x1)]] (by decide +kernel)
theorem audit479 : plan479.Audit 0 plan479.stop 17662651608368584271980800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq479_0 pq479_1) (by decide +kernel)

def plan480 : Page := ⟨52000,17068,189046,21,24,40761928,1589,48284,3000,38,24,409,388,9003⟩
private theorem pq480_0 : plan480.DiagAudit 0 10080 17061710746712428071429120 :=
  Page.packT101_ok 1440 [
    [(1440,0xec3379a4ea0bb56)],
    [(1600,0x3829768e3b2d),(2880,0x39114e88bb27)],
    [(1600,0x70c2e763af6),(4320,0xe66f3aee)],
    [(1600,0x701ae56baa8),(5760,0x1c4d3a9c)],
    [(1600,0x1c2b7a38),(7200,0x21dba26)],
    [(1600,0x718f),(8640,0x7174)],
    [(1600,0x87a),(8429,0x84b)]] (by decide +kernel)
private theorem pq480_1 : plan480.DiagAudit 10080 13364 0 :=
  Page.packT101_ok 3284 [
    [(6989,0x1)]] (by decide +kernel)
theorem audit480 : plan480.Audit 0 plan480.stop 17061710746712428071429120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq480_0 pq480_1) (by decide +kernel)

def plan481 : Page := ⟨52000,17068,189046,25,28,40750328,1589,48284,3000,43,24,473,534,7562⟩
private theorem pq481_0 : plan481.DiagAudit 0 9000 18433561701378934524096000 :=
  Page.packT101_ok 1800 [
    [(1800,0x7013e3679a4e9d7b40)],
    [(1800,0x1c0df920e843b04),(3600,0xe87dfafc)],
    [(1800,0x706ae613aaa),(5400,0x12587a9f)],
    [(1800,0x1c2dba1f),(7200,0x2203a0d)],
    [(1800,0x7138),(9000,0x917)]] (by decide +kernel)
private theorem pq481_1 : plan481.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x800)]] (by decide +kernel)
private theorem pq481_2 : plan481.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit481 : plan481.Audit 0 plan481.stop 18433561701378934524096000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq481_0 (Page.DiagAudit.append pq481_1 pq481_2)) (by decide +kernel)

def plan486 : Page := ⟨52000,17068,231581,57,64,40645928,1589,48284,3000,67,24,204,427,4063⟩
private theorem pq486_0 : plan486.DiagAudit 0 8640 29641614866102408689658880 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d833f1d7cb9f8a43b1e)],
    [(1600,0x3b068e3ff99ce8ffae5),(2880,0x1c04b8689badc)],
    [(1600,0xec1a391ae74fa95),(4320,0x7406cba88)],
    [(1858,0x7055e4c3a16),(5760,0xe243fa10)],
    [(7200,0x1c06795a)],
    [(8640,0x824)]] (by decide +kernel)
private theorem pq486_1 : plan486.DiagAudit 8640 11520 0 :=
  Page.packT101_ok 2880 [
    [(8429,0x1)]] (by decide +kernel)
private theorem pq486_2 : plan486.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq486_3 : plan486.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit486 : plan486.Audit 0 plan486.stop 29641614866102408689658880 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq486_0 pq486_1) (Page.DiagAudit.append pq486_2 pq486_3)) (by decide +kernel)

def plan493 : Page := ⟨52000,17068,291249,91,100,48989430,1589,48284,3000,87,24,201,534,3201⟩
private theorem pq493_0 : plan493.DiagAudit 0 7200 36384629124124355959526400 :=
  Page.packT101_ok 1800 [
    [(1800,0xec03b71d5cb0f0973add)],
    [(1800,0x3b03ce317953e79fa80),(3600,0x3b20727a74)],
    [(2200,0x3b074e49b9e3),(5400,0xe04439e3)],
    [(7200,0x70f7)]] (by decide +kernel)
private theorem pq493_1 : plan493.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq493_2 : plan493.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq493_3 : plan493.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit493 : plan493.Audit 0 plan493.stop 36384629124124355959526400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq493_0 pq493_1) (Page.DiagAudit.append pq493_2 pq493_3)) (by decide +kernel)

def plan504 : Page := ⟨37000,12145,135564,33,40,44939479,1589,48284,3000,35,12,257,380,4108⟩
private theorem pq504_0 : plan504.DiagAudit 0 5760 3627020074027910749885440 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d809ae4678aaa3b2b)],
    [(1600,0x760c3c7d708e3adb),(2880,0x1cc637889bad4)],
    [(1600,0x1c0238c9e637a5a),(4320,0x7095e5c7a4f)],
    [(1813,0x1c163969),(5760,0x2103969)]] (by decide +kernel)
private theorem pq504_1 : plan504.DiagAudit 5760 8640 0 :=
  Page.packT101_ok 2880 [
    [(6386,0x800)]] (by decide +kernel)
private theorem pq504_2 : plan504.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    []] (by decide +kernel)
theorem audit504 : plan504.Audit 0 plan504.stop 3627020074027910749885440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq504_0 (Page.DiagAudit.append pq504_1 pq504_2)) (by decide +kernel)

def plan508 : Page := ⟨37000,12145,173922,65,72,44846679,1589,48284,3000,50,12,223,507,2676⟩
private theorem pq508_0 : plan508.DiagAudit 0 5760 5797559267735769423129600 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db0171c8b72edcec78a93b08)],
    [(1600,0xed82bf191c9df08b7aa9),(2880,0x1d88486baa2)],
    [(1805,0xec0eb8cee59ba05),(4320,0x3b0abe55fa05)],
    [(5760,0x70ee)]] (by decide +kernel)
private theorem pq508_1 : plan508.DiagAudit 5760 8640 0 :=
  Page.packT101_ok 2880 [
    [(6386,0x1)]] (by decide +kernel)
private theorem pq508_2 : plan508.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    []] (by decide +kernel)
theorem audit508 : plan508.Audit 0 plan508.stop 5797559267735769423129600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq508_0 (Page.DiagAudit.append pq508_1 pq508_2)) (by decide +kernel)

def plan509 : Page := ⟨37000,12145,186087,73,80,44823479,1589,48284,3000,54,12,128,304,2550⟩
private theorem pq509_0 : plan509.DiagAudit 0 5760 6195600237933220716967680 :=
  Page.packT101_ok 1440 [
    [(1440,0xed8874e32f924e5ff84a77afd)],
    [(1600,0x76c19f8d2e5039b0e893a9a),(2880,0x764886f4847a93)],
    [(1931,0xec0c38bee53f9f0),(4320,0x76252f9f0)],
    [(5760,0x70cf)]] (by decide +kernel)
private theorem pq509_1 : plan509.DiagAudit 5760 8640 0 :=
  Page.packT101_ok 2880 [
    [(6386,0x1)]] (by decide +kernel)
private theorem pq509_2 : plan509.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    []] (by decide +kernel)
theorem audit509 : plan509.Audit 0 plan509.stop 6195600237933220716967680 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq509_0 (Page.DiagAudit.append pq509_1 pq509_2)) (by decide +kernel)

def plan521 : Page := ⟨88021,28892,502500,10,10,36813241,5516,48752,4404,40,48,3521,2890,17605⟩
private theorem pq521_0 : plan521.DiagAudit 0 16000 1659566205126481346774016000 :=
  Page.packT101_ok 16000 [
    [(16000,0x1c1e39d5eb1fbb0)]] (by decide +kernel)
private theorem pq521_1 : plan521.DiagAudit 16000 22622 50161521841575151089622848 :=
  Page.packT101_ok 6622 [
    [(12893,0x7285)]] (by decide +kernel)
theorem audit521 : plan521.Audit 0 plan521.stop 1709727726968056497863638848 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq521_0 pq521_1) (by decide +kernel)

def plan525 : Page := ⟨88021,28892,410000,14,14,36801641,5516,48752,4404,50,48,3521,2890,17605⟩
private theorem pq525_0 : plan525.DiagAudit 0 12000 844692329476804251085632000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c14798fea6bb8a)]] (by decide +kernel)
private theorem pq525_1 : plan525.DiagAudit 12000 22622 170867170889132404403672064 :=
  Page.packT101_ok 10622 [
    [(16893,0x21dfa92)]] (by decide +kernel)
theorem audit525 : plan525.Audit 0 plan525.stop 1015559500365936655489304064 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq525_0 pq525_1) (by decide +kernel)

def plan543 : Page := ⟨88021,28892,413750,65,66,36650841,5516,48752,4404,120,48,1274,2890,6366⟩
private theorem pq543_0 : plan543.DiagAudit 0 16800 1364248953714709908302284800 :=
  Page.packT101_ok 8400 [
    [(8400,0x3807714fca17aa17b25)],
    [(16800,0x1c2939d9)]] (by decide +kernel)
private theorem pq543_1 : plan543.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit543 : plan543.Audit 0 plan543.stop 1364248953714709908302284800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq543_0 pq543_1) (by decide +kernel)

def plan549 : Page := ⟨88021,28892,445385,74,74,36627641,5516,48752,4404,130,48,1204,2890,6019⟩
private theorem pq549_0 : plan549.DiagAudit 0 16800 1504738981410899374282665600 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0181ca97aa0fb1a)],
    [(16800,0x1c2779c2)]] (by decide +kernel)
private theorem pq549_1 : plan549.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit549 : plan549.Audit 0 plan549.stop 1504738981410899374282665600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq549_0 pq549_1) (by decide +kernel)

def plan558 : Page := ⟨75000,24618,494200,1,1,38951316,5516,48752,4404,21,48,3001,2462,15001⟩
private theorem pq558_0 : plan558.DiagAudit 0 12000 528281523598761979453440000 :=
  Page.packT101_ok 12000 [
    [(12000,0x98aeb97bd4)]] (by decide +kernel)
private theorem pq558_1 : plan558.DiagAudit 12000 19275 132050724968573343163373184 :=
  Page.packT101_ok 7275 [
    [(12619,0x2433b8b)]] (by decide +kernel)
theorem audit558 : plan558.Audit 0 plan558.stop 660332248567335322616813184 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq558_0 pq558_1) (by decide +kernel)

def plan564 : Page := ⟨75000,24618,434555,7,7,38933916,5516,48752,4404,34,48,3001,2462,15001⟩
private theorem pq564_0 : plan564.DiagAudit 0 12000 540467765703039283211520000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fba3)]] (by decide +kernel)
private theorem pq564_1 : plan564.DiagAudit 12000 19275 68834663747584177509287424 :=
  Page.packT101_ok 7275 [
    [(12619,0x2057ad3)]] (by decide +kernel)
theorem audit564 : plan564.Audit 0 plan564.stop 609302429450623460720807424 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq564_0 pq564_1) (by decide +kernel)

def plan571 : Page := ⟨75000,24618,349348,14,14,38913616,5516,48752,4404,43,48,3001,2462,15001⟩
private theorem pq571_0 : plan571.DiagAudit 0 12000 539677147604297418397440000 :=
  Page.packT101_ok 12000 [
    [(12000,0x70f4e9cbb81)]] (by decide +kernel)
private theorem pq571_1 : plan571.DiagAudit 12000 19275 29486525276550610489552128 :=
  Page.packT101_ok 7275 [
    [(12619,0x7209)]] (by decide +kernel)
theorem audit571 : plan571.Audit 0 plan571.stop 569163672880848028886992128 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq571_0 pq571_1) (by decide +kernel)

def plan579 : Page := ⟨75000,24618,280473,41,48,38815016,5516,48752,4404,80,48,1369,2462,6841⟩
private theorem pq579_0 : plan579.DiagAudit 0 16800 595996700126192013171575808 :=
  Page.packT101_ok 8400 [
    [(8400,0xec263976e973b3c)],
    [(16219,0x71a2)]] (by decide +kernel)
private theorem pq579_1 : plan579.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit579 : plan579.Audit 0 plan579.stop 595996700126192013171575808 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq579_0 pq579_1) (by decide +kernel)

def plan582 : Page := ⟨75000,24618,339763,61,64,38768616,5516,48752,4404,99,48,1114,2462,5570⟩
private theorem pq582_0 : plan582.DiagAudit 0 16800 754159863454654782875162112 :=
  Page.packT101_ok 8400 [
    [(8400,0xe02dc69f896fb20)],
    [(16219,0x7156)]] (by decide +kernel)
private theorem pq582_1 : plan582.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit582 : plan582.Audit 0 plan582.stop 754159863454654782875162112 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq582_0 pq582_1) (by decide +kernel)

def plan588 : Page := ⟨75000,24618,390969,79,79,38725116,5516,48752,4404,117,48,990,2462,4949⟩
private theorem pq588_0 : plan588.DiagAudit 0 16800 883195023144558144709382400 :=
  Page.packT101_ok 8400 [
    [(8400,0x76091c78f0947b05)],
    [(16219,0x7111)]] (by decide +kernel)
private theorem pq588_1 : plan588.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit588 : plan588.Audit 0 plan588.stop 883195023144558144709382400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq588_0 pq588_1) (by decide +kernel)

def plan592 : Page := ⟨52000,17068,342646,1,1,40828628,5516,48752,4404,15,48,2081,1707,10401⟩
private theorem pq592_0 : plan592.DiagAudit 0 8400 100756697604601568956876800 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c9cfbce)]] (by decide +kernel)
private theorem pq592_1 : plan592.DiagAudit 8400 13364 26274611812291535662824960 :=
  Page.packT101_ok 4964 [
    [(8669,0x737a)]] (by decide +kernel)
theorem audit592 : plan592.Audit 0 plan592.stop 127031309416893104619701760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq592_0 pq592_1) (by decide +kernel)

def plan595 : Page := ⟨52000,17068,310153,4,4,40819928,5516,48752,4404,19,48,2081,1707,10401⟩
private theorem pq595_0 : plan595.DiagAudit 0 8400 99862785385247358025574400 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c953bb6)]] (by decide +kernel)
private theorem pq595_1 : plan595.DiagAudit 8400 13364 19514674278787211394111360 :=
  Page.packT101_ok 4964 [
    [(8669,0xb23)]] (by decide +kernel)
theorem audit595 : plan595.Audit 0 plan595.stop 119377459664034569419685760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq595_0 pq595_1) (by decide +kernel)

def plan600 : Page := ⟨52000,17068,298338,9,9,40805428,5516,48752,4404,24,48,2081,1707,10401⟩
private theorem pq600_0 : plan600.DiagAudit 0 12400 100865977129715160829483008 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3ba0)],
    [(10869,0x7324)]] (by decide +kernel)
private theorem pq600_1 : plan600.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit600 : plan600.Audit 0 plan600.stop 100865977129715160829483008 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq600_0 pq600_1) (by decide +kernel)

def plan608 : Page := ⟨52000,17068,189046,21,24,40761928,5516,48752,4404,38,48,1801,1707,9003⟩
private theorem pq608_0 : plan608.DiagAudit 0 12400 80218046081199456234911232 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c687b57)],
    [(10869,0x7228)]] (by decide +kernel)
private theorem pq608_1 : plan608.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit608 : plan608.Audit 0 plan608.stop 80218046081199456234911232 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq608_0 pq608_1) (by decide +kernel)

def plan614 : Page := ⟨52000,17068,231581,57,64,40645928,5516,48752,4404,67,24,813,1707,4063⟩
private theorem pq614_0 : plan614.DiagAudit 0 12400 116278421365065908267259264 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d823f1a7cb178a2bb1c)],
    [(10869,0x710e)]] (by decide +kernel)
private theorem pq614_1 : plan614.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit614 : plan614.Audit 0 plan614.stop 116278421365065908267259264 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq614_0 pq614_1) (by decide +kernel)

def plan628 : Page := ⟨37000,12145,184956,13,16,45009079,5516,48752,4404,19,12,1481,1215,7401⟩
private theorem pq628_0 : plan628.DiagAudit 0 6200 16329267407708170162041600 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c0bb908e7a3a7febebb8e)]] (by decide +kernel)
private theorem pq628_1 : plan628.DiagAudit 6200 9509 330671716593372391946112 :=
  Page.packT101_ok 3309 [
    [(5946,0x20fb9f2)]] (by decide +kernel)
theorem audit628 : plan628.Audit 0 plan628.stop 16659939124301542553987712 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq628_0 pq628_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
end UnitQuinticGrid2

section UnitQuinticGrid3
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan2 : Page := ⟨88021,28892,530000,3,3,37772196,1124,46438,2910,30,2,307,252,17605⟩
private theorem pq2_0 : plan2.DiagAudit 0 22140 245136714851625243565552960 :=
  Page.packT101_ok 820 [
    [(820,0x3b6db6db6d8924928125025024940924924844921124924a0822504504514184eefbc3)],
    [(1450,0xedb6db6db044844924844924921121108841041108221124a08941208a2514ee3bc0),(1640,0x76db6db6c820822110884420820812492492494092820892824112894514ee3bc0)],
    [(1450,0x76db6db6c5028221044208221040a05025024a04a0504112822504892912ed3bbd),(2460,0x1db6db6db124940a04a05028124844844844221124928209044a0c244a2ed3bbd)],
    [(1450,0x1db6db6db228124a04a04a04928124924224908924925044941208a2894ec7bba),(3280,0x76db6db6c8908924924924221041028140a05028844928861128a2514ec7bba)],
    [(1450,0x76db6db6c8844844924908921121108208208208208928225048944a4eb7bb6),(4100,0x1db6db6db205041044208204a04924224924924941044a08a25128a4eb7bb6)],
    [(1450,0x1db6db6db625028208208208140a04940924924940a2120892904894ea7bb3),(4920,0xedb6db6c112812494092422110820820820884492884824122522ea3bb2)],
    [(1450,0xedb6db6d8924924924924924924844221108224924a24a25144a4e93bae),(5740,0x3b6db6db208844221108128124940924924a05044941209128a4e93bae)],
    [(1450,0x3b6db6db605044221044208828204a04928128144925128a2514e7fbaa),(6560,0xedb6db6c4924a04a01121121108841044221128224a2514514e7fbaa)],
    [(1450,0xedb6db6d8924924a04925024844908908844225041844a28a2e67ba5),(7380,0x76db6db041108840a04a04a04924924a04a08925128a2522e67ba5)],
    [(1450,0x76db6db605044221108221028140928124a05124a2512914e4fb9f),(8200,0x1db6db6d8928121108908844208208208844a08944a28a4e4fb9f)],
    [(1450,0x1db6db6d892492492812492112110822104492512830c94e33b99),(9020,0xedb6db641024928124924924924924924a2494512914e33b99)],
    [(1450,0xedb6db604a08208208140a0492492492494114122522e13b92),(9840,0x3b6db6d9105028208205040a04a04a08224a2514514e13b92)],
    [(1450,0x3b6db6db044224921121108208128140a0894184894df3b8b),(10660,0x1db6db641041121121108841108208924a2824522defb8a)],
    [(1450,0x1db6db6c4924924940924224208208224928a2522dcbb82),(11480,0x76db6db20892112492492422422492504824514dcbb82)],
    [(1450,0x76db6db128140a0502492492422112492894832d9fb78),(12300,0x3b6db6c822492494092492422492510c244a4d9fb78)],
    [(1450,0x3b6db6d8941041028140924844844928944b2d6bb6c),(13120,0x1db6db044860924a04924924240944a28a4d6bb6c)],
    [(1450,0x1db6db625028208204a04844844924a28a4d33b5f),(13940,0x76db6d822492492492492422494120922d2fb5f)],
    [(1450,0xedb6db140a05028124921041108a0914cefb50),(14760,0x3b6db641044844921121044225048a4cebb4f)],
    [(1450,0x3b6db6d892492804490814092822522c9bb3d),(14133,0x1db6db228141028205024a05128a4c9bb3d)],
    [(1450,0x1db6db64104110814090884422894c3bb27),(13313,0xedb6d8a08908921108221128a2c37b27)],
    [(1450,0xedb6db20892112102492112512bc3b0c),(12493,0x76db6c510892484422112514bbfb0b)],
    [(1450,0xedb6db6d912102420420112a27aab),(11673,0x76db624a0820814092894b2bae9)],
    [(1995,0xedb6db6db140204820908a7a51),(10853,0xedb240a21040940a2a6babd)],
    [(2600,0x1db6db6d890864f447f906939d2),(10033,0x1d9144221040a096ba82)],
    [(2600,0x1),(9213,0x38240a0492807a2e)],
    [(8393,0x5860925e79ae)],
    [(7573,0x1420b8c6)]] (by decide +kernel)
private theorem pq2_1 : plan2.DiagAudit 22140 22622 0 :=
  Page.packT101_ok 482 [
    [(6753,0x1)]] (by decide +kernel)
theorem audit2 : plan2.Audit 0 plan2.stop 245136714851625243565552960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq2_0 pq2_1) (by decide +kernel)

def plan7 : Page := ⟨88021,28892,507500,8,8,37757696,1124,46438,2910,40,6,513,421,17605⟩
private theorem pq7_0 : plan7.DiagAudit 0 21320 221607747115128349354998240 :=
  Page.packT101_ok 820 [
    [(820,0xedb6c492110812110c98636e37ba8)],
    [(1450,0x1db6d8224908121109169c6e1fba3),(1640,0x3b6d8224924021128a6a38e1bba2)],
    [(1450,0x3b6db224220924208a4db6e03b9e),(2460,0x76db04492082422516dbae03b9d)],
    [(1450,0x76db20822092102522dc6de7b98),(3280,0xedb628840820a08a69c8de3b97)],
    [(1450,0xedb660a04920924a4d46dc7b92),(4100,0xedb6250248b74092516a38dc3b91)],
    [(1450,0xedb6450210464fa211662ada7b8b),(4920,0x1db6c8920924e8908a49cada3b8a)],
    [(1450,0x3b6d904420420496638d7fb83),(5740,0x76db128005024a4d48d7bb83)],
    [(1450,0x76db12492410822d48d57b7b),(6560,0x76db10859f2420824a2ad53b7b)],
    [(1450,0xedb641040201145c6d27b72),(7380,0xedb6244672492114958d23b71)],
    [(1450,0x1db6c110810492cc8cf7b68),(8200,0x3b6c831f4092424638cefb67)],
    [(1450,0x76d822412092938cbfb5d),(9020,0x76d81af48124229b8cb7b5c)],
    [(1450,0xedb22412092546c7fb50),(9840,0xed801f4490820ccac7bb4f)],
    [(1450,0x1db628120841a8c3bb42),(10660,0x3b62c204928c8c33b41)],
    [(1450,0x3b6c110480926bebb32),(11480,0x76c9108205a8be3b31)],
    [(1450,0x3b6c49049abe8b4b93b20),(12300,0xed984414128b8bb1f)],
    [(1450,0xedb12402434b2fb0b),(13120,0xed8b05171e8a8b27b0a)],
    [(1450,0xedb024953e496abfaf3),(13940,0x3b62510498ab3af2)],
    [(1450,0x1db640126c3a4a3bad7),(14760,0x76c8a0116a2bad5)],
    [(1450,0x76d8820149a3ab6),(14133,0xed91249298fab5)],
    [(1450,0x76d812503828efa90),(13313,0x3b240928dba8e)],
    [(1450,0x1db123e78281ba61),(12493,0x762812803a5f)],
    [(1450,0x1db6023b8f4e5739c6),(11673,0xed0126fba25)],
    [(1995,0xedb04ce30f93c),(10853,0x39905b39de)],
    [(2600,0xedb07f),(10033,0xb440b980)],
    [(2600,0x1),(9213,0x1c1bb900)],
    [(8393,0x83c)]] (by decide +kernel)
private theorem pq7_1 : plan7.DiagAudit 21320 22622 0 :=
  Page.packT101_ok 1302 [
    [(7573,0x1)]] (by decide +kernel)
theorem audit7 : plan7.Audit 0 plan7.stop 221607747115128349354998240 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq7_0 pq7_1) (by decide +kernel)

def plan8 : Page := ⟨88021,28892,505000,9,9,37754796,1124,46438,2910,40,6,556,456,17605⟩
private theorem pq8_0 : plan8.DiagAudit 0 21320 229693550406117810868202820 :=
  Page.packT101_ok 820 [
    [(820,0x76db64112102490814524d46e47bab)],
    [(1450,0xedb6c8221040220a08b3138e2fba6),(1640,0xedb6c1121040bb741048a5148e2bba5)],
    [(1450,0x1db6d8a08204908128a4a36e13ba1),(2460,0x1db6d8a21044d7908144b4a46e0fba0)],
    [(1450,0x3b6db205024904925169b8df7b9b),(3280,0x76db141024a0f24928a4dc6df3b9b)],
    [(1450,0xedb624924840221249c6dd7b95),(4100,0xedb64492492721109169c8dd3b94)],
    [(1450,0x1db6c884420102824d46db3b8e),(4920,0x1db6c82208274102522e38dafb8d)],
    [(1450,0x3b6d8a08108121229c8d8fb86),(5740,0x3b6c492471f24844969c8d8bb86)],
    [(1450,0x76db224204840965c6d63b7e),(6560,0xedb140808124a2dc8d5fb7d)],
    [(1450,0xedb624924108229b8d37b75),(7380,0xedb2084c744140a2d4ad33b74)],
    [(1450,0x1db6c814012422948d03b6a),(8200,0x3b6c8008840a29bacffb6a)],
    [(1450,0x1db6c5024232fd045b8ccbb5f),(9020,0x3b6c41ff44204a0d48cc3b5e)],
    [(1450,0x76db14082482938c8bb52),(9840,0x76d80674812492946c83b52)],
    [(1450,0xedb04482412536c43b44),(10660,0x1db62822102946c3bb43)],
    [(1450,0x1db6481208252abf7b33),(11480,0x76c5124841b6bebb33)],
    [(1450,0x76c5024104b6b9bb21),(12300,0xed8a24828b6b8fb20)],
    [(1450,0x1db22861f450fa38bd24b33b0c),(13120,0x1db128124b6b27b0a)],
    [(1450,0x1db14090096abfaf3),(13940,0x3b661024a6ab3af2)],
    [(1450,0x1db6086b72094a37ad6),(14760,0x76c582114a27ad5)],
    [(1450,0x3b6c10259c9299bab5),(14133,0xed912422987ab3)],
    [(1450,0x76d9098e4028e3a8d),(13313,0x3b340148cfa8b)],
    [(1450,0x3b60400807a5d),(12493,0x7664847efa5a)],
    [(1450,0x3b6c00e9e5479bd),(11673,0xed0126dfa1f)],
    [(1995,0xedb03be2cf92e),(10853,0x3a1058b9d5)],
    [(2600,0xedb06b),(10033,0xe43d7975)],
    [(9213,0x1c1738f0)],
    [(8393,0x826)]] (by decide +kernel)
private theorem pq8_1 : plan8.DiagAudit 21320 22622 0 :=
  Page.packT101_ok 1302 [
    [(7573,0x1)]] (by decide +kernel)
theorem audit8 : plan8.Audit 0 plan8.stop 229693550406117810868202820 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq8_0 pq8_1) (by decide +kernel)

def plan11 : Page := ⟨88021,28892,470000,12,12,37746096,1124,46438,2910,43,6,720,591,17605⟩
private theorem pq11_0 : plan11.DiagAudit 0 20160 230626251666615720717163008 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6db12812492092492524d38e2fba4)],
    [(1600,0x76db625025110e820422514d46dfbb9a),(2880,0xedb6c49409233c924228a4a36df7b9a)],
    [(1600,0x3b6db22810882420832d46dbfb8e),(4320,0x3b6db20891c1c90814186d48dbbb8d)],
    [(1600,0xedb6c504100812494d36d77b80),(5760,0x1db6d8920124844a2db8d73b7f)],
    [(1600,0x3b6db22104020114936d23b6f),(7200,0x76db10a9c92490892db8d1fb6e)],
    [(1600,0xedb6c820482420cc6cbfb5a),(8640,0x3b6d8a08204945b8cbbb5a)],
    [(1600,0x76d8a0812020928c47b41),(10080,0xedb160a04928c8c3fb40)],
    [(1600,0x1db624920124a8bb3b22),(11520,0x3b6c8a2092536ba7b21)],
    [(1600,0x3b6c884413920a4af7afb),(12960,0xedb144204b4aebafa)],
    [(1600,0x1db62412014a0fac9),(14400,0x76c5040329ffac8)],
    [(1600,0x76d9020028e7a89),(14493,0x1db208068d3a86)],
    [(1600,0x3b6240075fa32),(13053,0x76c502743a2f)],
    [(1600,0x76d807ce3a7958),(11613,0xed90d8e51b9b6)],
    [(2600,0x1db00d),(10173,0x1c1e38ff)]] (by decide +kernel)
private theorem pq11_1 : plan11.DiagAudit 20160 22622 0 :=
  Page.packT101_ok 2462 [
    [(8733,0x1)]] (by decide +kernel)
theorem audit11 : plan11.Audit 0 plan11.stop 230626251666615720717163008 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq11_0 pq11_1) (by decide +kernel)

def plan16 : Page := ⟨88021,28892,360000,17,17,37731596,1124,46438,2910,57,12,768,630,17605⟩
private theorem pq16_0 : plan16.DiagAudit 0 17600 140288510372359175008183500 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b6c412004a2edecbfb6b)],
    [(1750,0x76c812002a2d6ec73b5d),(2200,0x3b6205a74533a2e2d0ec67b5c)],
    [(1750,0xed9100809abcec1fb4d),(3300,0x76d907ee804a2b6ec13b4c)],
    [(1750,0x3b620800babc3b3c),(4400,0xedb041e4909a98ebb3b3a)],
    [(1750,0x3b62402fbd1ab57b27),(5500,0x76d89213ab43b25)],
    [(1750,0x3b6c48f2e01aadfb0f),(6600,0xed9220aaac7b0d)],
    [(1750,0x76d8005c396a53af4),(7700,0x1db3049aa3baf1)],
    [(1750,0xed8804d7849b3ad4),(8800,0x3b62808997ad1)],
    [(1750,0x1db100aff48fbaae),(9900,0x76c8128d7aab)],
    [(1750,0x3b6008cf0823a82),(11000,0xed8907fba7e)],
    [(1750,0x3b62323947e727a4e),(12100,0x1d9906fba49)],
    [(1750,0x76c19f8f2e5ffa0f),(13200,0x3b105c7a09)],
    [(1750,0x1db08be4979c3),(14300,0x7624579bc)],
    [(1750,0x3b00ae2df966),(14593,0xec28f95d)],
    [(1750,0xec0af8f0),(13493,0x1c0438e6)],
    [(1750,0x3b056),(12393,0x7048)]] (by decide +kernel)
private theorem pq16_1 : plan16.DiagAudit 17600 22622 0 :=
  Page.packT101_ok 5022 [
    [(11293,0x7000)]] (by decide +kernel)
theorem audit16 : plan16.Audit 0 plan16.stop 140288510372359175008183500 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq16_0 pq16_1) (by decide +kernel)

def plan29 : Page := ⟨88021,28892,392000,57,60,37606896,1124,46438,2910,114,24,634,1333,6878⟩
private theorem pq29_0 : plan29.DiagAudit 0 12600 302219999741419218042969600 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d8004bb97ee743a8b3fb21)],
    [(1800,0x3b60012de61794a73af9),(3600,0x3b6229b900e577a8a43af4)],
    [(1800,0x1db10d7c657257cc774977ac5),(5400,0xed8894e3e79693babf)],
    [(1800,0xed80bce4a7999e837a83),(7200,0x3b00ae1f3807eba7c)],
    [(2123,0x1db01ee26f91ae677a24),(9000,0x1db2063fa23)],
    [(10800,0x7623ff9ab)],
    [(12600,0x1c0cb902)]] (by decide +kernel)
private theorem pq29_1 : plan29.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq29_2 : plan29.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq29_3 : plan29.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit29 : plan29.Audit 0 plan29.stop 302219999741419218042969600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq29_0 pq29_1) (Page.DiagAudit.append pq29_2 pq29_3)) (by decide +kernel)

def plan39 : Page := ⟨88021,28892,450769,76,76,37560496,1124,46438,2910,133,24,587,1430,5932⟩
private theorem pq39_0 : plan39.DiagAudit 0 14400 335412463237333182193236480 :=
  Page.packT101_ok 1440 [
    [(1440,0x76d8000a9f2793a4b17b0f)],
    [(1600,0x76d887ce088706ab82a73aee),(2880,0xed90137c137e61f98a47ae9)],
    [(1600,0xed80185c89f2cdcddf09afac5),(4320,0x3b6081c0e8e4fb9697babf)],
    [(1600,0x3b6005f722fcb9708c7a93),(5760,0xed808ae39f92883a8c)],
    [(1600,0x3b6c15f8b8e46f981e7aba56),(7200,0x1db017e1fb9275ba4d)],
    [(8640,0x3b6015c3ef05eb9ff)],
    [(10080,0x76241b99c)],
    [(11520,0x1c1b791a)],
    [(12960,0x866)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq39_1 : plan39.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq39_2 : plan39.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq39_3 : plan39.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit39 : plan39.Audit 0 plan39.stop 335412463237333182193236480 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq39_0 pq39_1) (Page.DiagAudit.append pq39_2 pq39_3)) (by decide +kernel)

def plan62 : Page := ⟨75000,24618,289704,19,20,39365544,1124,46438,2910,52,12,876,719,15001⟩
private theorem pq62_0 : plan62.DiagAudit 0 13940 58482204000923562493032960 :=
  Page.packT101_ok 820 [
    [(820,0x3b6c4126dc9d4edac6ec53b5b)],
    [(1450,0xed81243b809aafec07b4e),(1640,0x76d8896e3ab82a2a7ebf7b4c)],
    [(1450,0xedb1009bf21a96ebb7b3f),(2460,0xed8863e2ef82628deba3b3d)],
    [(1450,0xed892433965e527aeb5bb2d),(3280,0x1db02be223922270eb43b2b)],
    [(1450,0x3b6446e7273c28af3b1a),(4100,0xed827f243aadbb18)],
    [(1450,0x76c8109e4e97aa83b04),(4920,0x1d8104a2cea67b01)],
    [(1450,0xecc36704f3849ffaeb),(5740,0x1db1447fa89e3ae8)],
    [(1450,0xed8120dcbaf496face),(6560,0x76c41494bacb)],
    [(1450,0x1db0193c9ff28cbaad),(7380,0xecc848a3aa9)],
    [(1450,0x3b1040b981e80fa87),(8200,0xecc72727e3a83)],
    [(1450,0x7602ef943e73ba5b),(9020,0x1d990707a56)],
    [(1450,0x76c1ab8fce643a28),(9840,0x3b1260ba22)],
    [(1450,0x1d80a9e5279ed),(10660,0x7604df9e5)],
    [(1450,0x3b046e3d39a6),(11480,0xe638399d)],
    [(1450,0xec23f951),(12300,0xec1d7946)],
    [(1450,0xec0438e9),(12319,0x3b0dc)],
    [(1450,0x3b069),(11499,0x7059)]] (by decide +kernel)
private theorem pq62_1 : plan62.DiagAudit 13940 17220 0 :=
  Page.packT101_ok 1640 [
    [(10679,0x7000)],
    [(9039,0x1)]] (by decide +kernel)
private theorem pq62_2 : plan62.DiagAudit 17220 19275 0 :=
  Page.packT101_ok 2055 [
    [(7399,0x1)]] (by decide +kernel)
theorem audit62 : plan62.Audit 0 plan62.stop 58482204000923562493032960 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq62_0 (Page.DiagAudit.append pq62_1 pq62_2)) (by decide +kernel)

def plan67 : Page := ⟨75000,24618,280473,41,48,39284344,1124,46438,2910,80,24,607,1090,6841⟩
private theorem pq67_0 : plan67.DiagAudit 0 11480 104028878342611743453178560 :=
  Page.packT101_ok 820 [
    [(820,0x1db038e08672f1c259eb33b39)],
    [(1450,0x1db06ee37794ee70ba39eacbb26),(1640,0x3b03fe2cb928e683a22ea9bb22)],
    [(1450,0xec0557241cccf8a57b11),(2460,0xed80f6e5cf9fcea1fb0c)],
    [(1450,0xed838f1dbcb6749d7afa),(3280,0x1d81e717dca17a997af4)],
    [(1450,0x1d818f169c9d70943ade),(4100,0x3b60ffc85f88ffad8)],
    [(1450,0x1db075e407992e89fabf),(4920,0x76071c667484fab8)],
    [(1450,0x3b02ce30b95ae7e3a9b),(5740,0x1d842f0787a92)],
    [(1450,0xec1e791be70fa71),(6560,0x1d819706a7a67)],
    [(1450,0xec0938d2e617a40),(7380,0x76059fa34)],
    [(1990,0x3b05fe4979f8),(8200,0xe446b9f8)],
    [(9020,0xec2fb9b0)],
    [(9840,0x1c137959)],
    [(10660,0x70ee)],
    [(11480,0x863)]] (by decide +kernel)
private theorem pq67_1 : plan67.DiagAudit 11480 16400 0 :=
  Page.packT101_ok 2460 [
    [(13139,0x1)],
    [(10679,0x1)]] (by decide +kernel)
private theorem pq67_2 : plan67.DiagAudit 16400 18860 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq67_3 : plan67.DiagAudit 18860 19275 0 :=
  Page.packT101_ok 415 [
    []] (by decide +kernel)
theorem audit67 : plan67.Audit 0 plan67.stop 104028878342611743453178560 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq67_0 pq67_1) (Page.DiagAudit.append pq67_2 pq67_3)) (by decide +kernel)

def plan79 : Page := ⟨75000,24618,420070,91,100,48989430,1124,46438,2910,126,24,534,1424,4617⟩
private theorem pq79_0 : plan79.DiagAudit 0 11520 146978237895768377773470720 :=
  Page.packT101_ok 1440 [
    [(1440,0xed8881e09272f1ce772a03ada)],
    [(1600,0x1db20edc677253cc37091faaa),(2880,0xed889be3e7848dfaa4)],
    [(1600,0x3b621a38cae4bf997e80ba6f),(4320,0x1db028e243807b7a67)],
    [(1600,0x1db056e317936e6b3a25),(5760,0xec0339264fa1a)],
    [(7200,0x3b6247f9b8)],
    [(8640,0xec21b937)],
    [(10080,0x7084)],
    [(11520,0x1)]] (by decide +kernel)
private theorem pq79_1 : plan79.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq79_2 : plan79.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq79_3 : plan79.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit79 : plan79.Audit 0 plan79.stop 146978237895768377773470720 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq79_0 pq79_1) (Page.DiagAudit.append pq79_2 pq79_3)) (by decide +kernel)

def plan89 : Page := ⟨52000,17068,296861,10,10,41694251,1124,46438,2910,24,6,525,431,10401⟩
private theorem pq89_0 : plan89.DiagAudit 0 12400 16227227239971314803511520 :=
  Page.packT101_ok 620 [
    [(620,0x3b6c8124bb728aabf3b38edbfb9f)],
    [(1240,0x1db124804956b2aed97b98)],
    [(1200,0x1db204820a8b63b1bed67b90),(1860,0x1db105162e8b8b4bb17ed5fb90)],
    [(1200,0x3b608100a6b0fb0aed33b87),(2480,0x3b12513de8a8af7b06ed2bb87)],
    [(1200,0x76c50201322f7ecfbb7d),(3100,0xed9121052af3ecf3b7c)],
    [(1200,0xed892002eae3ecbbb72),(3720,0x76cc2279d16a33adeecafb71)],
    [(1200,0x1db20080e2cbec6fb65),(4340,0x3b16092aac6ec67b64)],
    [(1200,0x3b624009ab1ec1fb56),(4960,0x766482daabec13b55)],
    [(1200,0x3b2231f902294ebbfb45),(5580,0xec8909a8debb3b44)],
    [(1200,0x764014ce5273eb57b31),(6200,0xed9025a6beb43b30)],
    [(1200,0x76c8116e0a4deadbb1a),(6820,0xec90fde8a44eac7b18)],
    [(1200,0x1db0251798a4baff),(7440,0x762428a33afd)],
    [(1200,0x3b12417849a3adf),(8060,0xec81898badc)],
    [(1200,0x3b1175c9bf28dfab8),(8680,0x1d0048bfab5)],
    [(1200,0x7623a7971e7f3a89),(8389,0x39827cfa85)],
    [(1200,0xec22791ee6d7a4f),(7769,0x7106aba4b)],
    [(1200,0x388b6e573a06),(7149,0xe053ba00)],
    [(1375,0x701ae363991),(6529,0x1435b99f)],
    [(5909,0x1c0bf919)],
    [(5289,0x84c)]] (by decide +kernel)
private theorem pq89_1 : plan89.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit89 : plan89.Audit 0 plan89.stop 16227227239971314803511520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq89_0 pq89_1) (by decide +kernel)

def plan96 : Page := ⟨52000,17068,189046,21,24,41653651,1124,46438,2910,38,6,526,498,9003⟩
private theorem pq96_0 : plan96.DiagAudit 0 9020 9208028175253100686692192 :=
  Page.packT101_ok 820 [
    [(820,0x76db22412012538c73b4f)],
    [(1450,0x76db6402241c82528c03b38),(1640,0x3b6d9044125aabf7b37)],
    [(1450,0x3b6d890402428b83b1e),(2460,0xedb2248412ab73b1c)],
    [(1450,0xedb22080416ae7afe),(3280,0x1db681024a6ad3afc)],
    [(1450,0x1db6c480006a2fad7),(4100,0x76d892426a17ad4)],
    [(1450,0x3b6c4105679294faa7),(4920,0x1db30812933aa5)],
    [(1450,0x76d90a6e0ac72843a6d),(5740,0x1db308a274823a6a)],
    [(1450,0xedb103cf957e6f7a25),(6560,0xed9006cfa21)],
    [(1450,0x3b641d38e4e55b9ca),(7380,0x3b305279c4)],
    [(1450,0x1db60347954),(8200,0x76430394d)],
    [(1450,0x76c0778b7),(8869,0x1c0138ad)]] (by decide +kernel)
private theorem pq96_1 : plan96.DiagAudit 9020 10660 0 :=
  Page.packT101_ok 1640 [
    [(8049,0x3b000)]] (by decide +kernel)
private theorem pq96_2 : plan96.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 2460 [
    [(6409,0x1)]] (by decide +kernel)
private theorem pq96_3 : plan96.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit96 : plan96.Audit 0 plan96.stop 9208028175253100686692192 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq96_0 pq96_1) (Page.DiagAudit.append pq96_2 pq96_3)) (by decide +kernel)

def plan116 : Page := ⟨37000,12145,184956,13,16,45478407,1124,46438,2910,19,3,327,269,7401⟩
private theorem pq116_0 : plan116.DiagAudit 0 8280 2372825390497704911491200 :=
  Page.packT101_ok 460 [
    [(460,0x76db64490822c5d024a4956da7b8c)],
    [(920,0x3b6db124204840949c6d73b82)],
    [(1250,0x76db644840204245bad3bb76),(1380,0x3b6c50410281663ad33b75)],
    [(1250,0xedb625021176e8145b8cf7b69),(1840,0x76d8a24921065c8cefb68)],
    [(1250,0x1db6c51088a740209aacabb59),(2300,0xedb14812422948ca3b59)],
    [(1250,0xedb208820828c6c53b48),(2760,0x3b62892104548c4bb47)],
    [(1250,0x3b6d81437fa2abd1cde928befb33),(3220,0x76d89409253abe7b32)],
    [(1250,0x3b6d9104104b4b7bb1c),(3680,0x1db24100926b6fb1b)],
    [(1250,0xedb12480426af7b00),(4140,0x3b644840b4ae7aff)],
    [(1250,0xedb304925e486a5badf),(4600,0xec504096a4bade)],
    [(1250,0x76d9020049a3ab8),(5060,0x1d98409498fab6)],
    [(1250,0x76d8824bf908cba8a),(5520,0x3b340928b3a87)],
    [(1250,0xed8824d7992e7c7a52),(5980,0xec8827afa4f)],
    [(1250,0x1db2235793be68fa0d),(6166,0x1d90266fa09)],
    [(1250,0xed80d5e5239bd),(5706,0x7144ff9b8)],
    [(1250,0x3b62363959),(5246,0xe6333954)],
    [(1250,0x76c1138d8),(4786,0x20cf8d1)],
    [(4326,0x7018)]] (by decide +kernel)
private theorem pq116_1 : plan116.DiagAudit 8280 9509 0 :=
  Page.packT101_ok 1229 [
    [(3866,0x1)]] (by decide +kernel)
theorem audit116 : plan116.Audit 0 plan116.stop 2372825390497704911491200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq116_0 pq116_1) (by decide +kernel)

def plan122 : Page := ⟨37000,12145,158946,49,56,45362407,1124,46438,2910,45,12,407,760,3244⟩
private theorem pq122_0 : plan122.DiagAudit 0 5740 3185180069566620818824320 :=
  Page.packT101_ok 820 [
    [(820,0x76c066f273cd4f4a3fb02)],
    [(1450,0xed831f1b5ca9f0943ad1),(1640,0xed006903acb)],
    [(1450,0x1db064e3ab973e807a93),(2460,0x1d059f27b7a8b)],
    [(1450,0xec1938fee677a41),(3280,0x72060fa37)],
    [(1487,0x3b061e45b9d2),(4100,0xe43db9c6)],
    [(4920,0x1c0c392a)],
    [(5740,0x83e)]] (by decide +kernel)
private theorem pq122_1 : plan122.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq122_2 : plan122.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq122_3 : plan122.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit122 : plan122.Audit 0 plan122.stop 3185180069566620818824320 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq122_0 pq122_1) (Page.DiagAudit.append pq122_2 pq122_3)) (by decide +kernel)

def plan127 : Page := ⟨37000,12145,207235,91,100,48989430,1124,46438,2910,62,12,220,589,2278⟩
private theorem pq127_0 : plan127.DiagAudit 0 5060 3846202545138054996714720 :=
  Page.packT101_ok 460 [
    [(460,0x1db0032382e3ce4709f3ad8)],
    [(920,0xed81c7039b93fe66b9f8e963aba)],
    [(1250,0x3b609bc54f20fcb3f08c3a97),(1380,0x76c49287ba90)],
    [(1250,0x7621978c8e4b7996e807a70),(1840,0xed0827b7a67)],
    [(1250,0x76c05b880e3b395ae733a42),(2300,0x1d9026d7a38)],
    [(1273,0x1db02ae27b914e637a0b),(2760,0x3b125d3a01)],
    [(1733,0xec053898e4a39c1),(3220,0x7624a39c1)],
    [(3680,0x766337974)],
    [(4140,0xec177916)],
    [(4600,0x70a2)],
    [(5060,0x80a)]] (by decide +kernel)
private theorem pq127_1 : plan127.DiagAudit 5060 5980 0 :=
  Page.packT101_ok 920 [
    [(5980,0x1)]] (by decide +kernel)
private theorem pq127_2 : plan127.DiagAudit 5980 7360 0 :=
  Page.packT101_ok 1380 [
    [(6166,0x1)]] (by decide +kernel)
private theorem pq127_3 : plan127.DiagAudit 7360 9200 0 :=
  Page.packT101_ok 460 [
    [],
    [],
    [],
    []] (by decide +kernel)
private theorem pq127_4 : plan127.DiagAudit 9200 9509 0 :=
  Page.packT101_ok 309 [
    []] (by decide +kernel)
theorem audit127 : plan127.Audit 0 plan127.stop 3846202545138054996714720 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq127_0 pq127_1) (Page.DiagAudit.append pq127_2 (Page.DiagAudit.append pq127_3 pq127_4))) (by decide +kernel)

def plan129 : Page := ⟨88021,28892,555000,2,2,36836441,1124,46614,2847,28,12,834,685,17605⟩
private theorem pq129_0 : plan129.DiagAudit 0 22000 326991478557704278474510440 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b22402a2c0ec43b59ee67bcc)],
    [(1750,0x714400a2b1ec13b50ee4fbc9),(2200,0x3b123c390e2aaebffb4eee4bbc8)],
    [(1750,0x3b1249ff29aa0ebdbb47ee37bc5),(3300,0x3b1434b929a99ebcbb44ee33bc5)],
    [(1750,0xe2800928eeba3b3cee1bbc1),(4400,0x7642c7826287eb8fb39ee17bc1)],
    [(1750,0x7620960e5a7beb63b30edfbbbd),(5500,0x764237825a72eb4bb2dedf7bbd)],
    [(1750,0x1c50e2e42ab1bb23edd7bb9),(6600,0xe819b921a5ceb03b1fedd3bb8)],
    [(1750,0x1d89241c2aacfb14edafbb3),(7700,0x1d81d7043aab3b10edabbb3)],
    [(1750,0x389058ba8a77b03ed83bad),(8800,0xe013d0e1e8228ea5baffed7bbad)],
    [(1750,0x3b104f798a17af0ed4fba6),(9900,0xe40989f3aebed47ba5)],
    [(1750,0x73149c049a7adbed17b9e),(11000,0xe4488983ad5ed0bb9d)],
    [(1750,0x7623979292bac2eccfb94),(12100,0xe6323a28ffabcecc3b93)],
    [(1750,0x1c00089baa5ec7fb89),(13200,0x1d00486ba9eec6fb88)],
    [(1750,0x1d88f4e2a84ec1fb7b),(14300,0x38907bba7bec0bb79)],
    [(1750,0x390b3e125beba7b69),(14593,0x7605a50eb93b68)],
    [(1750,0x711f5ca2aeb13b53),(13493,0xe41a1deaf7b51)],
    [(1750,0x390a5e51f9edea57b35),(12393,0x1c09dcea33b33)],
    [(1750,0xec24f94de83bad6),(11293,0x1c317987e92fb09)],
    [(2600,0x3b0b0e633a75),(10193,0x847c3acd)],
    [(9093,0x10597a6c)],
    [(7993,0x21979b6)]] (by decide +kernel)
private theorem pq129_1 : plan129.DiagAudit 22000 22622 0 :=
  Page.packT101_ok 622 [
    [(6893,0x1)]] (by decide +kernel)
theorem audit129 : plan129.Audit 0 plan129.stop 326991478557704278474510440 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq129_0 pq129_1) (by decide +kernel)

def plan138 : Page := ⟨88021,28892,500000,11,11,36810341,1124,46614,2847,40,12,1211,994,17605⟩
private theorem pq138_0 : plan138.DiagAudit 0 21600 306817895489587733532242592 :=
  Page.packT101_ok 1800 [
    [(1800,0x76c50201292c2ec1fb47ee07bb2)],
    [(1800,0x1db1041377d9aba7b30edc3ba7),(3600,0xed8a179c83f21aab8bb2cedbbba7)],
    [(1800,0x3b6041303ca8b1bb14ed73b9a),(5400,0x3b202ffa2cfd2aafbb0fed6bb9a)],
    [(1800,0x76c48e8e408a73af2ed0fb8a),(7200,0xec43572036a4baeced03b89)],
    [(1800,0xed901ddc829a7ac9ec93b76),(9000,0xec00f944bfa497bac2ec83b75)],
    [(1800,0x3b2121c95ce9a96ebf7b5c),(10800,0xec8941eaa8eebe7b5a)],
    [(1800,0x7642338fce1257eb2fb39),(12600,0x3b12524ceb1bb37)],
    [(1800,0x1cc42f0613a06ea2fb0b),(14400,0x76241f8ea0fb08)],
    [(1800,0x760f1c84f48d3aca),(14493,0x39048a7ac7)],
    [(1800,0xec18390ce6eba6d),(12693,0x398f1e6afa67)],
    [(2295,0xec31399d),(10893,0x143af9d2)],
    [(9093,0x8c3)]] (by decide +kernel)
private theorem pq138_1 : plan138.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit138 : plan138.Audit 0 plan138.stop 306817895489587733532242592 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq138_0 pq138_1) (by decide +kernel)

def plan141 : Page := ⟨88021,28892,410000,14,14,36801641,1124,46614,2847,50,12,1359,1114,17605⟩
private theorem pq141_0 : plan141.DiagAudit 0 19800 199335446548306403622480576 :=
  Page.packT101_ok 1800 [
    [(1800,0x1db12092d9c94eb10ed43b89)],
    [(1800,0x3b6410e1e404aaf0ecdfb77),(3600,0x3b6205e704a4a73aebecd3b76)],
    [(1800,0xed8124bf82a2c9ec63b61),(5400,0x76c032724229b3ac3ec57b60)],
    [(1800,0xed9086e418ce929aebcfb46),(7200,0x76cc045a92ebbfb44)],
    [(1800,0x3b6406cf266faab13b23),(9000,0xed9102258eaffb21)],
    [(1800,0x1db01abc06a2baf7),(10800,0x762428a0faf4)],
    [(1800,0x1db11a1ca474903abc),(12600,0xecc148dfab9)],
    [(1800,0x760323952e77fa6f),(14400,0x3982753a6a)],
    [(1800,0x1d88bce57ba04),(14493,0x3b0a0e53b9fe)],
    [(1800,0xec29f96c),(12693,0x1c243963)],
    [(2295,0x7017),(10893,0x7070)]] (by decide +kernel)
private theorem pq141_1 : plan141.DiagAudit 19800 22622 0 :=
  Page.packT101_ok 2822 [
    [(9093,0x1)]] (by decide +kernel)
theorem audit141 : plan141.Audit 0 plan141.stop 199335446548306403622480576 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq141_0 pq141_1) (by decide +kernel)

def plan154 : Page := ⟨88021,28892,350625,45,48,36703041,1124,46614,2847,101,24,920,1707,7792⟩
private theorem pq154_0 : plan154.DiagAudit 0 15000 291960319823243045408318400 :=
  Page.packT101_ok 2500 [
    [(2100,0x76c82ff042f963e0276eb53b2d),(2500,0x1db0036f937e5a65eb2bb29)],
    [(2100,0x1db1113c75f2a1cdbf6a33af6),(5000,0xed8257165c289ffaf1)],
    [(2100,0x76c13b8c1e4db9aee8abaa8),(7500,0xed814867aa1)],
    [(2100,0x76c217911e68ba38),(10000,0x3b12627a2d)],
    [(12500,0xec2c797d)],
    [(15000,0x852)]] (by decide +kernel)
private theorem pq154_1 : plan154.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq154_2 : plan154.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq154_3 : plan154.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit154 : plan154.Audit 0 plan154.stop 291960319823243045408318400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq154_0 pq154_1) (Page.DiagAudit.append pq154_2 pq154_3)) (by decide +kernel)

def plan160 : Page := ⟨88021,28892,421250,67,68,36645041,1124,46614,2847,123,24,817,1875,6288⟩
private theorem pq160_0 : plan160.DiagAudit 0 12600 351295925597767752931641600 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d8000a97339c26b4fb1f)],
    [(1800,0xed8915dc14de67f84a83af6),(3600,0x1db10f9c122e5df96a53af2)],
    [(1800,0x1db112dc76f28fcd1f0987ac2),(5400,0x76c1738b8e45b9494babc)],
    [(1800,0x3b601df8dae4ff9a7e84ba80),(7200,0x1db033e273827ffa78)],
    [(9000,0x3b60273913e64fa1d)],
    [(10800,0x76240b9a3)],
    [(12600,0x1c0cb8f6)]] (by decide +kernel)
private theorem pq160_1 : plan160.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq160_2 : plan160.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq160_3 : plan160.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit160 : plan160.Audit 0 plan160.stop 351295925597767752931641600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq160_0 pq160_1) (Page.DiagAudit.append pq160_2 pq160_3)) (by decide +kernel)

def plan162 : Page := ⟨88021,28892,436250,71,71,36636341,1124,46614,2847,127,24,798,1875,6145⟩
private theorem pq162_0 : plan162.DiagAudit 0 12600 361900257113059479070293600 :=
  Page.packT101_ok 1800 [
    [(1800,0x76d8804438341c16b43b1b)],
    [(1800,0x1db10081f2a3c04a77af1),(3600,0xed8084e353926e5eba8a47aec)],
    [(1800,0xedb048e0797293cd1f297babd),(5400,0x3b6018f8bde4678893fab6)],
    [(1800,0x76c00dde4ff9a5e83ba79),(7200,0x1db039e27f907eba71)],
    [(9000,0x1db023e25b90be637a15)],
    [(10800,0x7643f3999)],
    [(12600,0x20ab8ea)]] (by decide +kernel)
private theorem pq162_1 : plan162.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq162_2 : plan162.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq162_3 : plan162.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit162 : plan162.Audit 0 plan162.stop 361900257113059479070293600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq162_0 pq162_1) (Page.DiagAudit.append pq162_2 pq162_3)) (by decide +kernel)

def plan164 : Page := ⟨88021,28892,442692,73,73,36630541,1124,46614,2847,129,24,760,1807,6065⟩
private theorem pq164_0 : plan164.DiagAudit 0 12600 371893239328370037503493600 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b604022dcae727bb96b43b1a)],
    [(1800,0x1db000847069784a77af0),(3600,0x1db0117c12be5f7a8a47aeb)],
    [(1800,0xedb04fe07bf29bcd2f0977abb),(5400,0x76c00c2e4738493bab5)],
    [(1800,0x3b602078e0e50b9a6e837a77),(7200,0x1db03ee28f827eba6f)],
    [(9000,0x1db023e257909e637a13)],
    [(10800,0x7623eb996)],
    [(12600,0x209f8e5)]] (by decide +kernel)
private theorem pq164_1 : plan164.DiagAudit 12600 18000 0 :=
  Page.packT101_ok 5400 [
    [(16293,0x1)]] (by decide +kernel)
private theorem pq164_2 : plan164.DiagAudit 18000 21600 0 :=
  Page.packT101_ok 1800 [
    [],
    []] (by decide +kernel)
private theorem pq164_3 : plan164.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit164 : plan164.Audit 0 plan164.stop 371893239328370037503493600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq164_0 pq164_1) (Page.DiagAudit.append pq164_2 pq164_3)) (by decide +kernel)

def plan171 : Page := ⟨88021,28892,461538,80,80,36610241,1124,46614,2847,138,24,627,1566,5770⟩
private theorem pq171_0 : plan171.DiagAudit 0 14400 361508347219972679602352640 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b6c40048b807c3a4b23b0f)],
    [(1600,0x76c081b9c91f06df92a7faed),(2880,0x76c8357165c148e6579aa53ae8)],
    [(1600,0xedb03fe0125e0e3749bfac4),(4320,0x1db20b5c0fae53386987abf)],
    [(1600,0x1db00347926e5fb9d8e8d3a93),(5760,0xed809ee3df9288fa8b)],
    [(1600,0x76c00c9e49f989e7bba55),(7200,0x1db02de23f92767a4c)],
    [(8640,0x3b602bc41f05f79fe)],
    [(10080,0x3b6442799a)],
    [(11520,0x1c1bf917)],
    [(12960,0x860)],
    [(14400,0x1)]] (by decide +kernel)
private theorem pq171_1 : plan171.DiagAudit 14400 18720 0 :=
  Page.packT101_ok 4320 [
    [(14493,0x1)]] (by decide +kernel)
private theorem pq171_2 : plan171.DiagAudit 18720 21600 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq171_3 : plan171.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    []] (by decide +kernel)
theorem audit171 : plan171.Audit 0 plan171.stop 361508347219972679602352640 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq171_0 pq171_1) (Page.DiagAudit.append pq171_2 pq171_3)) (by decide +kernel)

def plan197 : Page := ⟨75000,24618,334011,57,60,38780216,1124,46614,2847,97,24,814,1708,5860⟩
private theorem pq197_0 : plan197.DiagAudit 0 10800 144582989802129915379920000 :=
  Page.packT101_ok 1800 [
    [(1800,0x3b10e7c12de0f7faae7b1b)],
    [(1800,0x76c062725bccc749e7aea),(3600,0x1d8089e3df8a9abae4)],
    [(1800,0xed80b5e4b39a8e89faa9),(5400,0x76c1c39284faa1)],
    [(1800,0x3b018e28792ce6f3a51),(7200,0x3b10687a46)],
    [(9000,0x7624139c7)],
    [(10800,0x1c06f90d)]] (by decide +kernel)
private theorem pq197_1 : plan197.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq197_2 : plan197.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq197_3 : plan197.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit197 : plan197.Audit 0 plan197.stop 144582989802129915379920000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq197_0 pq197_1) (Page.DiagAudit.append pq197_2 pq197_3)) (by decide +kernel)

def plan200 : Page := ⟨75000,24618,365325,69,72,38745416,1124,46614,2847,107,24,637,1482,5295⟩
private theorem pq200_0 : plan200.DiagAudit 0 11520 157702178395902963925601280 :=
  Page.packT101_ok 1440 [
    [(1440,0xec48a8e3ef951e6a794aefb16)],
    [(1600,0x3b60297901e57f82a27aee),(2880,0x7621c78d1e4cf989efae9)],
    [(1600,0x3b6028b908e5c79dde933abd),(4320,0x1db067e34fa28ebab6)],
    [(1600,0x76c0b789ee447987e807a7f),(5760,0x3b60b7d160e7aba76)],
    [(2066,0x76c20f908e647a23),(7200,0x1d90e9e617a23)],
    [(8640,0x7624079b6)],
    [(10080,0x1c12f921)],
    [(11520,0x846)]] (by decide +kernel)
private theorem pq200_1 : plan200.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq200_2 : plan200.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq200_3 : plan200.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit200 : plan200.Audit 0 plan200.stop 157702178395902963925601280 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq200_0 pq200_1) (Page.DiagAudit.append pq200_2 pq200_3)) (by decide +kernel)

def plan212 : Page := ⟨52000,17068,307199,5,5,40817028,1124,46614,2847,21,6,814,667,10401⟩
private theorem pq212_0 : plan212.DiagAudit 0 13200 18001757228642654485840800 :=
  Page.packT101_ok 1100 [
    [(1100,0xed90442f9213abe7b3aeddbba8)],
    [(1750,0x3b62800838b7bb25ed9bb9e),(2200,0x766490538b67b22ed93b9e)],
    [(1750,0x76c880118affb0ced4fb92),(3300,0xec890838ae7b08ed4bb91)],
    [(1750,0xed900416a6baeeecf7b83),(4400,0x1d912428a53aeaecefb82)],
    [(1750,0x1d89056ba29bbacaec87b70),(5500,0xe48112ac5ec7fb70)],
    [(1750,0x7604172ea29eebffb59),(6600,0x1c8926a98ebf3b58)],
    [(1750,0x1d8801267eb53b3a),(7700,0x39822260eb43b39)],
    [(1750,0x1d90b9e4bf9aa6fb11),(8800,0x7304a17ea5bb0f)],
    [(1750,0x7216dc9e7293bad8),(8269,0x301691fad5)],
    [(1750,0xe0293941e783a82),(7169,0x700757a7e)],
    [(6069,0xe247b9ed)],
    [(2600,0x887),(4969,0x8c1)]] (by decide +kernel)
private theorem pq212_1 : plan212.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    [(3869,0x1)]] (by decide +kernel)
theorem audit212 : plan212.Audit 0 plan212.stop 18001757228642654485840800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq212_0 pq212_1) (by decide +kernel)

def plan221 : Page := ⟨52000,17068,224492,15,16,40785128,1124,46614,2847,31,12,862,707,10401⟩
private theorem pq221_0 : plan221.DiagAudit 0 11480 12478699813641356735160576 :=
  Page.packT101_ok 820 [
    [(820,0x76229391be628cec17b72)],
    [(1450,0x760cbc71f2c7da69ebafb62),(1640,0x1da0bae6a5ceb93b60)],
    [(1450,0xec4527257ca40eb33b4e),(2460,0x7621a32eb17b4c)],
    [(1450,0xec1738ece5fba12eaa7b38),(3280,0xe61202ea83b35)],
    [(1450,0x388a4e4ff9deea03b1c),(4100,0xec01cae9d7b19)],
    [(1450,0xec07c7493fafc),(4920,0x398890faf8)],
    [(1450,0x1d8527085fad4),(5740,0x704823acf)],
    [(1450,0x1c0ff907e74faa3),(6560,0x74070ba9d)],
    [(1450,0x3b0a3e60ba68),(7380,0x707ce5b7a60)],
    [(1450,0x7025e47ba1d),(8200,0x1c413a13)],
    [(1450,0x1c2839bd),(8869,0x1c1ff9b1)],
    [(1450,0x3b143),(8049,0x7133)],
    [(1450,0x709e),(7229,0x888)],
    [(6409,0x800)]] (by decide +kernel)
private theorem pq221_1 : plan221.DiagAudit 11480 13364 0 :=
  Page.packT101_ok 1884 [
    [(5589,0x1)]] (by decide +kernel)
theorem audit221 : plan221.Audit 0 plan221.stop 12478699813641356735160576 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq221_0 pq221_1) (by decide +kernel)

def plan233 : Page := ⟨52000,17068,261528,73,76,40611128,1124,46614,2847,76,12,434,1034,3583⟩
private theorem pq233_0 : plan233.DiagAudit 0 7700 24417546357074312015376000 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db6240250397ee416b23b09)],
    [(1750,0x76d810094f06d792a47adb),(2200,0x3b6007c20496a1fad7)],
    [(1750,0xedb00086f2b5cd4f0937aa1),(3300,0x1db14414903a9b)],
    [(1750,0x1db6024b8e8e50399ae7dba54),(4400,0x76c812797a4d)],
    [(2568,0x76c04f905b79e5),(5500,0x3a105b79e5)],
    [(6600,0x76432b957)],
    [(7700,0x7087)]] (by decide +kernel)
private theorem pq233_1 : plan233.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq233_2 : plan233.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq233_3 : plan233.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit233 : plan233.Audit 0 plan233.stop 24417546357074312015376000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq233_0 pq233_1) (Page.DiagAudit.append pq233_2 pq233_3)) (by decide +kernel)

def plan237 : Page := ⟨52000,17068,291249,91,100,48989430,1124,46614,2847,87,12,462,1227,3201⟩
private theorem pq237_0 : plan237.DiagAudit 0 7200 26326200522169230224682240 :=
  Page.packT101_ok 1440 [
    [(1440,0x1db6c08a9e415be082a63ad9)],
    [(1600,0xedb02070f05af80917a90),(2880,0x76c007a40148e7a8b)],
    [(1600,0x3b6c447704bb980e757a2c),(4320,0x3b6c892713a24)],
    [(5760,0x1db3047f993)],
    [(7200,0x1c0878b4)]] (by decide +kernel)
private theorem pq237_1 : plan237.DiagAudit 7200 11520 0 :=
  Page.packT101_ok 4320 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq237_2 : plan237.DiagAudit 11520 12960 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq237_3 : plan237.DiagAudit 12960 13364 0 :=
  Page.packT101_ok 404 [
    []] (by decide +kernel)
theorem audit237 : plan237.Audit 0 plan237.stop 26326200522169230224682240 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq237_0 pq237_1) (Page.DiagAudit.append pq237_2 pq237_3)) (by decide +kernel)

def plan238 : Page := ⟨37000,12145,243805,1,2,45049679,1124,46614,2847,11,3,571,469,7401⟩
private theorem pq238_0 : plan238.DiagAudit 0 9020 4037808778586307996955800 :=
  Page.packT101_ok 820 [
    [(820,0x1d9124204848c96b7dee93bc4)],
    [(1640,0x1db128040865cad07b70ee6bbbe)],
    [(1450,0x3b624904848d8cb7b61ee3fbb6),(2460,0x3b14502114a2f2ecafb5fee3bbb6)],
    [(1450,0x76c5024125a5b1eb4dee07bad),(3280,0x1d8940845bac4bb4cee03bad)],
    [(1450,0x1d8924108b8bdfb36edbfba1),(4100,0x3b3088253abd3b34edbbba1)],
    [(1450,0x76c8900956b18ed67b92),(4920,0xe2892128b3bb16ed63b92)],
    [(1450,0x1d8a00832af2ecf3b7e),(5740,0x39224152aeeecebb7d)],
    [(1450,0x1db1240f926abeec4fb62),(6406,0xe6412e2b9ec47b61)],
    [(1450,0x760872f01a76eb6bb38),(5586,0x3892226feb5bb37)],
    [(1450,0x3b02477969ffaf4),(4766,0x1648a9e7af2)],
    [(3946,0x3912ce72ba6a)]] (by decide +kernel)
private theorem pq238_1 : plan238.DiagAudit 9020 9509 74965592584584150912 :=
  Page.packT101_ok 489 [
    [(3126,0x8d2)]] (by decide +kernel)
theorem audit238 : plan238.Audit 0 plan238.stop 4037883744178892581106712 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq238_0 pq238_1) (by decide +kernel)

def plan239 : Page := ⟨37000,12145,222788,3,4,45043879,1124,46614,2847,13,6,492,403,7401⟩
private theorem pq239_0 : plan239.DiagAudit 0 9300 3425934651464260040306880 :=
  Page.packT101_ok 620 [
    [(620,0x1d988be418a77b05ed8fbb0)],
    [(1240,0x3b204db96a13af2ed5bba9)],
    [(1200,0x7020bff89a7adced23ba1),(1860,0xe6808983ad7ed17ba1)],
    [(1200,0x7620aaf2927ac4ecdfb98),(2480,0x1cc06903abeecd3b98)],
    [(1200,0xe04937089baa8ec8fb8d),(3100,0x1cd0286faa1ec83b8d)],
    [(1200,0x7603c3976e7fba88ec33b81),(3720,0x39027cba80ec27b7f)],
    [(1200,0x388b3e1a62ebc7b71),(4340,0xe22259ebb7b70)],
    [(1200,0x70207da37eb47b5e),(4960,0xe2522ceb33b5d)],
    [(1200,0x398bae573a02eaabb46),(5580,0xe139d1f6ea8fb44)],
    [(1200,0x7060e4439c3e9e7b28),(6200,0x281b4e9c7b26)],
    [(1200,0x3858f68efb00),(5946,0x70a8c7afd)],
    [(1200,0x1c0e3910e7b3acb),(5326,0xb477fac6)],
    [(1250,0x707fe5e7a7a),(4706,0x125afa76)],
    [(4086,0x1c2d39f6)],
    [(3466,0x8fb)]] (by decide +kernel)
private theorem pq239_1 : plan239.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    [(2846,0x1)]] (by decide +kernel)
theorem audit239 : plan239.Audit 0 plan239.stop 3425934651464260040306880 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq239_0 pq239_1) (by decide +kernel)

def plan246 : Page := ⟨37000,12145,134513,21,24,44985879,1124,46614,2847,27,6,645,611,6406⟩
private theorem pq246_0 : plan246.DiagAudit 0 6600 1953496909073872825119600 :=
  Page.packT101_ok 1100 [
    [(1100,0x1db220837204abcbb3f)],
    [(1750,0x76c40277c26acbb0e),(2200,0x3b2242aab3b0c)],
    [(1750,0xed80ade0c0f6973ac9),(3300,0xe648694fac6)],
    [(1750,0x3b60393962e78fa67),(4400,0x398075fa62)],
    [(1750,0x1db09ae4d79d4),(5500,0xe048f9cd)],
    [(1750,0xec0878ec),(6600,0x20078df)]] (by decide +kernel)
private theorem pq246_1 : plan246.DiagAudit 6600 9509 0 :=
  Page.packT101_ok 2909 [
    [(5546,0x7000)]] (by decide +kernel)
theorem audit246 : plan246.Audit 0 plan246.stop 1953496909073872825119600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq246_0 pq246_1) (by decide +kernel)

def plan247 : Page := ⟨37000,12145,134513,25,32,44962679,1124,46614,2847,30,12,472,532,5381⟩
private theorem pq247_0 : plan247.DiagAudit 0 5980 2302016481118615109078400 :=
  Page.packT101_ok 460 [
    [(460,0xec1d7900e63fa21ead7b42)],
    [(920,0xec0e78cce58b9fbea63b2f)],
    [(1250,0x76127c98789dbb18),(1380,0xec49b5e99fb13)],
    [(1250,0x760a5c7c72943aff),(1840,0x1cc182e903af9)],
    [(1250,0xe011c5cf089bae1),(2300,0x1d83ffa84fada)],
    [(1250,0xec1c7930e7d7abe),(2760,0x71277fab7)],
    [(1250,0x1c07b8ebe6f7a96),(3220,0x70bce68fa8d)],
    [(1250,0x3b09be5f3a66),(3680,0x7063e57ba5b)],
    [(1250,0x703ce4c3a2d),(4140,0x1c437a20)],
    [(1250,0xec3579e8),(4600,0x1c2af9d9)],
    [(1250,0x1c19f995),(5060,0x20cb982)],
    [(1250,0x3b12e),(5520,0x7115)],
    [(1390,0x7093),(5980,0x889)]] (by decide +kernel)
private theorem pq247_1 : plan247.DiagAudit 5980 7820 0 :=
  Page.packT101_ok 920 [
    [(6166,0x800)],
    [(5246,0x1)]] (by decide +kernel)
private theorem pq247_2 : plan247.DiagAudit 7820 9200 0 :=
  Page.packT101_ok 1380 [
    [(4326,0x1)]] (by decide +kernel)
private theorem pq247_3 : plan247.DiagAudit 9200 9509 0 :=
  Page.packT101_ok 309 [
    []] (by decide +kernel)
theorem audit247 : plan247.Audit 0 plan247.stop 2302016481118615109078400 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq247_0 pq247_1) (Page.DiagAudit.append pq247_2 pq247_3)) (by decide +kernel)

def plan249 : Page := ⟨37000,12145,138367,41,48,44916279,1124,46614,2847,40,12,507,914,3375⟩
private theorem pq249_0 : plan249.DiagAudit 0 5740 2920872051018667424579040 :=
  Page.packT101_ok 820 [
    [(820,0xec45bf257cd1f8a6fb15)],
    [(1450,0x3b0197ca6f2977ae7),(1640,0x1d888937ae1)],
    [(1450,0x3b053e393977e843aac),(2460,0x3b027f3aa5)],
    [(1450,0xec17b903e6bba5f),(3280,0x720653a55)],
    [(1450,0x3b06be4bb9f8),(4100,0xe442f9ea)],
    [(4920,0x1c12b955)],
    [(5740,0x7075)]] (by decide +kernel)
private theorem pq249_1 : plan249.DiagAudit 5740 8200 0 :=
  Page.packT101_ok 2460 [
    [(6406,0x1)]] (by decide +kernel)
private theorem pq249_2 : plan249.DiagAudit 8200 9020 0 :=
  Page.packT101_ok 820 [
    []] (by decide +kernel)
private theorem pq249_3 : plan249.DiagAudit 9020 9509 0 :=
  Page.packT101_ok 489 [
    []] (by decide +kernel)
theorem audit249 : plan249.Audit 0 plan249.stop 2920872051018667424579040 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq249_0 pq249_1) (Page.DiagAudit.append pq249_2 pq249_3)) (by decide +kernel)

def plan255 : Page := ⟨37000,12145,207235,91,100,48989430,1124,46614,2847,62,12,303,807,2278⟩
private theorem pq255_0 : plan255.DiagAudit 0 5580 4161543126559534306513920 :=
  Page.packT101_ok 620 [
    [(620,0x76c43cf195c8ef2e5ce4f29f7ad8)],
    [(1200,0x1db10f7c69f25bcc57092faae),(1240,0x1db025e4168efaa7)],
    [(1200,0x3b601f78dee5079a7e843a7d),(1860,0xed0047f7a74)],
    [(1200,0xed807fe3ab958e72ba40),(2480,0x1d9806cba36)],
    [(1403,0x76c1bb8e8e59b9e9),(3100,0x1da0c7e55f9e9)],
    [(3720,0x76439b989)],
    [(4340,0x1c14b90d)],
    [(4960,0x7066)],
    [(5580,0x1)]] (by decide +kernel)
private theorem pq255_1 : plan255.DiagAudit 5580 7440 0 :=
  Page.packT101_ok 1860 [
    [(6566,0x1)]] (by decide +kernel)
private theorem pq255_2 : plan255.DiagAudit 7440 9300 0 :=
  Page.packT101_ok 620 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq255_3 : plan255.DiagAudit 9300 9509 0 :=
  Page.packT101_ok 209 [
    []] (by decide +kernel)
theorem audit255 : plan255.Audit 0 plan255.stop 4161543126559534306513920 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq255_0 pq255_1) (Page.DiagAudit.append pq255_2 pq255_3)) (by decide +kernel)

def plan256 : Page := ⟨88021,28892,580000,1,1,36839341,1124,48254,2760,25,12,1823,1495,17605⟩
private theorem pq256_0 : plan256.DiagAudit 0 22500 414607296218822269695013800 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b22012aad3ec8bb6aee9fbd6),(2500,0x389191c92eacdec7bb68ee9bbd5)],
    [(2100,0x3b223df9262b2ec23b57ee6fbd0),(5000,0x7210bc82aaacec13b55ee6bbd0)],
    [(2100,0xec8005a8beba7b40ee37bc9),(7500,0x7033e87b745a82eb8fb3dee33bc8)],
    [(2100,0x1d880125aeb07b23edebbbf),(10000,0x3904124feaebb1fede3bbf)],
    [(2100,0x76000aa37afbed83bb2),(12500,0xe4498a0faf6ed7bbb2)],
    [(2100,0x7119fca57491bac4ecefb9f),(15000,0x1c8848e7abdece3b9e)],
    [(2100,0x1c861f2a1ea73ec0bb80),(13893,0x710737a67ebf3b7e)],
    [(2100,0x3b092e4f79ecea7bb43),(11393,0x1c09d7ea4fb43)],
    [(8893,0x1068baaa)]] (by decide +kernel)
private theorem pq256_1 : plan256.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    [(6393,0x1)]] (by decide +kernel)
theorem audit256 : plan256.Audit 0 plan256.stop 414607296218822269695013800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq256_0 pq256_1) (by decide +kernel)

def plan257 : Page := ⟨88021,28892,555000,2,2,36836441,1124,48254,2760,28,12,1926,1580,17605⟩
private theorem pq257_0 : plan257.DiagAudit 0 22500 370245255135808265674641600 :=
  Page.packT101_ok 2500 [
    [(2100,0x3b2040462c0ec43b5aee67bcc),(2500,0x39216fc146abaec33b57ee63bcb)],
    [(2100,0x3b1089cf09a9cebcfb44ee2fbc4),(5000,0x720dbc829a94ebbbb41ee2bbc4)],
    [(2100,0xec4805270eb3fb29edebbbb),(7500,0xe027d102267eb27b26ede3bba)],
    [(2100,0x1d90207c8aa8bb07ed8fbae),(10000,0x7320aaa6bb02ed87bae)],
    [(2100,0xe200499fad9ed0fb9d),(12500,0xe4816977ad3ed07b9c)],
    [(2100,0x1c491ae6a9aec5fb84),(15000,0x1c87ef482fa92ec4fb83)],
    [(2100,0x1d842f22dca3eeb4fb5c),(13893,0x721efe231eb33b5a)],
    [(2100,0x7045e3d79a8e97bb0e),(11393,0x18343990e94bb0e)],
    [(8893,0x832e50ba54)]] (by decide +kernel)
private theorem pq257_1 : plan257.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    [(6393,0x1)]] (by decide +kernel)
theorem audit257 : plan257.Audit 0 plan257.stop 370245255135808265674641600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq257_0 pq257_1) (by decide +kernel)

def plan262 : Page := ⟨88021,28892,510000,7,7,36821941,1124,48254,2760,40,24,1926,1580,17605⟩
private theorem pq262_0 : plan262.DiagAudit 0 21600 301499889692020902695693952 :=
  Page.packT101_ok 1440 [
    [(1440,0xe036396de813a9decbfba7)],
    [(1600,0x1c8547078ba82ec77b9f),(2880,0xec23b92de73ba76ec63b9e)],
    [(1600,0x3839f22de263ec23b95),(4320,0x701fbea56ec0bb94)],
    [(1600,0x701c7d241ebc7b8a),(5760,0x7118fda32ebabb88)],
    [(1600,0xe155ca1beb5bb7d),(7200,0xe115ca0aeb3bb7b)],
    [(1600,0x7069e4ab9efeadbb6d),(8640,0xe089c1dceab7b6a)],
    [(1600,0x701ee3b39bdea4bb5a),(10080,0x1c3279a7ea1fb57)],
    [(1600,0x1c297983e99fb42),(11520,0x1c1ef969e96bb3f)],
    [(1600,0x3827f88d3b26),(12960,0x207b920e897b21)],
    [(1600,0x70ede7dbb02),(14400,0xe878fafc)],
    [(1600,0x7088e6a7ad3),(14493,0x1264bacc)],
    [(1600,0x805e523a94),(13053,0x1c4a7a8b)],
    [(1600,0x1c223a05),(11613,0x226ba30)],
    [(2600,0x712c),(10173,0x71a7)],
    [(8733,0x8b9)]] (by decide +kernel)
private theorem pq262_1 : plan262.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit262 : plan262.Audit 0 plan262.stop 301499889692020902695693952 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq262_0 pq262_1) (by decide +kernel)

def plan266 : Page := ⟨88021,28892,500000,11,11,36810341,1124,48254,2760,40,24,1823,1495,17605⟩
private theorem pq266_0 : plan266.DiagAudit 0 21600 357518620940696563420885536 :=
  Page.packT101_ok 1800 [
    [(1800,0x72135c90f28e3ac5ed23bb3)],
    [(1800,0xe038f975e82baa1ecc7ba8),(3600,0x702de30b959e7d3a94ecb3ba7)],
    [(1800,0x1d84df26fea78ec5bb9b),(5400,0x1c1d7917e6f3a69ec3fb9a)],
    [(1800,0x3823f1dfd247ebd3b8b),(7200,0x1c06b8c9e5efa36ebb3b89)],
    [(1800,0x3b09ae54ba0eeb33b77),(9000,0xe0dbd1f9eb0bb75)],
    [(1800,0x7034e3f79c9ea6bb5d),(10800,0x1c34f9afea3bb5a)],
    [(1800,0x1c257975e973b3c),(12600,0x38956e933b37)],
    [(1800,0x204790ce833b0e),(14400,0xea7e3b08)],
    [(1800,0x7083e693acf),(14493,0x1262bac7)],
    [(1800,0x1c45ba73),(12693,0x1c3c7a67)],
    [(2295,0x20679b5),(10893,0x200f9d2)],
    [(9093,0x8c3)]] (by decide +kernel)
private theorem pq266_1 : plan266.DiagAudit 21600 22622 0 :=
  Page.packT101_ok 1022 [
    [(7293,0x1)]] (by decide +kernel)
theorem audit266 : plan266.Audit 0 plan266.stop 357518620940696563420885536 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq266_0 pq266_1) (by decide +kernel)

def plan302 : Page := ⟨75000,24618,494200,1,1,38951316,1124,48254,2760,21,12,1597,1311,15001⟩
private theorem pq302_0 : plan302.DiagAudit 0 18000 178062770151030793674182400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1c802228bebbbb4aee67bd4)],
    [(1800,0xec812ce526beb57b38ee3bbcf),(3600,0x1c0ff821a62eb3fb35ee33bcf)],
    [(1800,0x39000a46eadfb22ee03bc9),(5400,0x3b001a3ceac3b1eedffbc9)],
    [(1800,0xe0018a4fb08edc3bc2),(7200,0x7104a0eea2fb03edbbbc1)],
    [(1800,0x706ae0b3789a3ae7ed6fbb8),(9000,0xe632fa6977ae1ed67bb7)],
    [(1800,0x73127c8df28c7abded03bab),(10800,0x3894893ab5ecf7baa)],
    [(1800,0xe42f3952e7afa86ec6fb99),(12600,0x384c7476ba7bec5bb98)],
    [(1800,0x381d71c5ca39eb9bb7e),(12019,0xc17dda2aeb7fb7d)],
    [(1800,0x703de4039c7ea4bb52),(10219,0x2c1b0ea1fb4f)],
    [(2600,0x70cbe70facb),(8419,0x1679baf2)]] (by decide +kernel)
private theorem pq302_1 : plan302.DiagAudit 18000 19275 56880275514560794022400 :=
  Page.packT101_ok 1275 [
    [(6619,0x20eb9e0)]] (by decide +kernel)
theorem audit302 : plan302.Audit 0 plan302.stop 178119650426545354468204800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq302_0 pq302_1) (by decide +kernel)

def plan305 : Page := ⟨75000,24618,447336,4,4,38942616,1124,48254,2760,27,10,1509,1239,15001⟩
private theorem pq305_0 : plan305.DiagAudit 0 17500 146708135164773328276384000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d89209b5ed2aaebebb44ee1bbbc),(2500,0x76280462a3ebd7b41ee17bbc)],
    [(2100,0x3b22096ce8a77eb43b24edc3baf),(5000,0xecc12526eeb2bb20edbbbaf)],
    [(2100,0x1d89225c18a6bafaed4fb9e),(7500,0x73081aa4baf5ed47b9e)],
    [(2100,0x3b0242b8294fac2ecabb86),(10000,0x7263bf96927abbec9fb85)],
    [(2100,0xec07c72e9e272ebbfb61),(12500,0x1c115fe78fa69ebabb60)],
    [(2100,0x380d0e5939faea4bb24),(12119,0x1609ebea2bb22)],
    [(2100,0x1c1c792ce7afaae),(9619,0x90773aa9)]] (by decide +kernel)
private theorem pq305_1 : plan305.DiagAudit 17500 19275 54252945263016451136000 :=
  Page.packT101_ok 1775 [
    [(7119,0x2047957)]] (by decide +kernel)
theorem audit305 : plan305.Audit 0 plan305.stop 146762388110036344727520000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq305_0 pq305_1) (by decide +kernel)

def plan317 : Page := ⟨75000,24618,306745,17,18,38902016,1124,48254,2760,49,24,1641,1347,15001⟩
private theorem pq317_0 : plan317.DiagAudit 0 15840 86733433165390957975633920 :=
  Page.packT101_ok 1440 [
    [(1440,0xec16b8f4e64ba33eb5bb6a)],
    [(1600,0x1c00f8aae54f9ffeabfb53),(2880,0x3b07fe4bb9e7ea8fb50)],
    [(1600,0x7054e4279c3ea07b38),(4320,0x7021e37b9a7e9cfb34)],
    [(1600,0x1d85a7492bb17),(5760,0x1c20395be8e7b11)],
    [(1600,0x1c133927e823aec),(7200,0x7067d3ae6)],
    [(1600,0x70c1e6e3ab7),(8640,0xe067faaf)],
    [(1600,0x7040e553a72),(10080,0x144d7a68)],
    [(1600,0x1c357a19),(11520,0x1c2b3a0b)],
    [(1600,0x1c0b39a1),(12960,0x718e)],
    [(1600,0x70fc),(11659,0x70e1)],
    [(1600,0x808),(10219,0x800)]] (by decide +kernel)
private theorem pq317_1 : plan317.DiagAudit 15840 19275 0 :=
  Page.packT101_ok 3435 [
    [(8779,0x1)]] (by decide +kernel)
theorem audit317 : plan317.Audit 0 plan317.stop 86733433165390957975633920 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq317_0 pq317_1) (by decide +kernel)

def plan322 : Page := ⟨75000,24618,274792,33,40,38838216,1124,48254,2760,72,24,847,1251,8328⟩
private theorem pq322_0 : plan322.DiagAudit 0 12960 109779441504966175863767040 :=
  Page.packT101_ok 1440 [
    [(1440,0x3b1107c7a72cfca58eb4bb45)],
    [(1600,0x76049c4ff239ccdfaa93b26),(2880,0x1d83671ddc204ea5bb21)],
    [(1600,0x1d81d7185ca6749b7aff),(4320,0x76117c8dfa96faf8)],
    [(1600,0x3b054e3b3987e8a3acd),(5760,0xe021c587684fac5)],
    [(1600,0xec1d7921e74fa8c),(7200,0x3814f06e3a82)],
    [(1600,0x3b09fe59fa37),(8640,0x76050fa2a)],
    [(1913,0xec31b9b8),(10080,0x1c29f9b3)],
    [(11520,0x3b10c)],
    [(12960,0x80a)]] (by decide +kernel)
private theorem pq322_1 : plan322.DiagAudit 12960 17280 0 :=
  Page.packT101_ok 4320 [
    [(11659,0x1)]] (by decide +kernel)
private theorem pq322_2 : plan322.DiagAudit 17280 18720 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq322_3 : plan322.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit322 : plan322.Audit 0 plan322.stop 109779441504966175863767040 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq322_0 pq322_1) (Page.DiagAudit.append pq322_2 pq322_3)) (by decide +kernel)

def plan332 : Page := ⟨75000,24618,390969,79,79,38725116,1124,48254,2760,117,24,643,1597,4949⟩
private theorem pq332_0 : plan332.DiagAudit 0 11520 159480650349777736911191040 :=
  Page.packT101_ok 1440 [
    [(1440,0x76c435716fc157e6a786ab7b03)],
    [(1600,0x1d80163c83f2c1cddf29e7ad9),(2880,0x1db10fdc6c7269cc9f69a7ad3)],
    [(1600,0x1db04be2a7909e5af9d1e8ebaa5),(4320,0x76019c37f1a9c9df289ba9d)],
    [(1600,0xed809fe42b979e7b3a63),(5760,0x3b60b9c6772753a59)],
    [(2412,0x76c1af8e9e5b3a02),(7200,0x3b105afa02)],
    [(8640,0x76438f990)],
    [(10080,0x1c0978f3)],
    [(11520,0x80a)]] (by decide +kernel)
private theorem pq332_1 : plan332.DiagAudit 11520 15840 0 :=
  Page.packT101_ok 4320 [
    [(13099,0x1)]] (by decide +kernel)
private theorem pq332_2 : plan332.DiagAudit 15840 18720 0 :=
  Page.packT101_ok 1440 [
    [],
    []] (by decide +kernel)
private theorem pq332_3 : plan332.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit332 : plan332.Audit 0 plan332.stop 159480650349777736911191040 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq332_0 pq332_1) (Page.DiagAudit.append pq332_2 pq332_3)) (by decide +kernel)

def plan339 : Page := ⟨52000,17068,310153,4,4,40819928,1124,48254,2760,19,8,1047,859,10401⟩
private theorem pq339_0 : plan339.DiagAudit 0 12600 22774714724518703344368000 :=
  Page.packT101_ok 1800 [
    [(1800,0x764471f20a62eb0fb1eedc7bb5)],
    [(1800,0x720018a43af7ed5fba6),(3600,0x762428a23af3ed53ba6)],
    [(1800,0x7303cb84943ac5eccfb92),(5400,0x1c486917abeecc3b91)],
    [(1800,0x1d80f5e2280ec0bb75),(7200,0x710a277ebfbb74)],
    [(1800,0x701dfc21feae7b49),(9000,0xe40a12eacfb47)],
    [(1800,0x1c06a78917afd),(8069,0x38176e8ebaf9)],
    [(6269,0xe054fa59)]] (by decide +kernel)
private theorem pq339_1 : plan339.DiagAudit 12600 13364 16608836343069232128 :=
  Page.packT101_ok 764 [
    [(4469,0x81a)]] (by decide +kernel)
theorem audit339 : plan339.Audit 0 plan339.stop 22774731333355046413600128 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq339_0 pq339_1) (by decide +kernel)

def plan349 : Page := ⟨52000,17068,224492,15,16,40785128,1124,48254,2760,31,12,1108,909,10401⟩
private theorem pq349_0 : plan349.DiagAudit 0 11520 14421648961104141921500160 :=
  Page.packT101_ok 1440 [
    [(1440,0xec011ee228dec1bb72)],
    [(1600,0xec05bf277d24ceb57b54),(2880,0x762523ceb37b51)],
    [(1600,0xec0df8cbe5879faea57b2a),(4320,0xec41e6ea2fb27)],
    [(1600,0xe077c72f490baf2),(5760,0xec2f7978e8d7aed)],
    [(1600,0x1c103907e74baa3),(7200,0x730703a9c)],
    [(1600,0x7046e4dfa2f),(8640,0x12477a26)],
    [(1600,0x1c13f980),(8429,0x209b971)],
    [(1600,0x7063),(6989,0x848)]] (by decide +kernel)
private theorem pq349_1 : plan349.DiagAudit 11520 13364 0 :=
  Page.packT101_ok 1844 [
    [(5549,0x1)]] (by decide +kernel)
theorem audit349 : plan349.Audit 0 plan349.stop 14421648961104141921500160 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq349_0 pq349_1) (by decide +kernel)

def plan358 : Page := ⟨52000,17068,231581,57,64,40645928,1124,48254,2760,67,24,548,1147,4063⟩
private theorem pq358_0 : plan358.DiagAudit 0 8200 24608981994407762849675040 :=
  Page.packT101_ok 820 [
    [(820,0x1d837f1e3cbbf8a4bb1f)],
    [(1450,0x3810f159c9cf099bb00),(1640,0x3b068e3ff9a1e93faf8)],
    [(1450,0x3b05be3cf990e8d3adc),(2460,0xe019c5776863ad2)],
    [(1450,0xec283948e7e3ab0),(3280,0x382772763aa4)],
    [(1450,0x1c0f78f4e6cba7a),(4100,0x3b0abe62ba6b)],
    [(1488,0x3b08be56fa36),(4920,0xe04b3a25)],
    [(5740,0xec2df9ce)],
    [(6560,0x1c07795d)],
    [(7380,0x70c6)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq358_1 : plan358.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq358_2 : plan358.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq358_3 : plan358.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit358 : plan358.Audit 0 plan358.stop 24608981994407762849675040 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq358_0 pq358_1) (Page.DiagAudit.append pq358_2 pq358_3)) (by decide +kernel)

def plan361 : Page := ⟨52000,17068,261528,73,76,40611128,1124,48254,2760,76,24,517,1227,3583⟩
private theorem pq361_0 : plan361.DiagAudit 0 8200 27033706223894874732491520 :=
  Page.packT101_ok 820 [
    [(820,0xec04c721dcc4f4a2fb0d)],
    [(1450,0xec1338cae5339d3e97faed),(1640,0x38017113c897891fae4)],
    [(1450,0x3b07ce41b995e8b3ac6),(2460,0xe05fc617483fabb)],
    [(1450,0x701fe2d394ee7bfa97),(3280,0x1d8327273ba8a)],
    [(1450,0xec14f8fae69fa5e),(4100,0x7605ffa4e)],
    [(1968,0x3b070e4cba05),(4920,0xe247fa05)],
    [(5740,0xec29f9a8)],
    [(6560,0x2023931)],
    [(7380,0x890)],
    [(8200,0x1)]] (by decide +kernel)
private theorem pq361_1 : plan361.DiagAudit 8200 10660 0 :=
  Page.packT101_ok 2460 [
    [(8869,0x1)]] (by decide +kernel)
private theorem pq361_2 : plan361.DiagAudit 10660 13120 0 :=
  Page.packT101_ok 820 [
    [],
    [],
    []] (by decide +kernel)
private theorem pq361_3 : plan361.DiagAudit 13120 13364 0 :=
  Page.packT101_ok 244 [
    []] (by decide +kernel)
theorem audit361 : plan361.Audit 0 plan361.stop 27033706223894874732491520 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq361_0 pq361_1) (Page.DiagAudit.append pq361_2 pq361_3)) (by decide +kernel)

def plan364 : Page := ⟨52000,17068,274253,81,90,49018430,1124,48254,2760,82,24,490,1234,3386⟩
private theorem pq364_0 : plan364.DiagAudit 0 7700 26387879756946914919504000 :=
  Page.packT101_ok 1100 [
    [(1100,0xec1878d9e5579d6e96fae2)],
    [(1750,0x3b075e3f3987e867aae),(2200,0xe035c57f47f7aa4)],
    [(1750,0xec23f927e71ba6d),(3300,0x712693a5f)],
    [(1750,0x1c0138afe57fa19),(4400,0xe24cfa07)],
    [(5500,0xec27b993)],
    [(6600,0x70f2)],
    [(7700,0x800)]] (by decide +kernel)
private theorem pq364_1 : plan364.DiagAudit 7700 11000 0 :=
  Page.packT101_ok 3300 [
    [(9369,0x1)]] (by decide +kernel)
private theorem pq364_2 : plan364.DiagAudit 11000 13200 0 :=
  Page.packT101_ok 1100 [
    [],
    []] (by decide +kernel)
private theorem pq364_3 : plan364.DiagAudit 13200 13364 0 :=
  Page.packT101_ok 164 [
    []] (by decide +kernel)
theorem audit364 : plan364.Audit 0 plan364.stop 26387879756946914919504000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq364_0 pq364_1) (Page.DiagAudit.append pq364_2 pq364_3)) (by decide +kernel)

def plan368 : Page := ⟨37000,12145,218584,5,6,45038079,1124,48254,2760,15,6,906,744,7401⟩
private theorem pq368_0 : plan368.DiagAudit 0 8640 3813677119699273745743920 :=
  Page.packT101_ok 1440 [
    [(1440,0x1d88257798a43af4ed47ba0)],
    [(1600,0x7223d78292babdecabb89),(2880,0x1c1048ffab6ec9fb88)],
    [(1600,0x1d88ede1a72ebcfb67),(4320,0x7222a69ebbbb66)],
    [(1600,0x380dbe5c7a09ea8fb34),(5760,0xc17dc9fcea73b32)],
    [(1600,0x1d85af2897adf),(6386,0x384af886fadc)],
    [(1600,0x705ce52fa3f),(4946,0x104dba38)]] (by decide +kernel)
private theorem pq368_1 : plan368.DiagAudit 8640 9509 138005344625744914560 :=
  Page.packT101_ok 869 [
    [(3506,0x85e)]] (by decide +kernel)
theorem audit368 : plan368.Audit 0 plan368.stop 3813815125043899490658480 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq368_0 pq368_1) (by decide +kernel)

def plan373 : Page := ⟨37000,12145,151328,17,20,44997479,1124,48254,2760,24,6,790,649,7401⟩
private theorem pq373_0 : plan373.DiagAudit 0 7700 2204152657524102935284800 :=
  Page.packT101_ok 1100 [
    [(1100,0xed902433822ab7ec2bb58)],
    [(1750,0x76c40f0e02ab4bb2f),(2200,0x1d9105266eb37b2d)],
    [(1750,0xed80cde0d3f6a1faf6),(3300,0xe60989ffaf3)],
    [(1750,0x1d909ee47399de883aa5),(4400,0x3884857aa0)],
    [(1750,0xec16b8f3e63ba2e),(5500,0x3a0d7e5fba27)],
    [(1750,0xec2cf978),(6600,0x1c26b96e)],
    [(1750,0x7050),(5546,0x83f)]] (by decide +kernel)
private theorem pq373_1 : plan373.DiagAudit 7700 9509 0 :=
  Page.packT101_ok 1809 [
    [(4446,0x1)]] (by decide +kernel)
theorem audit373 : plan373.Audit 0 plan373.stop 2204152657524102935284800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq373_0 pq373_1) (by decide +kernel)

def plan374 : Page := ⟨37000,12145,134513,21,24,44985879,1124,48254,2760,27,6,859,815,6406⟩
private theorem pq374_0 : plan374.DiagAudit 0 7200 2226624766868803237646520 :=
  Page.packT101_ok 1440 [
    [(1440,0xed9004acf052a1ebcfb40)],
    [(1600,0x3b6c85c725d796a6fafc),(2880,0x3b32036a4faf9)],
    [(1600,0x1db1169c947085fa91),(4320,0x1c90282fa8c)],
    [(1600,0xec05b8ade51b9e2),(5760,0xe24cf9da)],
    [(1600,0x3b0a1),(6386,0x7091)]] (by decide +kernel)
private theorem pq374_1 : plan374.DiagAudit 7200 9509 0 :=
  Page.packT101_ok 2309 [
    [(4946,0x1)]] (by decide +kernel)
theorem audit374 : plan374.Audit 0 plan374.stop 2226624766868803237646520 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq374_0 pq374_1) (by decide +kernel)

def plan378 : Page := ⟨37000,12145,158946,49,56,44893079,1124,48254,2760,45,12,545,1021,3244⟩
private theorem pq378_0 : plan378.DiagAudit 0 5500 3765511107514242416536800 :=
  Page.packT101_ok 1100 [
    [(1100,0x3b20e1c6c7287cd878a53b04)],
    [(1750,0xec11f8c0e4ef9b9e8f3ac1),(2200,0x1d9028a7aba)],
    [(1750,0x3b00fe27b92fe71ba62),(3300,0x7026b3a57)],
    [(1807,0x3b066e4679d3),(4400,0xe43df9c7)],
    [(5500,0x3b0e5)]] (by decide +kernel)
private theorem pq378_1 : plan378.DiagAudit 5500 7700 0 :=
  Page.packT101_ok 2200 [
    [(6646,0x1)]] (by decide +kernel)
private theorem pq378_2 : plan378.DiagAudit 7700 8800 0 :=
  Page.packT101_ok 1100 [
    []] (by decide +kernel)
private theorem pq378_3 : plan378.DiagAudit 8800 9509 0 :=
  Page.packT101_ok 709 [
    []] (by decide +kernel)
theorem audit378 : plan378.Audit 0 plan378.stop 3765511107514242416536800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq378_0 pq378_1) (Page.DiagAudit.append pq378_2 pq378_3)) (by decide +kernel)

def plan408 : Page := ⟨88021,28892,325833,37,40,36726241,1589,48284,3000,89,48,734,1204,8807⟩
private theorem pq408_0 : plan408.DiagAudit 0 15000 337924908727822017705636000 :=
  Page.packT101_ok 2500 [
    [(2100,0x7038e3cf9b4e9f7b41),(2500,0xec30f98de99fb3a)],
    [(2100,0x1c1c7949e8abb0f),(5000,0x1c0cb916e837b06)],
    [(2100,0x70bde6f7ac9),(7500,0x7078e65babc)],
    [(2100,0xec4a3a64),(10000,0x1c3c7a51)],
    [(12500,0x20339af)],
    [(15000,0x8a2)]] (by decide +kernel)
private theorem pq408_1 : plan408.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq408_2 : plan408.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq408_3 : plan408.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit408 : plan408.Audit 0 plan408.stop 337924908727822017705636000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq408_0 pq408_1) (Page.DiagAudit.append pq408_2 pq408_3)) (by decide +kernel)

def plan409 : Page := ⟨88021,28892,329167,41,44,36714641,1589,48284,3000,94,24,670,1204,8029⟩
private theorem pq409_0 : plan409.DiagAudit 0 13350 389972706125633582461489200 :=
  Page.packT101_ok 4450 [
    [(2200,0x3b6007ef06e3aab6fb38),(4450,0x1d886be32b92be5a69eb4bb35)],
    [(2200,0xed80dfe5579d0e937acc),(8900,0x76039c868fbac6)],
    [(13350,0x3b07ce4b79ed)]] (by decide +kernel)
private theorem pq409_1 : plan409.DiagAudit 13350 22250 0 :=
  Page.packT101_ok 8900 [
    [(15543,0x1)]] (by decide +kernel)
private theorem pq409_2 : plan409.DiagAudit 22250 22622 0 :=
  Page.packT101_ok 372 [
    []] (by decide +kernel)
theorem audit409 : plan409.Audit 0 plan409.stop 389972706125633582461489200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq409_0 (Page.DiagAudit.append pq409_1 pq409_2)) (by decide +kernel)

def plan415 : Page := ⟨88021,28892,413750,65,66,36650841,1589,48284,3000,120,48,398,903,6366⟩
private theorem pq415_0 : plan415.DiagAudit 0 15000 495226692958184614355241600 :=
  Page.packT101_ok 2500 [
    [(2100,0x381af189cab78a33b27),(2500,0x76123c94fa9dbb20)],
    [(2100,0x7039e377987e8e3aee),(5000,0xec28f955e86fae4)],
    [(2100,0x1c0fb8ffe727a9d),(7500,0x3b0bce687a8f)],
    [(10000,0x700fe417a14)],
    [(12500,0x7156)],
    [(15000,0x809)]] (by decide +kernel)
private theorem pq415_1 : plan415.DiagAudit 15000 20000 0 :=
  Page.packT101_ok 5000 [
    [(13893,0x1)]] (by decide +kernel)
private theorem pq415_2 : plan415.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq415_3 : plan415.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit415 : plan415.Audit 0 plan415.stop 495226692958184614355241600 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq415_0 pq415_1) (Page.DiagAudit.append pq415_2 pq415_3)) (by decide +kernel)

def plan417 : Page := ⟨88021,28892,428750,69,70,36639241,1589,48284,3000,125,48,389,903,6214⟩
private theorem pq417_0 : plan417.DiagAudit 0 12500 515226083845453590840144000 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82371a1caf76a2fb22),(2500,0x3806f13dc997a9d7b1a)],
    [(2100,0x3b047e39b98be8dfae7),(5000,0x7004e2b3959e86badd)],
    [(2100,0x1c123903e71fa96),(7500,0x3b0c0e67fa87)],
    [(10000,0x700ce3f3a09)],
    [(12500,0x7148)]] (by decide +kernel)
private theorem pq417_1 : plan417.DiagAudit 12500 20000 0 :=
  Page.packT101_ok 7500 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq417_2 : plan417.DiagAudit 20000 22500 0 :=
  Page.packT101_ok 2500 [
    []] (by decide +kernel)
private theorem pq417_3 : plan417.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit417 : plan417.Audit 0 plan417.stop 515226083845453590840144000 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq417_0 pq417_1) (Page.DiagAudit.append pq417_2 pq417_3)) (by decide +kernel)

def plan423 : Page := ⟨88021,28892,450769,76,76,36621841,1589,48284,3000,133,48,297,723,5932⟩
private theorem pq423_0 : plan423.DiagAudit 0 12500 537749833966629880560124800 :=
  Page.packT101_ok 2500 [
    [(2100,0x1d82df1bfcb3f6a1fb18),(2500,0x3811715bc9df89c7b11)],
    [(2100,0x3b057e3bf98de8cbadc),(5000,0x7015e2db95ce857ad1)],
    [(2100,0xec14b906e707a87),(7500,0x1c00f8c2e667a78)],
    [(10000,0xec3ab9f6)],
    [(12500,0x712f)]] (by decide +kernel)
private theorem pq423_1 : plan423.DiagAudit 12500 17500 0 :=
  Page.packT101_ok 5000 [
    [(16393,0x1)]] (by decide +kernel)
private theorem pq423_2 : plan423.DiagAudit 17500 22500 0 :=
  Page.packT101_ok 2500 [
    [],
    []] (by decide +kernel)
private theorem pq423_3 : plan423.DiagAudit 22500 22622 0 :=
  Page.packT101_ok 122 [
    []] (by decide +kernel)
theorem audit423 : plan423.Audit 0 plan423.stop 537749833966629880560124800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq423_0 pq423_1) (Page.DiagAudit.append pq423_2 pq423_3)) (by decide +kernel)

def plan429 : Page := ⟨88021,28892,493000,91,100,48989430,1589,48284,3000,148,48,452,1204,5418⟩
private theorem pq429_0 : plan429.DiagAudit 0 13600 564439178013223032334012800 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c047898e48b9b1e91bade),(3400,0x3b062e3cb987e8b7ad5)],
    [(2100,0xec19f90ee6f7a75),(6800,0x1c07f8d1e65fa66)],
    [(10200,0xec2df9b6)],
    [(13600,0x87d)]] (by decide +kernel)
private theorem pq429_1 : plan429.DiagAudit 13600 20400 0 :=
  Page.packT101_ok 6800 [
    [(15293,0x1)]] (by decide +kernel)
private theorem pq429_2 : plan429.DiagAudit 20400 22622 0 :=
  Page.packT101_ok 2222 [
    []] (by decide +kernel)
theorem audit429 : plan429.Audit 0 plan429.stop 564439178013223032334012800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq429_0 (Page.DiagAudit.append pq429_1 pq429_2)) (by decide +kernel)

def plan450 : Page := ⟨75000,24618,274792,33,40,38838216,1589,48284,3000,72,48,417,616,8328⟩
private theorem pq450_0 : plan450.DiagAudit 0 12960 147677388543454177542389760 :=
  Page.packT101_ok 1440 [
    [(1440,0x1c21f96ce977b49)],
    [(1600,0x1c0ab921e893b2a),(2880,0x70f5e813b21)],
    [(1600,0x70c9e787b04),(4320,0x7093e6ebaf8)],
    [(1600,0x705de643ad3),(5760,0x81ae57fac5)],
    [(1600,0x1c4b3a94),(7200,0x1c3bfa82)],
    [(1600,0x1c2b7a42),(8640,0x1c177a2a)],
    [(1913,0x71c8),(10080,0x71b3)],
    [(11520,0x710c)],
    [(12960,0x80a)]] (by decide +kernel)
private theorem pq450_1 : plan450.DiagAudit 12960 17280 0 :=
  Page.packT101_ok 4320 [
    [(11659,0x1)]] (by decide +kernel)
private theorem pq450_2 : plan450.DiagAudit 17280 18720 0 :=
  Page.packT101_ok 1440 [
    []] (by decide +kernel)
private theorem pq450_3 : plan450.DiagAudit 18720 19275 0 :=
  Page.packT101_ok 555 [
    []] (by decide +kernel)
theorem audit450 : plan450.Audit 0 plan450.stop 147677388543454177542389760 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq450_0 pq450_1) (Page.DiagAudit.append pq450_2 pq450_3)) (by decide +kernel)

def plan463 : Page := ⟨75000,24618,420070,91,100,48989430,1589,48284,3000,126,48,385,1026,4617⟩
private theorem pq463_0 : plan463.DiagAudit 0 10800 210574428711143352452812800 :=
  Page.packT101_ok 1800 [
    [(1800,0x703ee377981e8bbae0)],
    [(1800,0xec1ab91fe777aa4),(3600,0x1c0a78e8e6d7a96)],
    [(1800,0x3b0a3e5dba56),(5400,0x705be50fa43)],
    [(2584,0xec33b9d3),(7200,0x1c2af9d3)],
    [(9000,0x7137)],
    [(10800,0x84b)]] (by decide +kernel)
private theorem pq463_1 : plan463.DiagAudit 10800 16200 0 :=
  Page.packT101_ok 5400 [
    [(13819,0x1)]] (by decide +kernel)
private theorem pq463_2 : plan463.DiagAudit 16200 18000 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq463_3 : plan463.DiagAudit 18000 19275 0 :=
  Page.packT101_ok 1275 [
    []] (by decide +kernel)
theorem audit463 : plan463.Audit 0 plan463.stop 210574428711143352452812800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq463_0 pq463_1) (Page.DiagAudit.append pq463_2 pq463_3)) (by decide +kernel)

def plan485 : Page := ⟨52000,17068,223384,49,56,40669128,1589,48284,3000,64,24,285,534,4559⟩
private theorem pq485_0 : plan485.DiagAudit 0 9000 28249879157233757103974400 :=
  Page.packT101_ok 1800 [
    [(1800,0x1d81a7183ca8f6a07b19)],
    [(1800,0x7010e2e3963e85bacd),(3600,0x7127efac4)],
    [(1800,0x3b0aae5f7a5b),(5400,0xe255ba4c)],
    [(7200,0x1c14398c)],
    [(9000,0x82c)]] (by decide +kernel)
private theorem pq485_1 : plan485.DiagAudit 9000 12600 0 :=
  Page.packT101_ok 3600 [
    [(8069,0x1)]] (by decide +kernel)
private theorem pq485_2 : plan485.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit485 : plan485.Audit 0 plan485.stop 28249879157233757103974400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq485_0 (Page.DiagAudit.append pq485_1 pq485_2)) (by decide +kernel)

def plan488 : Page := ⟨52000,17068,253292,69,72,40622728,1589,48284,3000,74,24,230,534,3671⟩
private theorem pq488_0 : plan488.DiagAudit 0 7200 35447852142240334846732800 :=
  Page.packT101_ok 1800 [
    [(1800,0x1c03f71f5cbd74a1bb0d)],
    [(1800,0x3b052e39797de86fabd),(3600,0x3b04803ab3)],
    [(1800,0x1c0478c5e603a45),(5400,0xe0563a35)],
    [(7200,0x1c133969)]] (by decide +kernel)
private theorem pq488_1 : plan488.DiagAudit 7200 10800 0 :=
  Page.packT101_ok 3600 [
    [(9869,0x1)]] (by decide +kernel)
private theorem pq488_2 : plan488.DiagAudit 10800 12600 0 :=
  Page.packT101_ok 1800 [
    []] (by decide +kernel)
private theorem pq488_3 : plan488.DiagAudit 12600 13364 0 :=
  Page.packT101_ok 764 [
    []] (by decide +kernel)
theorem audit488 : plan488.Audit 0 plan488.stop 35447852142240334846732800 :=
  Page.DiagAudit.done (Page.DiagAudit.append (Page.DiagAudit.append pq488_0 pq488_1) (Page.DiagAudit.append pq488_2 pq488_3)) (by decide +kernel)

def plan498 : Page := ⟨37000,12145,212279,9,10,45026479,1589,48284,3000,17,12,463,380,7401⟩
private theorem pq498_0 : plan498.DiagAudit 0 9000 5106987953794802318653200 :=
  Page.packT101_ok 1800 [
    [(1800,0x71185ca39ebdbb97)],
    [(1800,0x700ee3a39c4ea93b71),(3600,0x389afea6bb6f)],
    [(1800,0x4097a8a7b33),(5400,0x70fce86bb2f)],
    [(1800,0x80de58fac2),(6746,0x1c527aba)],
    [(1800,0x71d5),(4946,0x9c3)]] (by decide +kernel)
private theorem pq498_1 : plan498.DiagAudit 9000 9509 0 :=
  Page.packT101_ok 509 [
    [(3146,0x1)]] (by decide +kernel)
theorem audit498 : plan498.Audit 0 plan498.stop 5106987953794802318653200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq498_0 pq498_1) (by decide +kernel)

def plan499 : Page := ⟨37000,12145,210177,11,12,45020679,1589,48284,3000,17,12,463,380,7401⟩
private theorem pq499_0 : plan499.DiagAudit 0 8640 4992531718025370324538560 :=
  Page.packT101_ok 1440 [
    [(1440,0x701cbe250ec17b9d)],
    [(1600,0x705ae4979f4eb1bb81),(2880,0x291e0eaf3b7f)],
    [(1600,0x1c22f979e9bbb56),(4320,0x217395de983b53)],
    [(1600,0x70cde7bfb13),(5760,0x1876fb0e)],
    [(1600,0x1c4b3aa0),(6386,0x2433a96)],
    [(1600,0x71c8),(4946,0x9b5)]] (by decide +kernel)
private theorem pq499_1 : plan499.DiagAudit 8640 9509 0 :=
  Page.packT101_ok 869 [
    [(3506,0x1)]] (by decide +kernel)
theorem audit499 : plan499.Audit 0 plan499.stop 4992531718025370324538560 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq499_0 pq499_1) (by decide +kernel)

def plan514 : Page := ⟨88021,28892,530000,3,3,36833541,5516,48752,4404,30,48,3521,2890,17605⟩
private theorem pq514_0 : plan514.DiagAudit 0 16000 1402386110424514907384064000 :=
  Page.packT101_ok 16000 [
    [(16000,0x206fa12ebc7bc5)]] (by decide +kernel)
private theorem pq514_1 : plan514.DiagAudit 16000 22622 89062261083579072801359232 :=
  Page.packT101_ok 6622 [
    [(12893,0x226bb26)]] (by decide +kernel)
theorem audit514 : plan514.Audit 0 plan514.stop 1491448371508093980185423232 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq514_0 pq514_1) (by decide +kernel)

def plan518 : Page := ⟨88021,28892,510000,7,7,36821941,5516,48752,4404,40,48,3521,2890,17605⟩
private theorem pq518_0 : plan518.DiagAudit 0 16000 1465494905981509461229056000 :=
  Page.packT101_ok 16000 [
    [(16000,0x20db9d5eb1fba8)]] (by decide +kernel)
private theorem pq518_1 : plan518.DiagAudit 16000 22622 53381593094667153253387296 :=
  Page.packT101_ok 6622 [
    [(12893,0x728f)]] (by decide +kernel)
theorem audit518 : plan518.Audit 0 plan518.stop 1518876499076176614482443296 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq518_0 pq518_1) (by decide +kernel)

def plan528 : Page := ⟨88021,28892,360000,17,17,36792941,5516,48752,4404,57,48,3521,2890,17605⟩
private theorem pq528_0 : plan528.DiagAudit 0 12000 801468263096696083201632000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c117956e9e7b70)]] (by decide +kernel)
private theorem pq528_1 : plan528.DiagAudit 12000 22622 108229041441544115188187136 :=
  Page.packT101_ok 10622 [
    [(16893,0x7228)]] (by decide +kernel)
theorem audit528 : plan528.Audit 0 plan528.stop 909697304538240198389819136 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq528_0 pq528_1) (by decide +kernel)

def plan536 : Page := ⟨88021,28892,325833,37,40,36726241,5516,48752,4404,89,48,1762,2890,8807⟩
private theorem pq536_0 : plan536.DiagAudit 0 16800 897547840634020873004467200 :=
  Page.packT101_ok 8400 [
    [(8400,0x7018e37b9a7e9dfb3f)],
    [(16800,0x1c347a2e)]] (by decide +kernel)
private theorem pq536_1 : plan536.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit536 : plan536.Audit 0 plan536.stop 897547840634020873004467200 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq536_0 pq536_1) (by decide +kernel)

def plan557 : Page := ⟨88021,28892,493000,91,100,48989430,5516,48752,4404,148,48,1084,2890,5418⟩
private theorem pq557_0 : plan557.DiagAudit 0 16800 1464328289195684494081920000 :=
  Page.packT101_ok 8400 [
    [(8400,0x760f5c86f28ffadb)],
    [(16800,0x1c03793c)]] (by decide +kernel)
private theorem pq557_1 : plan557.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit557 : plan557.Audit 0 plan557.stop 1464328289195684494081920000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq557_0 pq557_1) (by decide +kernel)

def plan560 : Page := ⟨75000,24618,451597,3,3,38945516,5516,48752,4404,26,48,3001,2462,15001⟩
private theorem pq560_0 : plan560.DiagAudit 0 12000 500565759691293120185856000 :=
  Page.packT101_ok 12000 [
    [(12000,0x95ceb33bbf)]] (by decide +kernel)
private theorem pq560_1 : plan560.DiagAudit 12000 19275 98309567911134607449504768 :=
  Page.packT101_ok 7275 [
    [(12619,0x226bb46)]] (by decide +kernel)
theorem audit560 : plan560.Audit 0 plan560.stop 598875327602427727635360768 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq560_0 pq560_1) (by decide +kernel)

def plan567 : Page := ⟨75000,24618,428165,10,10,38925216,5516,48752,4404,34,48,3001,2462,15001⟩
private theorem pq567_0 : plan567.DiagAudit 0 12000 609047101443291656454144000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fbac)]] (by decide +kernel)
private theorem pq567_1 : plan567.DiagAudit 12000 19275 67988850034478295312480384 :=
  Page.packT101_ok 7275 [
    [(12619,0x204fad1)]] (by decide +kernel)
theorem audit567 : plan567.Audit 0 plan567.stop 677035951477769951766624384 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq567_0 pq567_1) (by decide +kernel)

def plan575 : Page := ⟨75000,24618,272662,21,24,38884616,5516,48752,4404,55,48,2597,2462,12984⟩
private theorem pq575_0 : plan575.DiagAudit 0 16800 380956117962326355962997120 :=
  Page.packT101_ok 8400 [
    [(8400,0x710ae8e7b5e)],
    [(16219,0x2083a45)]] (by decide +kernel)
private theorem pq575_1 : plan575.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    [(7819,0x1)]] (by decide +kernel)
theorem audit575 : plan575.Audit 0 plan575.stop 380956117962326355962997120 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq575_0 pq575_1) (by decide +kernel)

def plan585 : Page := ⟨75000,24618,377204,73,74,38739616,5516,48752,4404,110,48,1034,2462,5168⟩
private theorem pq585_0 : plan585.DiagAudit 0 16800 858489554609511058309598208 :=
  Page.packT101_ok 8400 [
    [(8400,0xe07dc76f696bb12)],
    [(16219,0x7132)]] (by decide +kernel)
private theorem pq585_1 : plan585.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit585 : plan585.Audit 0 plan585.stop 858489554609511058309598208 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq585_0 pq585_1) (by decide +kernel)

def plan601 : Page := ⟨52000,17068,296861,10,10,40802528,5516,48752,4404,24,48,2081,1707,10401⟩
private theorem pq601_0 : plan601.DiagAudit 0 12400 104051644589992528722203136 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3ba4)],
    [(10869,0x7326)]] (by decide +kernel)
private theorem pq601_1 : plan601.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit601 : plan601.Audit 0 plan601.stop 104051644589992528722203136 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq601_0 pq601_1) (by decide +kernel)

def plan604 : Page := ⟨52000,17068,259938,13,14,40790928,5516,48752,4404,27,48,2081,1707,10401⟩
private theorem pq604_0 : plan604.DiagAudit 0 12400 97653541281078979095501312 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c82fb94)],
    [(10869,0x72eb)]] (by decide +kernel)
private theorem pq604_1 : plan604.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit604 : plan604.Audit 0 plan604.stop 97653541281078979095501312 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq604_0 pq604_1) (by decide +kernel)

def plan607 : Page := ⟨52000,17068,200861,19,20,40773528,5516,48752,4404,36,48,2081,1707,10401⟩
private theorem pq607_0 : plan607.DiagAudit 0 12400 76402428943922545483132416 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c6abb58)],
    [(10869,0x724a)]] (by decide +kernel)
private theorem pq607_1 : plan607.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit607 : plan607.Audit 0 plan607.stop 76402428943922545483132416 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq607_0 pq607_1) (by decide +kernel)

def plan618 : Page := ⟨52000,17068,267891,77,78,40605328,5516,48752,4404,79,24,696,1707,3480⟩
private theorem pq618_0 : plan618.DiagAudit 0 12400 135232468330664921400470016 :=
  Page.packT101_ok 6200 [
    [(6200,0xed83771dbcb7789ebaff)],
    [(10869,0x70c3)]] (by decide +kernel)
private theorem pq618_1 : plan618.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit618 : plan618.Audit 0 plan618.stop 135232468330664921400470016 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq618_0 pq618_1) (by decide +kernel)

def plan630 : Page := ⟨37000,12145,134513,21,24,44985879,5516,48752,4404,27,12,1282,1215,6406⟩
private theorem pq630_0 : plan630.DiagAudit 0 6200 13795561346485395655713600 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c01f8abe577a1ceaa3b40)]] (by decide +kernel)
private theorem pq630_1 : plan630.DiagAudit 6200 9509 66649005491780521728 :=
  Page.packT101_ok 3309 [
    [(5946,0x7006)]] (by decide +kernel)
theorem audit630 : plan630.Audit 0 plan630.stop 13795627995490887436235328 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq630_0 pq630_1) (by decide +kernel)

def plan638 : Page := ⟨37000,12145,195141,81,90,49018430,5516,48752,4404,58,48,482,1215,2410⟩
private theorem pq638_0 : plan638.DiagAudit 0 6800 25217528324392435138992000 :=
  Page.packT101_ok 3400 [
    [(2100,0x1c5abae9),(3400,0x1c4cfada)],
    [(6800,0x963)]] (by decide +kernel)
private theorem pq638_1 : plan638.DiagAudit 6800 9509 0 :=
  Page.packT101_ok 2709 [
    [(5346,0x1)]] (by decide +kernel)
theorem audit638 : plan638.Audit 0 plan638.stop 25217528324392435138992000 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq638_0 pq638_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
end UnitQuinticGrid3
