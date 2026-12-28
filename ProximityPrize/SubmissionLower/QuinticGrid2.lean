import ProximityPrize.SubmissionLower.Iris7112
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan1 : Page := ⟨88021,28892,555000,2,2,37775096,1038,46438,2910,28,2,319,262,17605⟩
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

def plan9 : Page := ⟨88021,28892,502500,10,10,37751896,1038,46438,2910,40,6,664,544,17605⟩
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

def plan18 : Page := ⟨88021,28892,340000,19,20,37722896,1038,46438,2910,61,12,889,730,17605⟩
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

def plan34 : Page := ⟨88021,28892,436250,71,71,37574996,1038,46438,2910,127,24,690,1617,6145⟩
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

def plan37 : Page := ⟨88021,28892,445385,74,74,37566296,1038,46438,2910,130,24,634,1521,6019⟩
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

def plan40 : Page := ⟨88021,28892,453462,77,77,37557596,1038,46438,2910,134,24,579,1419,5890⟩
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

def plan45 : Page := ⟨88021,28892,493000,91,100,48989430,1038,46438,2910,148,24,609,1622,5418⟩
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

def plan65 : Page := ⟨75000,24618,272662,29,32,39330744,1038,46438,2910,66,24,956,1251,9403⟩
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

def plan75 : Page := ⟨75000,24618,386381,77,78,39197344,1038,46438,2910,114,24,465,1138,5018⟩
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

def plan80 : Page := ⟨52000,17068,342646,1,1,41720351,1038,46438,2910,15,3,383,316,10401⟩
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

def plan83 : Page := ⟨52000,17068,310153,4,4,41711651,1038,46438,2910,19,3,428,351,10401⟩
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

def plan88 : Page := ⟨52000,17068,298338,9,9,41697151,1038,46438,2910,24,6,460,378,10401⟩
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

def plan93 : Page := ⟨52000,17068,224492,15,16,41676851,1038,46438,2910,31,6,438,360,10401⟩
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

def plan94 : Page := ⟨52000,17068,212677,17,18,41671051,1038,46438,2910,34,6,542,445,10401⟩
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

def plan123 : Page := ⟨37000,12145,164779,57,64,45339207,1038,46438,2910,48,12,367,771,2891⟩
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

def plan130 : Page := ⟨88021,28892,530000,3,3,36833541,1038,46614,2847,30,12,1004,824,17605⟩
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

def plan133 : Page := ⟨88021,28892,515000,6,6,36824841,1038,46614,2847,38,12,1128,926,17605⟩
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

def plan139 : Page := ⟨88021,28892,470000,12,12,36807441,1038,46614,2847,43,12,1215,997,17605⟩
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

def plan148 : Page := ⟨88021,28892,320000,23,24,36772641,1038,46614,2847,68,24,1277,1326,13914⟩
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

def plan153 : Page := ⟨88021,28892,329167,41,44,36714641,1038,46614,2847,94,24,925,1664,8029⟩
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

def plan168 : Page := ⟨88021,28892,453462,77,77,36618941,1038,46614,2847,134,24,684,1674,5890⟩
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

def plan172 : Page := ⟨88021,28892,464231,81,90,49018430,1038,46614,2847,139,48,926,2332,5732⟩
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

def plan176 : Page := ⟨75000,24618,451597,3,3,38945516,1038,46614,2847,26,6,997,818,15001⟩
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

def plan183 : Page := ⟨75000,24618,428165,10,10,38925216,1038,46614,2847,34,12,1032,847,15001⟩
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

def plan185 : Page := ⟨75000,24618,400473,12,12,38919416,1038,46614,2847,37,12,1124,921,15001⟩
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

def plan191 : Page := ⟨75000,24618,272662,21,24,38884616,1038,46614,2847,55,12,972,921,12984⟩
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

def plan192 : Page := ⟨75000,24618,272662,25,28,38873016,1038,46614,2847,61,24,1161,1311,10907⟩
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

def plan201 : Page := ⟨75000,24618,377204,73,74,38739616,1038,46614,2847,110,24,647,1540,5168⟩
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

def plan206 : Page := ⟨75000,24618,395557,81,90,49018430,1038,46614,2847,118,48,693,1747,4884⟩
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

def plan209 : Page := ⟨52000,17068,327876,2,2,40825728,1038,46614,2847,17,6,740,607,10401⟩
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

def plan219 : Page := ⟨52000,17068,277661,12,12,40796728,1038,46614,2847,25,12,911,747,10401⟩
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

def plan250 : Page := ⟨37000,12145,158946,49,56,44893079,1038,46614,2847,45,9,469,878,3244⟩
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

def plan263 : Page := ⟨88021,28892,507500,8,8,36819041,1038,48254,2760,40,24,1926,1580,17605⟩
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

def plan273 : Page := ⟨88021,28892,350000,18,18,36790041,1038,48254,2760,59,24,1812,1486,17605⟩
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

def plan287 : Page := ⟨88021,28892,413750,65,66,36650841,1038,48254,2760,120,24,920,2088,6366⟩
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

def plan289 : Page := ⟨88021,28892,428750,69,70,36639241,1038,48254,2760,125,48,719,1671,6214⟩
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

def plan293 : Page := ⟨88021,28892,445385,74,74,36627641,1038,48254,2760,130,48,780,1875,6019⟩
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

def plan308 : Page := ⟨75000,24618,434555,7,7,38933916,1038,48254,2760,34,12,1685,1383,15001⟩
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

def plan312 : Page := ⟨75000,24618,426035,11,11,38922316,1038,48254,2760,34,12,1641,1347,15001⟩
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

def plan333 : Page := ⟨75000,24618,393262,80,80,38722216,1038,48254,2760,118,24,615,1540,4916⟩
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

def plan336 : Page := ⟨52000,17068,342646,1,1,40828628,1038,48254,2760,15,8,986,809,10401⟩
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

def plan343 : Page := ⟨52000,17068,299815,8,8,40808328,1038,48254,2760,24,12,1139,934,10401⟩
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

def plan346 : Page := ⟨52000,17068,295384,11,11,40799628,1038,48254,2760,24,12,1047,859,10401⟩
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

def plan381 : Page := ⟨37000,12145,186087,73,80,44823479,1038,48254,2760,54,12,370,878,2550⟩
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

def plan387 : Page := ⟨88021,28892,525000,4,4,36830641,1467,48284,3000,32,24,587,482,17605⟩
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

def plan389 : Page := ⟨88021,28892,515000,6,6,36824841,1467,48284,3000,38,24,704,578,17605⟩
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

def plan410 : Page := ⟨88021,28892,350625,45,48,36703041,1467,48284,3000,101,24,650,1204,7792⟩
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

def plan431 : Page := ⟨75000,24618,472899,2,2,38948416,1467,48284,3000,24,24,500,410,15001⟩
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

def plan432 : Page := ⟨75000,24618,451597,3,3,38945516,1467,48284,3000,26,24,500,410,15001⟩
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

def plan439 : Page := ⟨75000,24618,428165,10,10,38925216,1467,48284,3000,34,24,682,560,15001⟩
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

def plan452 : Page := ⟨75000,24618,322189,49,56,38791816,1467,48284,3000,92,48,329,616,6576⟩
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

def plan465 : Page := ⟨52000,17068,327876,2,2,40825728,1467,48284,3000,17,12,591,485,10401⟩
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

def plan466 : Page := ⟨52000,17068,313107,3,3,40822828,1467,48284,3000,18,12,591,485,10401⟩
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

def plan467 : Page := ⟨52000,17068,310153,4,4,40819928,1467,48284,3000,19,12,591,485,10401⟩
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

def plan469 : Page := ⟨52000,17068,304246,6,6,40814128,1467,48284,3000,22,24,347,284,10401⟩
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

def plan473 : Page := ⟨52000,17068,296861,10,10,40802528,1467,48284,3000,24,24,416,341,10401⟩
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

def plan479 : Page := ⟨52000,17068,200861,19,20,40773528,1467,48284,3000,36,24,591,485,10401⟩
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

def plan480 : Page := ⟨52000,17068,189046,21,24,40761928,1467,48284,3000,38,24,409,388,9003⟩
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

def plan481 : Page := ⟨52000,17068,189046,25,28,40750328,1467,48284,3000,43,24,473,534,7562⟩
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

def plan486 : Page := ⟨52000,17068,231581,57,64,40645928,1467,48284,3000,67,24,204,427,4063⟩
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

def plan493 : Page := ⟨52000,17068,291249,91,100,48989430,1467,48284,3000,87,24,201,534,3201⟩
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

def plan504 : Page := ⟨37000,12145,135564,33,40,44939479,1467,48284,3000,35,12,257,380,4108⟩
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

def plan508 : Page := ⟨37000,12145,173922,65,72,44846679,1467,48284,3000,50,12,223,507,2676⟩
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

def plan509 : Page := ⟨37000,12145,186087,73,80,44823479,1467,48284,3000,54,12,128,304,2550⟩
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

def plan521 : Page := ⟨88021,28892,502500,10,10,36813241,5473,48752,4404,40,48,3521,2890,17605⟩
private theorem pq521_0 : plan521.DiagAudit 0 16000 1659566205126481346774016000 :=
  Page.packT101_ok 16000 [
    [(16000,0x1c1e39d5eb1fbb0)]] (by decide +kernel)
private theorem pq521_1 : plan521.DiagAudit 16000 22622 50161521841575151089622848 :=
  Page.packT101_ok 6622 [
    [(12893,0x7285)]] (by decide +kernel)
theorem audit521 : plan521.Audit 0 plan521.stop 1709727726968056497863638848 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq521_0 pq521_1) (by decide +kernel)

def plan525 : Page := ⟨88021,28892,410000,14,14,36801641,5473,48752,4404,50,48,3521,2890,17605⟩
private theorem pq525_0 : plan525.DiagAudit 0 12000 844692329476804251085632000 :=
  Page.packT101_ok 12000 [
    [(12000,0x1c14798fea6bb8a)]] (by decide +kernel)
private theorem pq525_1 : plan525.DiagAudit 12000 22622 170867170889132404403672064 :=
  Page.packT101_ok 10622 [
    [(16893,0x21dfa92)]] (by decide +kernel)
theorem audit525 : plan525.Audit 0 plan525.stop 1015559500365936655489304064 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq525_0 pq525_1) (by decide +kernel)

def plan543 : Page := ⟨88021,28892,413750,65,66,36650841,5473,48752,4404,120,48,1274,2890,6366⟩
private theorem pq543_0 : plan543.DiagAudit 0 16800 1364248953714709908302284800 :=
  Page.packT101_ok 8400 [
    [(8400,0x3807714fca17aa17b25)],
    [(16800,0x1c2939d9)]] (by decide +kernel)
private theorem pq543_1 : plan543.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit543 : plan543.Audit 0 plan543.stop 1364248953714709908302284800 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq543_0 pq543_1) (by decide +kernel)

def plan549 : Page := ⟨88021,28892,445385,74,74,36627641,5473,48752,4404,130,48,1204,2890,6019⟩
private theorem pq549_0 : plan549.DiagAudit 0 16800 1504738981410899374282665600 :=
  Page.packT101_ok 8400 [
    [(8400,0x3b0181ca97aa0fb1a)],
    [(16800,0x1c2779c2)]] (by decide +kernel)
private theorem pq549_1 : plan549.DiagAudit 16800 22622 0 :=
  Page.packT101_ok 5822 [
    [(12093,0x1)]] (by decide +kernel)
theorem audit549 : plan549.Audit 0 plan549.stop 1504738981410899374282665600 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq549_0 pq549_1) (by decide +kernel)

def plan558 : Page := ⟨75000,24618,494200,1,1,38951316,5473,48752,4404,21,48,3001,2462,15001⟩
private theorem pq558_0 : plan558.DiagAudit 0 12000 528281523598761979453440000 :=
  Page.packT101_ok 12000 [
    [(12000,0x98aeb97bd4)]] (by decide +kernel)
private theorem pq558_1 : plan558.DiagAudit 12000 19275 132050724968573343163373184 :=
  Page.packT101_ok 7275 [
    [(12619,0x2433b8b)]] (by decide +kernel)
theorem audit558 : plan558.Audit 0 plan558.stop 660332248567335322616813184 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq558_0 pq558_1) (by decide +kernel)

def plan564 : Page := ⟨75000,24618,434555,7,7,38933916,5473,48752,4404,34,48,3001,2462,15001⟩
private theorem pq564_0 : plan564.DiagAudit 0 12000 540467765703039283211520000 :=
  Page.packT101_ok 12000 [
    [(12000,0x715fea8fba3)]] (by decide +kernel)
private theorem pq564_1 : plan564.DiagAudit 12000 19275 68834663747584177509287424 :=
  Page.packT101_ok 7275 [
    [(12619,0x2057ad3)]] (by decide +kernel)
theorem audit564 : plan564.Audit 0 plan564.stop 609302429450623460720807424 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq564_0 pq564_1) (by decide +kernel)

def plan571 : Page := ⟨75000,24618,349348,14,14,38913616,5473,48752,4404,43,48,3001,2462,15001⟩
private theorem pq571_0 : plan571.DiagAudit 0 12000 539677147604297418397440000 :=
  Page.packT101_ok 12000 [
    [(12000,0x70f4e9cbb81)]] (by decide +kernel)
private theorem pq571_1 : plan571.DiagAudit 12000 19275 29486525276550610489552128 :=
  Page.packT101_ok 7275 [
    [(12619,0x7209)]] (by decide +kernel)
theorem audit571 : plan571.Audit 0 plan571.stop 569163672880848028886992128 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq571_0 pq571_1) (by decide +kernel)

def plan579 : Page := ⟨75000,24618,280473,41,48,38815016,5473,48752,4404,80,48,1369,2462,6841⟩
private theorem pq579_0 : plan579.DiagAudit 0 16800 595996700126192013171575808 :=
  Page.packT101_ok 8400 [
    [(8400,0xec263976e973b3c)],
    [(16219,0x71a2)]] (by decide +kernel)
private theorem pq579_1 : plan579.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit579 : plan579.Audit 0 plan579.stop 595996700126192013171575808 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq579_0 pq579_1) (by decide +kernel)

def plan582 : Page := ⟨75000,24618,339763,61,64,38768616,5473,48752,4404,99,48,1114,2462,5570⟩
private theorem pq582_0 : plan582.DiagAudit 0 16800 754159863454654782875162112 :=
  Page.packT101_ok 8400 [
    [(8400,0xe02dc69f896fb20)],
    [(16219,0x7156)]] (by decide +kernel)
private theorem pq582_1 : plan582.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit582 : plan582.Audit 0 plan582.stop 754159863454654782875162112 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq582_0 pq582_1) (by decide +kernel)

def plan588 : Page := ⟨75000,24618,390969,79,79,38725116,5473,48752,4404,117,48,990,2462,4949⟩
private theorem pq588_0 : plan588.DiagAudit 0 16800 883195023144558144709382400 :=
  Page.packT101_ok 8400 [
    [(8400,0x76091c78f0947b05)],
    [(16219,0x7111)]] (by decide +kernel)
private theorem pq588_1 : plan588.DiagAudit 16800 19275 0 :=
  Page.packT101_ok 2475 [
    []] (by decide +kernel)
theorem audit588 : plan588.Audit 0 plan588.stop 883195023144558144709382400 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq588_0 pq588_1) (by decide +kernel)

def plan592 : Page := ⟨52000,17068,342646,1,1,40828628,5473,48752,4404,15,48,2081,1707,10401⟩
private theorem pq592_0 : plan592.DiagAudit 0 8400 100756697604601568956876800 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c9cfbce)]] (by decide +kernel)
private theorem pq592_1 : plan592.DiagAudit 8400 13364 26274611812291535662824960 :=
  Page.packT101_ok 4964 [
    [(8669,0x737a)]] (by decide +kernel)
theorem audit592 : plan592.Audit 0 plan592.stop 127031309416893104619701760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq592_0 pq592_1) (by decide +kernel)

def plan595 : Page := ⟨52000,17068,310153,4,4,40819928,5473,48752,4404,19,48,2081,1707,10401⟩
private theorem pq595_0 : plan595.DiagAudit 0 8400 99862785385247358025574400 :=
  Page.packT101_ok 8400 [
    [(8400,0x1c953bb6)]] (by decide +kernel)
private theorem pq595_1 : plan595.DiagAudit 8400 13364 19514674278787211394111360 :=
  Page.packT101_ok 4964 [
    [(8669,0xb23)]] (by decide +kernel)
theorem audit595 : plan595.Audit 0 plan595.stop 119377459664034569419685760 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq595_0 pq595_1) (by decide +kernel)

def plan600 : Page := ⟨52000,17068,298338,9,9,40805428,5473,48752,4404,24,48,2081,1707,10401⟩
private theorem pq600_0 : plan600.DiagAudit 0 12400 100865977129715160829483008 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c8a3ba0)],
    [(10869,0x7324)]] (by decide +kernel)
private theorem pq600_1 : plan600.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit600 : plan600.Audit 0 plan600.stop 100865977129715160829483008 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq600_0 pq600_1) (by decide +kernel)

def plan608 : Page := ⟨52000,17068,189046,21,24,40761928,5473,48752,4404,38,48,1801,1707,9003⟩
private theorem pq608_0 : plan608.DiagAudit 0 12400 80218046081199456234911232 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c687b57)],
    [(10869,0x7228)]] (by decide +kernel)
private theorem pq608_1 : plan608.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    [(4669,0x1)]] (by decide +kernel)
theorem audit608 : plan608.Audit 0 plan608.stop 80218046081199456234911232 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq608_0 pq608_1) (by decide +kernel)

def plan614 : Page := ⟨52000,17068,231581,57,64,40645928,5473,48752,4404,67,24,813,1707,4063⟩
private theorem pq614_0 : plan614.DiagAudit 0 12400 116278421365065908267259264 :=
  Page.packT101_ok 6200 [
    [(6200,0x1d823f1a7cb178a2bb1c)],
    [(10869,0x710e)]] (by decide +kernel)
private theorem pq614_1 : plan614.DiagAudit 12400 13364 0 :=
  Page.packT101_ok 964 [
    []] (by decide +kernel)
theorem audit614 : plan614.Audit 0 plan614.stop 116278421365065908267259264 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq614_0 pq614_1) (by decide +kernel)

def plan628 : Page := ⟨37000,12145,184956,13,16,45009079,5473,48752,4404,19,12,1481,1215,7401⟩
private theorem pq628_0 : plan628.DiagAudit 0 6200 16329267407708170162041600 :=
  Page.packT101_ok 6200 [
    [(6200,0x1c0bb908e7a3a7febebb8e)]] (by decide +kernel)
private theorem pq628_1 : plan628.DiagAudit 6200 9509 330671716593372391946112 :=
  Page.packT101_ok 3309 [
    [(5946,0x20fb9f2)]] (by decide +kernel)
theorem audit628 : plan628.Audit 0 plan628.stop 16659939124301542553987712 :=
  Page.DiagAudit.done (Page.DiagAudit.append pq628_0 pq628_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
