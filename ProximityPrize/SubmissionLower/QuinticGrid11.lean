import ProximityPrize.SubmissionLower.PricePages7114
-- Diagonal page audit form (packT101/DiagStamped) adapted from Meganpark's public 71.13 tree b4cd62dc0.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 39000000
set_option maxRecDepth 54000
namespace Iris71.Geo.Radial.Quintic.Grid
def plan50 : Page := ⟨75000,24618,496245,5,5,36123749,1081,46526,3024,22,2,382,313,15001⟩
private theorem pq50_0 : plan50.DiagStamped 0 18723 166698359065480392409488904 :=
  Page.DiagStamped.packT101 551 [
    [(551,0x3b6db6db6d8928124908924224844844924240928208925044a08a24a2512912f53bdb)],
    [(1102,0xedb6db6db124908844208220a08208221044924928208a0892514120912896f4fbd9)],
    [(1653,0x3b6db6db6c1041028204a04940925025028208924928924a24a25128a0c94f47bd8)],
    [(2204,0xedb6db6db025024924924908924908925025041124a08a0894494830914f3fbd6)],
    [(2755,0x3b6db6db624844908844208208221044224925044925125061144a28a2f37bd5)],
    [(3306,0x76db6db6d8841040a05024a04940940a08221140a2494494504894894f2fbd3)],
    [(3857,0x1db6db6db028124924924844921124924940a2492822892520c244b0f23bd1)],
    [(1102,0x76db6db6c4921108841041028208208908a05045044945128948a2f1bbcf),(4408,0x1db6db6db10504094092492812484492504114112514184894522f1bbcf)],
    [(1200,0x1db6db6db208204a04924924940924a08224928228925224b0922f0fbcc),(4959,0x76db6db628108924221108824940a08924a24944a24a44a44b2f0fbcc)],
    [(1200,0x76db6db60492422484422104422112492822494494506184906f07bca),(5510,0x1db6db6d8841040a04a04908844924a08925125128948948a2f03bca)],
    [(1200,0x1db6db6d884104102502494092814104492822512830c24522ef7bc7),(6061,0x76db6db640924908921024a04a08845041208945128a44b2ef7bc7)],
    [(1200,0x76db6db604924921121121108908940a08a08941848a28a4eebbc4),(6612,0x1db6db6c4221040a04908844224941124a0c22514520ca4eebbc4)],
    [(1074,0x1db6db6c8841040a04a04940940a08924a24a2512912916edfbc1),(7163,0x76db6db024924924221028128208928925128a28964b2edbbc1)],
    [(1157,0x76db6db20492422422110884484812892512522514586ecfbbe),(7714,0x1db6db6c1105028121028844225041208944a4194522ecbbbe)],
    [(1200,0x1db6db6c8840a04928124924a05044941144a25228b2ebbbba),(8265,0x3b6db6d89248445e744908924941044a0904514514594ebbbba)],
    [(1200,0x76db6db008921108205041044225044944a4186516eabbb6),(8816,0xedb6db0409284df24925025041125045048945228b2ea7bb6)],
    [(1200,0x1db6db640a0492484490892492504504512912ca2e93bb2),(9367,0x3b6db6c42083bf4102820822430504822894522922e93bb2)],
    [(1200,0x76db6d820820502492492814104822512914524e7fbad),(9918,0x1db6db62480884422112492822512894896522e7bbad)],
    [(1200,0x1db6db62484420502812820822822512914594e63ba7),(10469,0x76db6d8824921124844a0512512520ca2924e63ba7)],
    [(1200,0x76db6d8924844208141044228224a44a48a4e47ba1),(11020,0x1db6db624924924924928224a2830c94c34e47ba1)],
    [(1200,0x1db6db628044908208208924a0c228a4524e27b9a),(11571,0x76db6d8924921124928209044a4514916e27b9a)],
    [(1200,0x76db6d8a0422420820822494494894924e03b92),(12122,0x1db6db624844908924941208a2592cb2dffb92)],
    [(4231,0x1db6db624921041028208925144a48b2dd7b89),(12497,0x4221044208924a2514514924dd7b89)],
    [(4181,0x76db6d892102812492820904522922da7b7f),(11946,0x140a0492814430832522ca6da7b7e)],
    [(3988,0x1db6db62092492110892512524524d6fb72),(11395,0x4224208844a08948a2ca6d6fb72)],
    [(600,0xedb6db604904924205041848a4cbfb4b),(10844,0xedb6d9008843af92494122516526d2bb63)],
    [(600,0x3b6db6db6db10482412492896b53af9),(10293,0xedb6c092080892822912cb4cdbb52)],
    [(1200,0x1db6db6db620824124844a4b0faea),(9742,0xedb608205041144a45a4c77b3c)],
    [(9191,0xedb6d810020822894924bffb22)],
    [(2100,0xedb6db6c4114bc904148e7a6c),(8640,0xec492486114596b63aff)],
    [(8089,0x3b608128241a4a93ad1)],
    [(7538,0x9249291496fa90)],
    [(6987,0x2834744a47b7a2c)],
    [(6436,0x4844c3980)]] (by decide +kernel)
private theorem pq50_1 : plan50.DiagStamped 18723 19275 0 :=
  Page.DiagStamped.packT101 552 [
    [(5896,0x1)]] (by decide +kernel)
theorem audit50 : plan50.Stamped 0 plan50.stop 166705613374443656280121568 :=
  Page.Stamped.diag (Page.DiagStamped.append pq50_0 pq50_1) (by decide +kernel)

def plan80 : Page := ⟨52000,17068,383764,1,1,38951316,1081,46526,3024,11,1,333,275,10401⟩
private theorem pq80_0 : plan80.DiagStamped 0 13177 31578979806059011701203600 :=
  Page.DiagStamped.packT101 388 [
    [(388,0x76db6db6db204a04940924925024924924924940925028208221124a05108a05124a08944928944a0f8fbe8)],
    [(776,0x1db6db6db62492492492492484492422492112492492812814110892814422820894114112892894f8fbe7)],
    [(1164,0x76db6db6d9124924224224221108844221108908924924940a08844941044a0824112506112514f8bbe6)],
    [(1552,0x1db6db6db644844208841041041040a08208208844224924928208924a08925124a24a2504824f87be5)],
    [(1940,0x76db6db6d8208141028140a04a04a04a04a05041041108924a0510894110c144a08a0904512f7fbe4)],
    [(2328,0x1db6db6db205025024928124924924924928124a05041108924a08924a08941141144944a2f7bbe3)],
    [(2716,0x76db6db6c4924924924921124224844908924924940a0822120504492886106106114122f77be2)],
    [(3104,0xedb6db6db124224221108841041108208844224224928141124928924a24a24a24a2894f73be1)],
    [(3492,0x3b6db6db6c8208208205028140a05025040a08208908940a08924a21828944944a2512f6bbe0)],
    [(3880,0xedb6db6d9028125024928124924924924940940a08844928208a05128241128944a4f67bde)],
    [(4268,0x3b6db6db624924924921121121121121124924925028844941124a24a24a25128a2f5fbdd)],
    [(4656,0x1db6db6d8224221041105041040a08208221121128141124a08941144944a2522f57bdb)],
    [(5044,0x76db6db641040a04a04925024924a04940a0820892504112822512512894512f4fbda)],
    [(5432,0x1db6db6d8924924924844908908921124924928208925044a08944a24b08a2f47bd8)],
    [(5820,0x76db6db621108841041040a08141028841124924a2114112512514184894f3fbd6)],
    [(4035,0x1db6db6d904094092492502490c124924a08208928208a08a0904824512f33bd4),(6208,0x25025024940925024a05041044924a2120512892894512912f33bd4)],
    [(600,0x76db6db624908921108841108208844224928144925125048928a28a2f27bd1),(6596,0x1db6db6d9108208205025025025024925041125044944a0c228a2522f27bd1)],
    [(3492,0x3b6db6db041028128124a0492494094104112504120894184514512f1bbcf),(6984,0x20a04a04a04928128140a2112494112512512514512912f1bbcf)],
    [(3686,0xedb6db6c4924224844208841108844924941124a24a0c228a2584f0fbcc),(7372,0x844844841108844224224a05044944241144a2514894f0fbcc)],
    [(3880,0x76db6db041028128124924928124a08208941125061144a44a4effbc8),(7760,0x4a04924924924940928208924a08a08a09128a28a4effbc8)],
    [(600,0x1db6db6c4844844208828208208221124a0892892894514522eebbc4),(8148,0x76db6db208140925024828208844928224a09045144a44b2eebbc4)],
    [(2987,0xedb6db604940921124844908924928208941208a25148a2ed7bc0),(8536,0x4224221108221121124941124a0c225144a4522ed7bc0)],
    [(2986,0x3b6db6d8208140940924924928128224941208a2522592ebfbbb),(8533,0x24924224844921128128845044a2514514522ebfbbb)],
    [(2600,0x1db6db6c4841041025024a04a08224928928a2522524ea7bb5),(8145,0x940844924844924a0510904494512914522ea3bb5)],
    [(2600,0xedb6db624841040a05025028208928925145148a2e83bae),(7757,0x4924924224844928144928308a28a2922e83bae)],
    [(2579,0x76db6db121105028124a04a08224a24a4186516e5fba5),(7369,0x28908841044224925044a25145148b2e5bba5)],
    [(600,0x3b6db6db6db6c1024920924921108a0896124d63b6e),(6981,0xedb6db64094092502504112822894522916e2fb9b)],
    [(695,0x76db6db6db6d804020482490892516befb1a),(6593,0xedb6db22104102822112822830922916df3b8e)],
    [(6205,0x76db6d8208140a08224941848a2ca6da7b7d)],
    [(1107,0x7000),(5817,0x3b6d892112112494122516524d3fb67)],
    [(2015,0x1db6db02090482104112af7ae3),(5429,0x4205025041209148b4cb3b48)],
    [(2100,0xedb000),(5041,0x4208141048248b4bdfb19)],
    [(4653,0x90884494526a7faca)],
    [(4265,0x5024a47a7a26)]] (by decide +kernel)
private theorem pq80_1 : plan80.DiagStamped 13177 13364 0 :=
  Page.DiagStamped.packT101 187 [
    [(3892,0x1)]] (by decide +kernel)
theorem audit80 : plan80.Stamped 0 plan80.stop 31582490715191255229583476 :=
  Page.Stamped.diag (Page.DiagStamped.append pq80_0 pq80_1) (by decide +kernel)

def plan81 : Page := ⟨52000,17068,367221,2,2,38948416,1081,46526,3024,12,2,281,230,10401⟩
private theorem pq81_0 : plan81.DiagStamped 0 13129 29229362745293226282051706 :=
  Page.DiagStamped.packT101 387 [
    [(387,0x1db6db221028128124a05044928308a28a48b2934f6bbe3)],
    [(774,0x3b6db625024844908921205044a2514832924926f67be2)],
    [(1161,0x76db6c422104102814104492894186194596598f63be1)],
    [(1548,0xedb6d9028124924924928224a0c30c32924996f5bbe0)],
    [(1935,0x1db6db124844208208224928244948a48b2cb6f57bdf)],
    [(2322,0x3b6db041024a04924928208a24a4514924934f4fbde)],
    [(2709,0x3b6db140dfa2484104110892822894524594d24f47bdd)],
    [(3096,0xedb6c8205024924925044928a29145a4934f3fbdb)],
    [(3483,0x1db6d892484420820822504512c32924cc2f37bda)],
    [(967,0x3b6db04092492492492886114524532d34f2fbd8),(3870,0xedb621104908221128241225949249b4f2fbd8)],
    [(638,0xedb624841040940a21144948a45a30b6f27bd6),(4257,0xedb6c8124924908924928a2914932d36f27bd6)],
    [(696,0x1db6c8124844221124944a28b0d249b4f1bbd4),(4644,0x3b6d8908128124908a09064b2996944f1bbd4)],
    [(754,0x3b6d820812492492504512914924a18f13bd2),(5031,0x76db124208140224945065165349a8f13bd2)],
    [(812,0x76db108840a04941124a44b2924d36f07bd0),(5418,0xedb64084480890c14512916596d28f07bd0)],
    [(870,0xedb624924205041125144a4932d36efbbce),(5805,0x1db6c0924044924a0912916534d34ef7bce)],
    [(928,0x1db6c812484420892512914924da6eebbcb),(6192,0x76db104924924945064a65349b6eebbcb)],
    [(600,0x3b6d9024924224228241945a4da6edbbc8),(6579,0x76db108204924844948b0d349b6edbbc8)],
    [(600,0x76db640924908924a28a2cb4d36ecbbc5),(6966,0x1db621040924208945245a512aecbbc4)],
    [(600,0x1db6c8124844224a0c329349b6eb7bc1),(7353,0x1db6c41286af44825128b2934da8eb7bc1)],
    [(600,0x3b6d8924908208941945a4da8ea3bbd),(7740,0x76db204920924948968b69c4e9fbbd)],
    [(600,0x76db124828140a25229269b8e8bbb8),(8127,0x76db124843ef941128a4926a36e87bb8)],
    [(600,0x1db624124924928a2996a28e6fbb3),(8514,0x3b6c420410892914926db8e6bbb2)],
    [(2994,0x1db6c826f44204a0906534a2ae4fbac),(8555,0x92112120912d26db8e4bbac)],
    [(2858,0x76db10490822186525146e27ba5),(8168,0x140224928a2cb69c8e27ba5)],
    [(2600,0x1db620921108948b4d48dffb9d),(7781,0x2490884824926a3adfbb9c)],
    [(600,0x1db6c824724824925249b8d97b88),(7394,0x3b6d813725025148b6a3adc7b92)],
    [(600,0x76db6d810113ce8229aac93b53),(7007,0x1db64092822ca6a48d87b86)],
    [(662,0xedb6db10f5c00124a9faec),(6620,0x76d8921129269d8d37b76)],
    [(6233,0xedb041045189cacd3b62)],
    [(5846,0x76c8124b49d8c4fb48)],
    [(5459,0x7124a2dbab9bb24)],
    [(5072,0x28065baa93aee)],
    [(4685,0x121a88e3a95)],
    [(4298,0x8659f9e4)]] (by decide +kernel)
private theorem pq81_1 : plan81.DiagStamped 13129 13364 0 :=
  Page.DiagStamped.packT101 235 [
    [(3940,0x1)]] (by decide +kernel)
theorem audit81 : plan81.Stamped 0 plan81.stop 29232222787249728418192526 :=
  Page.Stamped.diag (Page.DiagStamped.append pq81_0 pq81_1) (by decide +kernel)

def plan430 : Page := ⟨75000,24618,494200,1,1,38951316,1512,48284,3000,21,8,500,410,15001⟩
private theorem pq430_0 : plan430.DiagStamped 0 18786 207589053026804066641736960 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x7608128c72b18ed47b84eec7bd4)],
    [(6800,0xec0845b6a97aececbbb6bee7fbcb)],
    [(10200,0x7621152aacebefb45ee1bbbc)],
    [(13600,0xec127a0e247eaa7b06ed6fba2)],
    [(11019,0x1c01883fa8dec13b6e)],
    [(7619,0x4908e78fab4)]] (by decide +kernel)
private theorem pq430_1 : plan430.DiagStamped 18786 19275 0 :=
  Page.DiagStamped.packT101 489 [
    [(5833,0x1)]] (by decide +kernel)
theorem audit430 : plan430.Stamped 0 plan430.stop 212405891777056533734400000 :=
  Page.Stamped.diag (Page.DiagStamped.append pq430_0 pq430_1) (by decide +kernel)

def plan388 : Page := ⟨88021,28892,520000,5,5,36827741,1512,48284,3000,35,8,704,578,17605⟩
private theorem pq388_0 : plan388.DiagStamped 0 21302 376884895229172839346658256 :=
  Page.DiagStamped.packT101 4261 [
    [(4261,0x1db601025065a725ae5bbb8)],
    [(8522,0x76d8040949392b48ede3ba2)],
    [(12783,0xed81bf4327a2946b1fb0aed23b7f)],
    [(16110,0x760095229eebcfb41)],
    [(11849,0x76087c2a8ebab4)]] (by decide +kernel)
private theorem pq388_1 : plan388.DiagStamped 21302 22622 0 :=
  Page.DiagStamped.packT101 1320 [
    [(7591,0x1)]] (by decide +kernel)
theorem audit388 : plan388.Stamped 0 plan388.stop 384439817011201980406805504 :=
  Page.Stamped.diag (Page.DiagStamped.append pq388_0 pq388_1) (by decide +kernel)

def plan85 : Page := ⟨52000,17068,340756,6,6,38936816,1081,46526,3024,16,2,397,327,10401⟩
private theorem pq85_0 : plan85.DiagStamped 0 12878 25695629080306900942720820 :=
  Page.DiagStamped.packT101 477 [
    [(477,0x3b6db6d892492422104110892492894122514592cb2f27bd4)],
    [(954,0xedb6db108140928124924928224945048a28b28b4f1fbd2)],
    [(1431,0x1db6db6c4224841040a08221125125064a2922ca6f13bcf)],
    [(1908,0x76db6d8a0492492484492494112520912ca2d16f07bcd)],
    [(2385,0xedb6db121041024940928144928945148a4924ef7bca)],
    [(2862,0x3b6db6c492422102820822494494522594926eebbc7)],
    [(3339,0xedb6d9024924844224225044948328a6532ed7bc4)],
    [(3816,0x1db6db608140924224925044948948a6534ec7bc0)],
    [(4293,0x76db6c4208124924a04a09045148a6534eb3bbc)],
    [(4770,0x1db6db10820502492504494512ca4996e9fbb8)],
    [(5247,0x3b6db608840940924a0892906524926e87bb3)],
    [(5724,0xedb6d9108124924a05125228b2d26e6bbad)],
    [(6201,0x3b6db105024908924a24a4524998e4fba7)],
    [(600,0xedb6c092484104424122594d26e2bba0),(6678,0x1db6d8204924044a0c248b2d36e2bba0)],
    [(3577,0x1db6d8908204925044a28b2d28e07b98),(7155,0x124924928225148b2da6e03b98)],
    [(3816,0x76db608108841045064b2d28ddbb8f),(7632,0x28204a0512514596936dd7b8f)],
    [(4054,0x1db6d8204921124a28a4d26da7b85),(8109,0x908140a25129265b6da3b84)],
    [(3005,0x76db040924908a0c96936d6bb78),(8586,0x10812814122594da6d67b78)],
    [(2969,0x1db6c412104112524936d27b6a),(8483,0x4921124a2594d44d1fb69)],
    [(2802,0x76db12092486122d28cd3b58),(8006,0x124924a0c969b6ccbb57)],
    [(2600,0xedb6c4124921945b6c6bb42),(7529,0x484112524944c63b42)],
    [(7052,0x76d8808124a29a6bebb27)],
    [(6575,0x1db6c0824928a6b3fb04)],
    [(6098,0x1db028148c4a63ad5)],
    [(5621,0x1d884526933a93)],
    [(5144,0x10514767a2f)],
    [(4667,0x9045b983)]] (by decide +kernel)
private theorem pq85_1 : plan85.DiagStamped 12878 13364 0 :=
  Page.DiagStamped.packT101 486 [
    [(4191,0x1)]] (by decide +kernel)
theorem audit85 : plan85.Stamped 0 plan85.stop 25699141336895196848581476 :=
  Page.Stamped.diag (Page.DiagStamped.append pq85_0 pq85_1) (by decide +kernel)

def plan87 : Page := ⟨52000,17068,335793,8,8,38931016,1081,46526,3024,17,3,395,325,10401⟩
private theorem pq87_0 : plan87.DiagStamped 0 12777 26329183780393476154890018 :=
  Page.DiagStamped.packT101 474 [
    [(474,0x76db6c8124844221128245149349b6f0bbd2)],
    [(948,0x1db6d8204924224925129149969b8effbcf)],
    [(1422,0x3b6db108124924241128a4933136eefbcd)],
    [(1896,0x76db608204924924a28a4925136edfbca)],
    [(2370,0xedb6c8828121125048965a4db6ecfbc7)],
    [(2844,0x1db6d8904924844a0916526daaebfbc3)],
    [(3318,0x76db208108844244a2d24e28eabbc0)],
    [(3792,0xedb60492102822514996db6e93bbc)],
    [(4266,0xedb640c7a08124944965989c6e7bbb7)],
    [(4740,0x3b6d9040841124a48b5148e63bb2)],
    [(782,0x76db021024941145a514ae47bac),(5214,0x1db62412014514928a3ae43bac)],
    [(5688,0x1db6c4920a08945a4e38e23ba6)],
    [(4005,0x3b6d812484114534dc8dffb9f),(6162,0x840a2186536a56dfbb9f)],
    [(6636,0x76db104208244b6a3add7b97)],
    [(3555,0x76db20abd104a2526a48da7b8e),(7110,0x20844a2926dd8da3b8e)],
    [(3323,0x3b6c4824228a6a3ad73b84),(7584,0x2812824928e32eed6fb83)],
    [(3323,0x3b6c827740928986b8d33b78),(8058,0x82814596ddad2fb77)],
    [(3323,0xedb02404514dcacefb6a),(8532,0x824309a55b04ece7b69)],
    [(2987,0x3b62084114a48c97b59),(8537,0x2812524e4ac8fb58)],
    [(2822,0x76d8804a2dbac33b45),(8063,0x100fd10c36e2cbec2bb44)],
    [(2600,0xedb1042263abbbb2d),(7589,0x10824d5abafb2c)],
    [(7115,0x3b600925b8b23b0f)],
    [(6641,0x3b6c11f908b8a5fae7)],
    [(6167,0x3b625aa953ab2)],
    [(5693,0x1c0b67f7a6b)],
    [(5219,0x945fba01)],
    [(4745,0x102c3952)]] (by decide +kernel)
private theorem pq87_1 : plan87.DiagStamped 12777 13364 0 :=
  Page.DiagStamped.packT101 587 [
    [(4292,0x1)]] (by decide +kernel)
theorem audit87 : plan87.Stamped 0 plan87.stop 26329231956887248857320355 :=
  Page.Stamped.diag (Page.DiagStamped.append pq87_0 pq87_1) (by decide +kernel)

def plan438 : Page := ⟨75000,24618,430295,9,9,38928116,1512,48284,3000,34,8,682,560,15001⟩
private theorem pq438_0 : plan438.DiagStamped 0 17508 162824302934519582503162832 :=
  Page.DiagStamped.packT101 3502 [
    [(3502,0x1db60412506d48c8fb55ee0bbaa)],
    [(7004,0x1db020945c6b8bb21ed6bb8e)],
    [(10506,0x1db001252ad0ec73b61)],
    [(14008,0xec04e746a48eabfb10)],
    [(10611,0xec05784743a64)]] (by decide +kernel)
private theorem pq438_1 : plan438.DiagStamped 17508 19275 0 :=
  Page.DiagStamped.packT101 1767 [
    [(7111,0x1)]] (by decide +kernel)
theorem audit438 : plan438.Stamped 0 plan438.stop 169433337687875729061087360 :=
  Page.Stamped.diag (Page.DiagStamped.append pq438_0 pq438_1) (by decide +kernel)

def plan494 : Page := ⟨37000,12145,243805,1,2,45049679,1512,48284,3000,11,4,370,304,7401⟩
private theorem pq494_0 : plan494.DiagStamped 0 9169 5478387133993167024642024 :=
  Page.DiagStamped.packT101 1834 [
    [(1834,0xec0908b51557acb7b68ee6fbc6)],
    [(3668,0x3b004a522b1ebf7b43ee07bb6)],
    [(5502,0x1c0066a57eacfb0aed6bb9e)],
    [(6644,0xec0388dbaa8ec4bb71)],
    [(4810,0x76127e1d3e9c7b06)]] (by decide +kernel)
private theorem pq494_1 : plan494.DiagStamped 9169 9509 0 :=
  Page.DiagStamped.packT101 340 [
    [(2977,0x1)]] (by decide +kernel)
theorem audit494 : plan494.Stamped 0 plan494.stop 5687709529840672135308000 :=
  Page.Stamped.diag (Page.DiagStamped.append pq494_0 pq494_1) (by decide +kernel)

def plan441 : Page := ⟨75000,24618,400473,12,12,38919416,1512,48284,3000,37,8,751,616,15001⟩
private theorem pq441_0 : plan441.DiagStamped 0 16948 152064822087412262428787584 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x1db6c410822945634dedebba2)],
    [(6800,0x1db604828b56b14ed37b81)],
    [(10200,0x1db0042522baec1bb4c)],
    [(13600,0x1d8009a23ea2faee)],
    [(11019,0x1d83674657a2a)]] (by decide +kernel)
private theorem pq441_1 : plan441.DiagStamped 16948 19275 0 :=
  Page.DiagStamped.packT101 2327 [
    [(7671,0x1)]] (by decide +kernel)
theorem audit441 : plan441.Stamped 0 plan441.stop 161307106728393641612354112 :=
  Page.Stamped.diag (Page.DiagStamped.append pq441_0 pq441_1) (by decide +kernel)

def plan93 : Page := ⟨52000,17068,251431,15,16,38907816,1081,46526,3024,22,4,438,360,10401⟩
private theorem pq93_0 : plan93.DiagStamped 0 11762 19742565509841033390039940 :=
  Page.DiagStamped.packT101 535 [
    [(535,0x76db6c482492492522928646e97bbd)],
    [(1070,0xedb6d8124828141865289bae7fbb8)],
    [(1605,0x3b6db108108844a2934dc8e5fbb2)],
    [(2140,0x76db624824924965251c8e3fbac)],
    [(2675,0xedb6c090492494918a3ae1bba5)],
    [(3210,0x3b6d812092114526a48df3b9e)],
    [(3745,0x76db608041048a6dc8dc3b95)],
    [(4280,0xedb6c0824928a6a48d8fb8b)],
    [(722,0x1db6c090812926e326ed57b7f),(4815,0x3b6d812377928b51dad4fb7f)],
    [(5350,0x3b6d812092534e311ed13b72)],
    [(5885,0x1db6241051664acc3b63)],
    [(4173,0x3b6c0808249cac67b51),(6420,0x24129255ad8ec5fb50)],
    [(6955,0x3b6d8104a31abdebffb3c)],
    [(3745,0x1db6009294ab83b24),(7490,0x825152291eb73b22)],
    [(4012,0xedb02de412d26beaefb06),(8025,0x4929daadbb04)],
    [(8560,0x3b6c03c740c8a3bae2)],
    [(8509,0xed809720a6963ab7)],
    [(7974,0x1db002e418863a81)],
    [(7439,0x76d80471fa3e)],
    [(2416,0x1db005879e8),(6904,0x41bf65579e3)],
    [(6369,0x76032f96f)],
    [(5834,0x1c0438cf)]] (by decide +kernel)
private theorem pq93_1 : plan93.DiagStamped 11762 13364 0 :=
  Page.DiagStamped.packT101 1602 [
    [(5307,0x1)]] (by decide +kernel)
theorem audit93 : plan93.Stamped 0 plan93.stop 19742735268100885675362048 :=
  Page.Stamped.diag (Page.DiagStamped.append pq93_0 pq93_1) (by decide +kernel)

def plan461 : Page := ⟨75000,24618,393262,80,80,38722216,1512,48284,3000,118,8,246,616,4916⟩
private theorem pq461_0 : plan461.DiagStamped 0 10103 196922335525168876172652672 :=
  Page.DiagStamped.packT101 2526 [
    [(2526,0x76db6db02482490492422112830bbfb0b)],
    [(5052,0x3b6db6d890490484092504a6fabd)],
    [(7578,0xedb6db6412392090484857a40)],
    [(10103,0xedb6c1024e3977)]] (by decide +kernel)
private theorem pq461_1 : plan461.DiagStamped 10103 14767 0 :=
  Page.DiagStamped.packT101 4664 [
    [(14516,0x1)]] (by decide +kernel)
private theorem pq461_2 : plan461.DiagStamped 14767 19275 0 :=
  Page.DiagStamped.packT101 4508 [
    []] (by decide +kernel)
theorem audit461 : plan461.Stamped 0 plan461.stop 205275927320304347481458176 :=
  Page.Stamped.diag (Page.DiagStamped.append pq461_0 (Page.DiagStamped.append pq461_1 pq461_2)) (by decide +kernel)

def plan63 : Page := ⟨75000,24618,272662,21,24,36068649,1081,46526,3024,50,6,563,534,12984⟩
private theorem pq63_0 : plan63.DiagStamped 0 14793 80204005685978057656836792 :=
  Page.DiagStamped.packT101 673 [
    [(673,0x3b6db6c092102490c145245b4da3b84)],
    [(1346,0x76db6d892092104112592d98d7bb7b)],
    [(2019,0x1db6db10484092494194936d4bb71)],
    [(2692,0x1db6db6041d024204a0914936d17b66)],
    [(3365,0xedb6d8908041044a45b6cdfb5a)],
    [(4038,0x1db6db024124208a29a6c9fb4d)],
    [(4711,0x76db604821041145b4c57b3e)],
    [(5384,0xedb6d882102494928c0bb2d)],
    [(6057,0xedb6d904de8040a2926bafb1a)],
    [(6730,0x76db604820a2598b4bb04)],
    [(7403,0x76db620e7a00a08b4ad7aec)],
    [(8076,0x3b6db02090916a53acf)],
    [(8749,0x1db6d8860e871741249bbaae)],
    [(9422,0x1db6c01043290ba88)],
    [(10095,0x3b6db0042283fa5b)],
    [(10768,0x76db6008274fa26)],
    [(11441,0xedb6006cf46379e7)],
    [(12114,0x1db6c43af24e399b)],
    [(12505,0x76db066e34793e)],
    [(11832,0x1db6c1678d2)],
    [(11159,0xedb045)],
    [(10486,0x3b000)]] (by decide +kernel)
private theorem pq63_1 : plan63.DiagStamped 14793 18801 0 :=
  Page.DiagStamped.packT101 4008 [
    [(9826,0x1)]] (by decide +kernel)
private theorem pq63_2 : plan63.DiagStamped 18801 19275 0 :=
  Page.DiagStamped.packT101 474 [
    []] (by decide +kernel)
theorem audit63 : plan63.Stamped 0 plan63.stop 80346565443054822360477384 :=
  Page.Stamped.diag (Page.DiagStamped.append pq63_0 (Page.DiagStamped.append pq63_1 pq63_2)) (by decide +kernel)

def plan62 : Page := ⟨75000,24618,324468,19,20,36080249,1081,46526,3024,37,5,762,625,15001⟩
private theorem pq62_0 : plan62.DiagStamped 0 16468 122033561962192692733600620 :=
  Page.DiagStamped.packT101 915 [
    [(915,0x76db6d902420812492820c30ca65b4e87bb5)],
    [(1830,0x1db6db62102490820822894532d34e63bae)],
    [(2745,0x76db6d8920a0422486114524d36e3bba5)],
    [(3660,0x1db6db624904924924a45169a8e0fb9c)],
    [(4575,0x76db6d8041008908a2524d36dd7b91)],
    [(5490,0x1db6db620921028225949b6d9bb85)],
    [(6405,0xedb6d8840908848a2db4d4fb76)],
    [(7320,0x3b6db024121044a4cc6cfbb64)],
    [(8235,0xedb6c412092512d44c93b4f)],
    [(9150,0x1db6d80af2412494944c17b35)],
    [(10065,0x3b6db01fe849f4092cb6b83b16)],
    [(10980,0x3b6db004144b6acbaef)],
    [(11895,0xedb6c0105249e3abe)],
    [(12724,0x3b6db004948bfa7f)],
    [(11809,0xedb002fba274ba2e)],
    [(10894,0x3b6c083825679c3)],
    [(9979,0xedb03be2d7932)],
    [(9064,0x1db058)]] (by decide +kernel)
private theorem pq62_1 : plan62.DiagStamped 16468 19275 0 :=
  Page.DiagStamped.packT101 2807 [
    [(8151,0x1)]] (by decide +kernel)
theorem audit62 : plan62.Stamped 0 plan62.stop 122447960055408471218853540 :=
  Page.Stamped.diag (Page.DiagStamped.append pq62_0 pq62_1) (by decide +kernel)

def plan417 : Page := ⟨88021,28892,428750,69,70,36639241,1512,48284,3000,125,8,389,903,6214⟩
private theorem pq417_0 : plan417.DiagStamped 0 12423 473384101255597638065620000 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x1db6db6d8124840921040924940a2514c3fb26)],
    [(6800,0x1db6db6d902fe812102420814120ad3ad3)],
    [(10200,0x3b6db6d89010c8e812d3c14863a44)],
    [(12423,0x76c0a040393f)]] (by decide +kernel)
private theorem pq417_1 : plan417.DiagStamped 12423 17553 0 :=
  Page.DiagStamped.packT101 5130 [
    [(16470,0x1)]] (by decide +kernel)
private theorem pq417_2 : plan417.DiagStamped 17553 22622 0 :=
  Page.DiagStamped.packT101 5069 [
    []] (by decide +kernel)
theorem audit417 : plan417.Stamped 0 plan417.stop 485902941879170642769242832 :=
  Page.Stamped.diag (Page.DiagStamped.append pq417_0 (Page.DiagStamped.append pq417_1 pq417_2)) (by decide +kernel)

def plan405 : Page := ⟨88021,28892,320000,25,28,36761041,1512,48284,3000,72,8,800,903,12800⟩
private theorem pq405_0 : plan405.DiagStamped 0 15727 255921090706321483160491712 :=
  Page.DiagStamped.packT101 3932 [
    [(3932,0x3b6db62092102492522934cebb5b)],
    [(7864,0xedb6d8824108861a4b9fb14)],
    [(11796,0x76db6008211695ba94)],
    [(15727,0xedb6057c41f24e7995)]] (by decide +kernel)
private theorem pq405_1 : plan405.DiagStamped 15727 20846 0 :=
  Page.DiagStamped.packT101 5119 [
    [(13166,0x1)]] (by decide +kernel)
private theorem pq405_2 : plan405.DiagStamped 20846 22622 0 :=
  Page.DiagStamped.packT101 1776 [
    []] (by decide +kernel)
theorem audit405 : plan405.Stamped 0 plan405.stop 266274498335768238014054400 :=
  Page.Stamped.diag (Page.DiagStamped.append pq405_0 (Page.DiagStamped.append pq405_1 pq405_2)) (by decide +kernel)

def plan134 : Page := ⟨88021,28892,510000,7,7,36821941,1081,46614,2847,40,8,1004,824,17605⟩
private theorem pq134_0 : plan134.DiagStamped 0 20787 258593222777896949040087480 :=
  Page.DiagStamped.packT101 1386 [
    [(1386,0x76d820e3d105129971dae1fba9)],
    [(2772,0x1db2079d02494534ecadf3ba1)],
    [(4158,0x76c092094526e5adc3b98)],
    [(5544,0xedb124141971dad8bb8e)],
    [(6930,0x1db62092516e5ad4bb82)],
    [(8316,0x3b624141352306ed03b74)],
    [(9702,0x76c4124a722eaeca7b63)],
    [(1200,0x76c48b5e8971ac9ec3fb4f),(11088,0x3b6091c4af28c69e7ac5ec33b4e)],
    [(6237,0x3b022d3a29dabbbb36),(12474,0x108972a9cebafb35)],
    [(6930,0xed8809cab1bb17),(13860,0x104b4837a6aeb0bb15)],
    [(5261,0xed8029a34ea53aef),(15033,0x2083a2e22bea3faed)],
    [(13647,0x3b032e42a94babb)],
    [(12261,0x76021ba67e7a73)],
    [(10875,0x1d81c785b3a04)],
    [(9489,0x1c26b956)]] (by decide +kernel)
private theorem pq134_1 : plan134.DiagStamped 20787 22622 0 :=
  Page.DiagStamped.packT101 1835 [
    [(8106,0x1)]] (by decide +kernel)
theorem audit134 : plan134.Stamped 0 plan134.stop 258641662950334575127723904 :=
  Page.Stamped.diag (Page.DiagStamped.append pq134_0 pq134_1) (by decide +kernel)

def plan506 : Page := ⟨37000,12145,158946,49,56,44893079,1512,48284,3000,45,8,203,380,3244⟩
private theorem pq506_0 : plan506.DiagStamped 0 5278 4213369585729554742054720 :=
  Page.DiagStamped.packT101 1440 [
    [(1440,0xedb01ee0008b8b1fb0f)],
    [(2880,0x3b6c0bf804ffb4963ab4)],
    [(4320,0x3b6091c5df26a3a20)],
    [(5278,0xec133903)]] (by decide +kernel)
private theorem pq506_1 : plan506.DiagStamped 5278 7695 0 :=
  Page.DiagStamped.packT101 2417 [
    [(6868,0x1)]] (by decide +kernel)
private theorem pq506_2 : plan506.DiagStamped 7695 9509 0 :=
  Page.DiagStamped.packT101 1814 [
    []] (by decide +kernel)
theorem audit506 : plan506.Stamped 0 plan506.stop 4427361997876026219640320 :=
  Page.Stamped.diag (Page.DiagStamped.append pq506_0 (Page.DiagStamped.append pq506_1 pq506_2)) (by decide +kernel)

def plan135 : Page := ⟨88021,28892,507500,8,8,36819041,1081,46614,2847,40,6,1211,994,17605⟩
private theorem pq135_0 : plan135.DiagStamped 0 20724 271060161962504570327808720 :=
  Page.DiagStamped.packT101 1727 [
    [(1727,0xedb62804420504512cb49b8e53bac)],
    [(3454,0x3b6d8920a0492830cb49c6e1fba2)],
    [(5181,0x76db041a3a2102892ca5138de3b96)],
    [(6908,0x3b6d9021028228a69c6d9bb88)],
    [(8635,0xedb620924848a4daad47b77)],
    [(7073,0x76d8824208a4d46cd7b61),(10362,0x824928b4a3acd3b60)],
    [(7073,0x1db620841149b8c4fb45),(12089,0x24144a6648c47b44)],
    [(6908,0x76d8104a0d38b9fb21),(13816,0x92122db8b93b20)],
    [(5276,0x3b604128b8ab3af0),(15077,0x28145c8aa3aee)],
    [(13350,0xed880518967aaa)],
    [(11623,0x3b622c7a2777a41)],
    [(9896,0x76240b988)]] (by decide +kernel)
private theorem pq135_1 : plan135.DiagStamped 20724 22622 0 :=
  Page.DiagStamped.packT101 1898 [
    [(8169,0x1)]] (by decide +kernel)
theorem audit135 : plan135.Stamped 0 plan135.stop 271068939076469046362356416 :=
  Page.Stamped.diag (Page.DiagStamped.append pq135_0 pq135_1) (by decide +kernel)

def plan139 : Page := ⟨88021,28892,470000,12,12,36807441,1081,46614,2847,43,9,1215,997,17605⟩
private theorem pq139_0 : plan139.DiagStamped 0 19983 276960375538252051082261256 :=
  Page.DiagStamped.packT101 1666 [
    [(1666,0x1db62410822926e5ae17ba9)],
    [(3332,0x1db620204945a92349eddbb9e)],
    [(4998,0x76d810492928eb32ed93b91)],
    [(6664,0x1db104128b56316ed3bb80)],
    [(8330,0x3b6c41212722f4eccfb6c)],
    [(9996,0x76c043904a4eacbec4bb53)],
    [(11662,0x1db1125c94aa97eba3b33)],
    [(13328,0x76c039f25baac7b0a)],
    [(5247,0x1db04be43a9abad2),(14994,0x40f7499f1e98facf)],
    [(4864,0x76029c08823a84),(13899,0x4aa7fba80)],
    [(12233,0x3b005efa11)],
    [(2352,0x1db0ab),(10567,0x1c233952)]] (by decide +kernel)
private theorem pq139_1 : plan139.DiagStamped 19983 22622 0 :=
  Page.DiagStamped.packT101 2639 [
    [(8910,0x1)]] (by decide +kernel)
theorem audit139 : plan139.Stamped 0 plan139.stop 276979034346581829388241160 :=
  Page.Stamped.diag (Page.DiagStamped.append pq139_0 pq139_1) (by decide +kernel)

def plan463 : Page := ⟨75000,24618,420070,91,100,48989430,1512,48284,3000,126,8,385,1026,4617⟩
private theorem pq463_0 : plan463.DiagStamped 0 9512 213899282117083675475761856 :=
  Page.DiagStamped.packT101 3171 [
    [(3171,0xedb6db6c102102482812492512b23ae5)],
    [(6342,0xedb6db6009c92090482814927a6e)],
    [(9512,0x1db6db10504583998)]] (by decide +kernel)
private theorem pq463_1 : plan463.DiagStamped 9512 14618 0 :=
  Page.DiagStamped.packT101 5106 [
    [(14618,0x1)]] (by decide +kernel)
private theorem pq463_2 : plan463.DiagStamped 14618 19275 0 :=
  Page.DiagStamped.packT101 4657 [
    []] (by decide +kernel)
theorem audit463 : plan463.Stamped 0 plan463.stop 217633643675752052919073248 :=
  Page.Stamped.diag (Page.DiagStamped.append pq463_0 (Page.DiagStamped.append pq463_1 pq463_2)) (by decide +kernel)

def plan99 : Page := ⟨52000,17068,190523,33,40,38838216,1081,46526,3024,45,8,425,629,5774⟩
private theorem pq99_0 : plan99.DiagStamped 0 8474 18175589872754635941543400 :=
  Page.DiagStamped.packT101 707 [
    [(707,0x76db1040249663acdfb68)],
    [(1414,0xedb604104a4dae7ec87b56)],
    [(2121,0x3b6d8100849b8c1bb42)],
    [(2828,0x3b6c40a7e89bf45b8b9fb29)],
    [(3535,0xedb10abc0252ab0fb0c)],
    [(4242,0x1db6c11b820b6a5bae8)],
    [(4949,0x76d808fe0a4983abc)],
    [(5656,0x76d8107107c8487ba85)],
    [(6363,0x1db007e072f272fa3f)],
    [(7070,0xed8177653b9dd)],
    [(7777,0x7602fb964)],
    [(8474,0x3b0bd)]] (by decide +kernel)
private theorem pq99_1 : plan99.DiagStamped 8474 11421 0 :=
  Page.DiagStamped.packT101 2947 [
    [(8595,0x1)]] (by decide +kernel)
private theorem pq99_2 : plan99.DiagStamped 11421 13364 0 :=
  Page.DiagStamped.packT101 1943 [
    []] (by decide +kernel)
theorem audit99 : plan99.Stamped 0 plan99.stop 18262372661102818587721432 :=
  Page.Stamped.diag (Page.DiagStamped.append pq99_0 (Page.DiagStamped.append pq99_1 pq99_2)) (by decide +kernel)

def plan76 : Page := ⟨75000,24618,390969,79,79,35909149,1081,46526,3024,105,16,412,1027,4949⟩
private theorem pq76_0 : plan76.DiagStamped 0 10954 208062084093261766189473088 :=
  Page.DiagStamped.packT101 913 [
    [(913,0xedb6031d080e475740228c6c4bb44)],
    [(1826,0x1db600020208c6bebb30)],
    [(2739,0xedb6071c81d5c92198b7fb1a)],
    [(3652,0x3b6d806ae0804b6affaff)],
    [(4565,0x3b6c07b860e475720a6a6bae0)],
    [(4382,0x76d80770abc0e9e4869bbabb),(5478,0x3b128c6987ab6)],
    [(6391,0xedb02ee068f05ef9d2e8afa88)],
    [(7304,0x1db6081ca67a7a51)],
    [(8217,0xed824667a0d)],
    [(9130,0x3b204db9b9)],
    [(10043,0x7027e2e794d)],
    [(10954,0x20638bf)]] (by decide +kernel)
private theorem pq76_1 : plan76.DiagStamped 10954 14784 0 :=
  Page.DiagStamped.packT101 3830 [
    [(13665,0x1)]] (by decide +kernel)
private theorem pq76_2 : plan76.DiagStamped 14784 19275 0 :=
  Page.DiagStamped.packT101 4491 [
    []] (by decide +kernel)
theorem audit76 : plan76.Stamped 0 plan76.stop 208104687221331429613598176 :=
  Page.Stamped.diag (Page.DiagStamped.append pq76_0 (Page.DiagStamped.append pq76_1 pq76_2)) (by decide +kernel)

def plan336 : Page := ⟨52000,17068,342646,1,1,40828628,1081,48254,2760,15,8,986,809,10401⟩
private theorem pq336_0 : plan336.DiagStamped 0 12973 28510251321047973235979968 :=
  Page.DiagStamped.packT101 1298 [
    [(1298,0x7032e4a88cba95ebcfb49ee53bce)],
    [(2596,0xec11682ba74eb67b36ee23bc8)],
    [(3894,0x1c041f4ea4deaebb20edebbc1)],
    [(5192,0x381af2a21eea57b05eda3bb9)],
    [(6490,0x7058e99e4e99bae2ed4bbad)],
    [(7788,0x1c499ae8abab5ecd3b9e)],
    [(9086,0x3b16767a77ec2bb88)],
    [(7983,0x76259fa1deb33b67)],
    [(6685,0x3898ce993b2c)],
    [(5387,0x834e5bba9e)]] (by decide +kernel)
private theorem pq336_1 : plan336.DiagStamped 12973 13364 0 :=
  Page.DiagStamped.packT101 391 [
    [(4096,0x1)]] (by decide +kernel)
theorem audit336 : plan336.Stamped 0 plan336.stop 28694111470816368875708992 :=
  Page.Stamped.diag (Page.DiagStamped.append pq336_0 pq336_1) (by decide +kernel)

def plan118 : Page := ⟨37000,12145,134513,21,24,43061635,1081,46526,3024,24,4,494,469,6406⟩
private theorem pq118_0 : plan118.DiagStamped 0 7184 2234761012908763346052636 :=
  Page.DiagStamped.packT101 719 [
    [(719,0x1db6d8120844a663ad13b6f)],
    [(1438,0x76db620124a2dbac9fb58)],
    [(2157,0x1db6c4008149b8c0fb3c)],
    [(2876,0xedb100209aab5bb17)],
    [(3595,0x3b6c002528a73ae8)],
    [(4314,0xedb00116943aa9)],
    [(5033,0x1db602c3967b3a54)],
    [(5752,0x76d835f05879de)],
    [(6394,0x1db008e273932)],
    [(5675,0x1db029)]] (by decide +kernel)
private theorem pq118_1 : plan118.DiagStamped 7184 9276 0 :=
  Page.DiagStamped.packT101 2092 [
    [(4962,0x1)]] (by decide +kernel)
private theorem pq118_2 : plan118.DiagStamped 9276 9509 0 :=
  Page.DiagStamped.packT101 233 [
    []] (by decide +kernel)
theorem audit118 : plan118.Stamped 0 plan118.stop 2259031476073504772150184 :=
  Page.Stamped.diag (Page.DiagStamped.append pq118_0 (Page.DiagStamped.append pq118_1 pq118_2)) (by decide +kernel)

def plan305 : Page := ⟨75000,24618,447336,4,4,38942616,1081,48254,2760,27,10,1509,1239,15001⟩
private theorem pq305_0 : plan305.DiagStamped 0 18321 146481929917153288348362720 :=
  Page.DiagStamped.packT101 1833 [
    [(1833,0xec093925269afabbec1bb4cee2bbbe)],
    [(3666,0x3b02124907a98ebabb37edf3bb5)],
    [(5499,0xec014aa6eeb23b1dedabbab)],
    [(7332,0xec0eb849a3bea7fafded4fb9d)],
    [(9165,0x76013a9afad5ecdfb8c)],
    [(10998,0x76079ca88a7aa1ec4bb75)],
    [(12831,0x1c0d39674ba5beb7bb54)],
    [(11788,0x380ef05639f8ea4fb24)],
    [(9955,0xec28395de873ad3)],
    [(8122,0x1647ba28)]] (by decide +kernel)
private theorem pq305_1 : plan305.DiagStamped 18321 19275 0 :=
  Page.DiagStamped.packT101 954 [
    [(6298,0x1)]] (by decide +kernel)
theorem audit305 : plan305.Stamped 0 plan305.stop 151456792493832311355313200 :=
  Page.Stamped.diag (Page.DiagStamped.append pq305_0 pq305_1) (by decide +kernel)

def plan338 : Page := ⟨52000,17068,313107,3,3,40822828,1081,48254,2760,18,8,1047,859,10401⟩
private theorem pq338_0 : plan338.DiagStamped 0 12725 23497258585766278695448320 :=
  Page.DiagStamped.packT101 1440 [
    [(1440,0x1c014ea75eb53b2cedefbbb)],
    [(2880,0x1d802e248eac3b11eda7bb1)],
    [(4320,0x3b026212ea13af0ed4fba5)],
    [(5760,0x76019cfe937ac6ecdbb95)],
    [(7200,0x388a81fa90ec43b7f)],
    [(8640,0x7046a7a46eb6fb60)],
    [(8429,0x1c21daea37b31)],
    [(6989,0x1c15b92fe833adf)],
    [(5549,0x1c38fa21)]] (by decide +kernel)
private theorem pq338_1 : plan338.DiagStamped 12725 13364 0 :=
  Page.DiagStamped.packT101 639 [
    [(4344,0x1)]] (by decide +kernel)
theorem audit338 : plan338.Stamped 0 plan338.stop 23655080505198592662029568 :=
  Page.Stamped.diag (Page.DiagStamped.append pq338_0 pq338_1) (by decide +kernel)

def plan97 : Page := ⟨52000,17068,181484,25,28,38873016,1081,46526,3024,43,6,681,767,7260⟩
private theorem pq97_0 : plan97.DiagStamped 0 9039 11512251428220974246904000 :=
  Page.DiagStamped.packT101 1130 [
    [(1130,0x1db6d8024128165b6c7bb4b)],
    [(2260,0xedb620824229a6bdbb2a)],
    [(3390,0x3b6d8800a05a6b0faff)],
    [(4520,0x1db6c402196a07ac7)],
    [(5650,0x76db004148a7a7c)],
    [(6780,0x1db60076f46c7a13)],
    [(7910,0x76d8092e41b97d)],
    [(9039,0x1db08d)]] (by decide +kernel)
private theorem pq97_1 : plan97.DiagStamped 9039 12164 0 :=
  Page.DiagStamped.packT101 3125 [
    [(8030,0x1)]] (by decide +kernel)
private theorem pq97_2 : plan97.DiagStamped 12164 13364 0 :=
  Page.DiagStamped.packT101 1200 [
    []] (by decide +kernel)
theorem audit97 : plan97.Stamped 0 plan97.stop 11529168414994875354462504 :=
  Page.Stamped.diag (Page.DiagStamped.append pq97_0 (Page.DiagStamped.append pq97_1 pq97_2)) (by decide +kernel)

def plan310 : Page := ⟨75000,24618,430295,9,9,38928116,1081,48254,2760,34,10,1597,1311,15001⟩
private theorem pq310_0 : plan310.DiagStamped 0 17508 143051549550677688723530440 :=
  Page.DiagStamped.packT101 2189 [
    [(2189,0x1db101049cabf3b3dede3baa)],
    [(4378,0x1db123a3a4a284eb4bb1bed7fb9a)],
    [(6567,0xec0839053aa6faf0ecffb85)],
    [(8756,0x3b620a8953ab7ec53b68)],
    [(10945,0xec08b84aa69eb67b3f)],
    [(13134,0x3b05fe61fbea0bb02)],
    [(11485,0x1c0238a7efa9f)],
    [(9296,0x7012e3cf9df)]] (by decide +kernel)
private theorem pq310_1 : plan310.DiagStamped 17508 19275 0 :=
  Page.DiagStamped.packT101 1767 [
    [(7111,0x1)]] (by decide +kernel)
theorem audit310 : plan310.Stamped 0 plan310.stop 145336021534351926673667700 :=
  Page.Stamped.diag (Page.DiagStamped.append pq310_0 pq310_1) (by decide +kernel)

def plan223 : Page := ⟨52000,17068,200861,19,20,40773528,1081,46614,2847,36,8,887,727,10401⟩
private theorem pq223_0 : plan223.DiagStamped 0 10623 11614446662409488209178496 :=
  Page.DiagStamped.packT101 1328 [
    [(1328,0xed8001152ad0ec63b5b)],
    [(2656,0x1db02fe092ea98ebafb39)],
    [(3984,0x3b6c17790a250eac7b0d)],
    [(600,0xed809ae51f1e98fad0),(5312,0x1d8078e19e1e96bacd)],
    [(6640,0x76c1a3947dfa7c)],
    [(3984,0xec08b8bfe57fa01),(7968,0x1453b9fa)],
    [(9101,0xec1f7944)],
    [(7773,0x3b015)]] (by decide +kernel)
private theorem pq223_1 : plan223.DiagStamped 10623 13364 0 :=
  Page.DiagStamped.packT101 2741 [
    [(6446,0x1)]] (by decide +kernel)
theorem audit223 : plan223.Stamped 0 plan223.stop 11625469372995391937150712 :=
  Page.Stamped.diag (Page.DiagStamped.append pq223_0 pq223_1) (by decide +kernel)

def plan125 : Page := ⟨37000,12145,186087,73,80,42899235,1081,46526,3024,49,8,277,658,2550⟩
private theorem pq125_0 : plan125.DiagStamped 0 5265 5557734133907192963927040 :=
  Page.DiagStamped.packT101 600 [
    [(600,0x3b6c00041292abf7b35)],
    [(1200,0x1db621078240f92528b6bb19)],
    [(1800,0xedb002bf904a6abfaf6)],
    [(2400,0x76d801f226b926fd149efacb)],
    [(3000,0x3b6c0af87fe0068efa94)],
    [(3600,0x76d816f121c7af675fa47)],
    [(4200,0x1db065a79ea)],
    [(4800,0x76035b96d)],
    [(5265,0x20378bf)]] (by decide +kernel)
private theorem pq125_1 : plan125.DiagStamped 5265 7348 0 :=
  Page.DiagStamped.packT101 2083 [
    [(6881,0x1)]] (by decide +kernel)
private theorem pq125_2 : plan125.DiagStamped 7348 9509 0 :=
  Page.DiagStamped.packT101 2161 [
    []] (by decide +kernel)
theorem audit125 : plan125.Stamped 0 plan125.stop 5697144525824197098199120 :=
  Page.Stamped.diag (Page.DiagStamped.append pq125_0 (Page.DiagStamped.append pq125_1 pq125_2)) (by decide +kernel)

def plan313 : Page := ⟨75000,24618,400473,12,12,38919416,1081,48254,2760,37,10,1641,1347,15001⟩
private theorem pq313_0 : plan313.DiagStamped 0 16948 132797668980048236535545430 :=
  Page.DiagStamped.packT101 2119 [
    [(2119,0xed81872414958bdfb36edc3ba2)],
    [(4238,0x1db005e4128d6b27b12ed53b8f)],
    [(6357,0xed887de4356ae2ecc7b77)],
    [(8476,0x3b6011690baa4ec03b55)],
    [(10595,0xec04172aa4feafbb26)],
    [(12714,0x3b03fe19d6e977adf)],
    [(11905,0x3b04727a6f)],
    [(9786,0xec33f9aa)]] (by decide +kernel)
private theorem pq313_1 : plan313.DiagStamped 16948 19275 0 :=
  Page.DiagStamped.packT101 2327 [
    [(7671,0x1)]] (by decide +kernel)
theorem audit313 : plan313.Stamped 0 plan313.stop 137702998308108340413600390 :=
  Page.Stamped.diag (Page.DiagStamped.append pq313_0 pq313_1) (by decide +kernel)

def plan227 : Page := ⟨52000,17068,190523,33,40,40715528,1081,46614,2847,50,10,579,856,5774⟩
private theorem pq227_0 : plan227.DiagStamped 0 8239 15928045468704085919371900 :=
  Page.DiagStamped.packT101 1030 [
    [(1030,0x3b6c04f914bc84558bfbb42)],
    [(2060,0x76d820f238f929a84eb57b21)],
    [(3090,0x3b6043c3cf20b8a83af8)],
    [(4120,0x76d82e7181c9897bac3)],
    [(5150,0x1db036e29f9281fa7d)],
    [(6180,0x3b600bc43f0653a1d)],
    [(7210,0x1db030e36798c)],
    [(8239,0x3b0c2)]] (by decide +kernel)
private theorem pq227_1 : plan227.DiagStamped 8239 11421 0 :=
  Page.DiagStamped.packT101 3182 [
    [(8830,0x1)]] (by decide +kernel)
private theorem pq227_2 : plan227.DiagStamped 11421 13364 0 :=
  Page.DiagStamped.packT101 1943 [
    []] (by decide +kernel)
theorem audit227 : plan227.Stamped 0 plan227.stop 16174362348984780418177920 :=
  Page.Stamped.diag (Page.DiagStamped.append pq227_0 (Page.DiagStamped.append pq227_1 pq227_2)) (by decide +kernel)

def plan45 : Page := ⟨88021,28892,493000,91,100,45704135,1081,46526,3024,133,24,609,1622,5418⟩
private theorem pq45_0 : plan45.DiagStamped 0 12061 508622653716656062613312832 :=
  Page.DiagStamped.packT101 1508 [
    [(1508,0x3b6c06b9145c024bab87b24)],
    [(3016,0xed8017095c0011aae3b03)],
    [(4524,0x1db6067c0d6e026a1badb)],
    [(6032,0x3b602dc37f195c84923aa8)],
    [(7540,0x76c0f38a3e43797ae7a7a5e)],
    [(9048,0x1db145efa07)],
    [(10556,0x7603bf992)],
    [(12061,0x20c38ef)]] (by decide +kernel)
private theorem pq45_1 : plan45.DiagStamped 12061 17155 0 :=
  Page.DiagStamped.packT101 5094 [
    [(16832,0x1)]] (by decide +kernel)
private theorem pq45_2 : plan45.DiagStamped 17155 22622 0 :=
  Page.DiagStamped.packT101 5467 [
    []] (by decide +kernel)
theorem audit45 : plan45.Stamped 0 plan45.stop 512156464850943760160896128 :=
  Page.Stamped.diag (Page.DiagStamped.append pq45_0 (Page.DiagStamped.append pq45_1 pq45_2)) (by decide +kernel)

def plan368 : Page := ⟨37000,12145,218584,5,6,45038079,1081,48254,2760,15,5,906,744,7401⟩
private theorem pq368_0 : plan368.DiagStamped 0 8759 3619472240853658859028200 :=
  Page.DiagStamped.packT101 1100 [
    [(1100,0x760414aa80eb4bb1fed9bba3)],
    [(2200,0x7621bb949a49ea97afced37b92)],
    [(3300,0x3b064e4ba9b7ad0ecb3b7d)],
    [(4400,0x760a9ca8897a96ec07b61)],
    [(5500,0xec0ef94717a48eb1bb3a)],
    [(6600,0x7011e21dae9c7aff)],
    [(5546,0x3b0a7b3aa1)],
    [(4446,0x1c39f9e6)]] (by decide +kernel)
private theorem pq368_1 : plan368.DiagStamped 8759 9509 0 :=
  Page.DiagStamped.packT101 750 [
    [(3387,0x1)]] (by decide +kernel)
theorem audit368 : plan368.Stamped 0 plan368.stop 3840710100105479932106640 :=
  Page.Stamped.diag (Page.DiagStamped.append pq368_0 pq368_1) (by decide +kernel)

def plan156 : Page := ⟨88021,28892,388000,53,56,36679841,1081,46614,2847,112,24,822,1622,7321⟩
private theorem pq156_0 : plan156.DiagStamped 0 12690 313207047837718776505693440 :=
  Page.DiagStamped.packT101 1587 [
    [(1587,0x1db0117c80d289eb77b2c)],
    [(3174,0x3b605fc43f00b8acbb0b)],
    [(4761,0x3b6045c4171cbc989ffae3)],
    [(6348,0x76c04b87ce3ab868ffab0)],
    [(7935,0x3b60e9c77f47bba6e)],
    [(9522,0x76c1378dce5c3a0d)],
    [(11109,0x76235f996)],
    [(12690,0x1c03b8f0)]] (by decide +kernel)
private theorem pq156_1 : plan156.DiagStamped 12690 18107 0 :=
  Page.DiagStamped.packT101 5417 [
    [(16203,0x1)]] (by decide +kernel)
private theorem pq156_2 : plan156.DiagStamped 18107 22622 0 :=
  Page.DiagStamped.packT101 4515 [
    []] (by decide +kernel)
theorem audit156 : plan156.Stamped 0 plan156.stop 324072319737187756870723200 :=
  Page.Stamped.diag (Page.DiagStamped.append pq156_0 (Page.DiagStamped.append pq156_1 pq156_2)) (by decide +kernel)

def plan295 : Page := ⟨88021,28892,450769,76,76,36621841,1081,48254,2760,133,16,742,1807,5932⟩
private theorem pq295_0 : plan295.DiagStamped 0 12220 402160948303904240008276160 :=
  Page.DiagStamped.packT101 1800 [
    [(1800,0xedb6c012387920a0532bc7b1f)],
    [(3600,0x76db1099c820124a6b0faf6)],
    [(5400,0x3b6d800002422a1fac3)],
    [(7200,0xedb6053c000828eba7f)],
    [(9000,0x3b6c073868e2db9470ba1c)],
    [(10800,0x1db044bf99a)],
    [(12220,0x1c16f8dd)]] (by decide +kernel)
private theorem pq295_1 : plan295.DiagStamped 12220 17412 0 :=
  Page.DiagStamped.packT101 5192 [
    [(16673,0x1)]] (by decide +kernel)
private theorem pq295_2 : plan295.DiagStamped 17412 22622 0 :=
  Page.DiagStamped.packT101 5210 [
    []] (by decide +kernel)
theorem audit295 : plan295.Stamped 0 plan295.stop 403132202815947234609866432 :=
  Page.Stamped.diag (Page.DiagStamped.append pq295_0 (Page.DiagStamped.append pq295_1 pq295_2)) (by decide +kernel)

def plan161 : Page := ⟨88021,28892,428750,69,70,36639241,1081,46614,2847,125,16,777,1807,6214⟩
private theorem pq161_0 : plan161.DiagStamped 0 12423 377871147358089981039830400 :=
  Page.DiagStamped.packT101 1800 [
    [(1800,0x1db6c03790402420934be3b27)],
    [(3600,0x76db032e48d2e482516b2fb01)],
    [(5400,0x3b6d8861e4020a4a47acf)],
    [(7200,0xedb601678040691ba8d)],
    [(9000,0x1db6045c38f187c8bf4747a2e)],
    [(10800,0x1db1450b9b0)],
    [(12423,0xec1d38fa)]] (by decide +kernel)
private theorem pq161_1 : plan161.DiagStamped 12423 17553 0 :=
  Page.DiagStamped.packT101 5130 [
    [(16470,0x1)]] (by decide +kernel)
private theorem pq161_2 : plan161.DiagStamped 17553 22622 0 :=
  Page.DiagStamped.packT101 5069 [
    []] (by decide +kernel)
theorem audit161 : plan161.Stamped 0 plan161.stop 384635348968195616414962592 :=
  Page.Stamped.diag (Page.DiagStamped.append pq161_0 (Page.DiagStamped.append pq161_1 pq161_2)) (by decide +kernel)

def plan151 : Page := ⟨88021,28892,322500,33,36,36737841,1081,46614,2847,84,16,1183,1749,9773⟩
private theorem pq151_0 : plan151.DiagStamped 0 14139 241135821895015758870695296 :=
  Page.DiagStamped.packT101 2357 [
    [(2357,0x1db601bc81b5d045cac33b4a)],
    [(4714,0xed8857e2939253ab57b1f)],
    [(7071,0x3b600fc2ff0436a27ae3)],
    [(1200,0xed80170d5c0687fa8c),(9428,0x1db038e29fb8847a87)],
    [(11785,0x76d83cf260fa0a)],
    [(14139,0xec1b792b)]] (by decide +kernel)
private theorem pq151_1 : plan151.DiagStamped 14139 19333 0 :=
  Page.DiagStamped.packT101 5194 [
    [(14754,0x1)]] (by decide +kernel)
private theorem pq151_2 : plan151.DiagStamped 19333 22622 0 :=
  Page.DiagStamped.packT101 3289 [
    []] (by decide +kernel)
theorem audit151 : plan151.Stamped 0 plan151.stop 241334567547067826937015808 :=
  Page.Stamped.diag (Page.DiagStamped.append pq151_0 (Page.DiagStamped.append pq151_1 pq151_2)) (by decide +kernel)

def plan230 : Page := ⟨52000,17068,231581,57,64,40645928,1081,46614,2847,67,9,520,1090,4063⟩
private theorem pq230_0 : plan230.DiagStamped 0 7314 22687579552670107984388304 :=
  Page.DiagStamped.packT101 1100 [
    [(1100,0x3b6d890e3c900a0926bcfb25)],
    [(2200,0x3b6d880084126b0fafc)],
    [(3300,0x1db6c0bf903c3a2edd24a17ac7)],
    [(4400,0x1db6c036700848d3a81)],
    [(5500,0x3b6d827703fb958e6dfa1a)],
    [(6600,0x1db02463990)],
    [(7314,0x1c0c38c3)]] (by decide +kernel)
private theorem pq230_1 : plan230.DiagStamped 7314 10566 0 :=
  Page.DiagStamped.packT101 3252 [
    [(9755,0x1)]] (by decide +kernel)
private theorem pq230_2 : plan230.DiagStamped 10566 13364 0 :=
  Page.DiagStamped.packT101 2798 [
    []] (by decide +kernel)
theorem audit230 : plan230.Stamped 0 plan230.stop 23599769670201649436390520 :=
  Page.Stamped.diag (Page.DiagStamped.append pq230_0 (Page.DiagStamped.append pq230_1 pq230_2)) (by decide +kernel)

def plan522 : Page := ⟨88021,28892,500000,11,11,36810341,5464,48752,4404,40,8,3521,2890,17605⟩
private theorem pq522_0 : plan522.DiagStamped 0 20514 601743719046694465510069232 :=
  Page.DiagStamped.packT101 8000 [
    [(8000,0xedb64021d3c8d72afccb7b5a4f7da91b73ee5bbb4)],
    [(16000,0x1db604141a562ffecebb70)],
    [(12893,0x76c01a84ba88)]] (by decide +kernel)
private theorem pq522_1 : plan522.DiagStamped 20514 22622 0 :=
  Page.DiagStamped.packT101 2108 [
    [(8379,0x1)]] (by decide +kernel)
theorem audit522 : plan522.Stamped 0 plan522.stop 664852707587641851460960064 :=
  Page.Stamped.diag (Page.DiagStamped.append pq522_0 pq522_1) (by decide +kernel)

def plan78 : Page := ⟨75000,24618,379735,81,90,45733135,1081,46526,3024,118,16,650,1636,4689⟩
private theorem pq78_0 : plan78.DiagStamped 0 9719 160436967346100238274013824 :=
  Page.DiagStamped.packT101 1620 [
    [(1620,0x1db6c435f20124a8b0fafc)],
    [(3240,0x3b6d819722cb90496a27acb)],
    [(4860,0xedb6065c3cf20068ffa8b)],
    [(6480,0x76d814f03438275fa30)],
    [(8100,0xedb125079b6)],
    [(9719,0xec1f3909)]] (by decide +kernel)
private theorem pq78_1 : plan78.DiagStamped 9719 14654 0 :=
  Page.DiagStamped.packT101 4935 [
    [(14654,0x1)]] (by decide +kernel)
private theorem pq78_2 : plan78.DiagStamped 14654 19275 0 :=
  Page.DiagStamped.packT101 4621 [
    []] (by decide +kernel)
theorem audit78 : plan78.Stamped 0 plan78.stop 162287490029050125003390848 :=
  Page.Stamped.diag (Page.DiagStamped.append pq78_0 (Page.DiagStamped.append pq78_1 pq78_2)) (by decide +kernel)

def plan318 : Page := ⟨75000,24618,289704,19,20,38896216,1081,48254,2760,52,9,1817,1491,15001⟩
private theorem pq318_0 : plan318.DiagStamped 0 15409 85880884108163651051123376 :=
  Page.DiagStamped.packT101 2569 [
    [(2569,0xedb620840a49c8ccbb64)],
    [(5138,0x76d8020849babe7b36)],
    [(7707,0x3b6c000928a9baf4)],
    [(10276,0x1db02fe41689fa8b)],
    [(12845,0x76c15b8d6e5679de)],
    [(11774,0x1db0a0)]] (by decide +kernel)
private theorem pq318_1 : plan318.DiagStamped 15409 19275 0 :=
  Page.DiagStamped.packT101 3866 [
    [(9210,0x1)]] (by decide +kernel)
theorem audit318 : plan318.Stamped 0 plan318.stop 87823328368767844451105520 :=
  Page.Stamped.diag (Page.DiagStamped.append pq318_0 pq318_1) (by decide +kernel)

def plan361 : Page := ⟨52000,17068,261528,73,76,40611128,1081,48254,2760,76,9,517,1227,3583⟩
private theorem pq361_0 : plan361.DiagStamped 0 7099 26861732143915254066673920 :=
  Page.DiagStamped.packT101 1184 [
    [(1184,0xedb62113a141c904208b4b9bb14)],
    [(2368,0xedb6055c82004122abfae5)],
    [(3552,0x3b6d800092fe4949a3aa6)],
    [(4736,0x76db01de051f24bf92823a51)],
    [(5920,0x76d8225bb9d0)],
    [(7099,0x76029391c)]] (by decide +kernel)
private theorem pq361_1 : plan361.DiagStamped 7099 10326 0 :=
  Page.DiagStamped.packT101 3227 [
    [(9970,0x1)]] (by decide +kernel)
private theorem pq361_2 : plan361.DiagStamped 10326 13364 0 :=
  Page.DiagStamped.packT101 3038 [
    []] (by decide +kernel)
theorem audit361 : plan361.Stamped 0 plan361.stop 27578920757725642823485092 :=
  Page.Stamped.diag (Page.DiagStamped.append pq361_0 (Page.DiagStamped.append pq361_1 pq361_2)) (by decide +kernel)

def plan234 : Page := ⟨52000,17068,267891,77,78,40605328,1081,46614,2847,79,9,500,1227,3480⟩
private theorem pq234_0 : plan234.DiagStamped 0 6990 25531929218044011502820430 :=
  Page.DiagStamped.packT101 1165 [
    [(1165,0xedb604897e87af4020922b6fb0a)],
    [(2330,0xedb6c4020808a4a93ad9)],
    [(3495,0xedb6c439f23a7a2c7d04973a9a)],
    [(4660,0x1db6c009ae0127efa43)],
    [(5825,0x76d8865979c4)],
    [(6990,0x76227f913)]] (by decide +kernel)
private theorem pq234_1 : plan234.DiagStamped 6990 10274 0 :=
  Page.DiagStamped.packT101 3284 [
    [(10079,0x1)]] (by decide +kernel)
private theorem pq234_2 : plan234.DiagStamped 10274 13364 0 :=
  Page.DiagStamped.packT101 3090 [
    []] (by decide +kernel)
theorem audit234 : plan234.Stamped 0 plan234.stop 26377434687912485293937520 :=
  Page.Stamped.diag (Page.DiagStamped.append pq234_0 (Page.DiagStamped.append pq234_1 pq234_2)) (by decide +kernel)

def plan357 : Page := ⟨52000,17068,223384,49,56,40669128,1081,48254,2760,64,9,659,1234,4559⟩
private theorem pq357_0 : plan357.DiagStamped 0 7513 21666139825168841305052160 :=
  Page.DiagStamped.packT101 1440 [
    [(1440,0xedb60002412536bafb20)],
    [(2880,0x1db6c42f7237392124aa3ae8)],
    [(4320,0x1db6c00cbe414933a99)],
    [(5760,0x76d805ae086f271fa25)],
    [(7200,0x3b6438b965)],
    [(7513,0x702c)]] (by decide +kernel)
private theorem pq357_1 : plan357.DiagStamped 7513 10814 0 :=
  Page.DiagStamped.packT101 3301 [
    [(9556,0x1)]] (by decide +kernel)
private theorem pq357_2 : plan357.DiagStamped 10814 13364 0 :=
  Page.DiagStamped.packT101 2550 [
    []] (by decide +kernel)
theorem audit357 : plan357.Stamped 0 plan357.stop 21737250302568098718131712 :=
  Page.Stamped.diag (Page.DiagStamped.append pq357_0 (Page.DiagStamped.append pq357_1 pq357_2)) (by decide +kernel)

def plan571 : Page := ⟨75000,24618,349348,14,14,38913616,5464,48752,4404,43,8,3001,2462,15001⟩
private theorem pq571_0 : plan571.DiagStamped 0 16351 157946618119912083400259984 :=
  Page.DiagStamped.packT101 5451 [
    [(5451,0x76db036e85671cfca1f321ea09f1a98e1b27ed63b84)],
    [(10902,0x1db620113e5939c5e92d78ba3b2e)],
    [(13717,0xed81478ba5b)]] (by decide +kernel)
private theorem pq571_1 : plan571.DiagStamped 16351 19275 0 :=
  Page.DiagStamped.packT101 2924 [
    [(8268,0x1)]] (by decide +kernel)
theorem audit571 : plan571.Stamped 0 plan571.stop 205832545488480014509756768 :=
  Page.Stamped.diag (Page.DiagStamped.append pq571_0 pq571_1) (by decide +kernel)

def plan301 : Page := ⟨88021,28892,493000,91,100,48989430,1081,48254,2760,148,24,812,2163,5418⟩
private theorem pq301_0 : plan301.DiagStamped 0 11164 378184827752364699993882912 :=
  Page.DiagStamped.packT101 1861 [
    [(1861,0xed808f0070f0434a7fae8)],
    [(3722,0x3b601e38c6e01698fab5)],
    [(5583,0x3b6c1378a4e0acf2857a74)],
    [(7444,0xed807f0e3c6bf06b3a19)],
    [(9305,0x3b62423999)],
    [(11164,0x1c1078ed)]] (by decide +kernel)
private theorem pq301_1 : plan301.DiagStamped 11164 17155 0 :=
  Page.DiagStamped.packT101 5991 [
    [(17155,0x1)]] (by decide +kernel)
private theorem pq301_2 : plan301.DiagStamped 17155 22622 0 :=
  Page.DiagStamped.packT101 5467 [
    []] (by decide +kernel)
theorem audit301 : plan301.Stamped 0 plan301.stop 402862500265215534086769408 :=
  Page.Stamped.diag (Page.DiagStamped.append pq301_0 (Page.DiagStamped.append pq301_1 pq301_2)) (by decide +kernel)

def plan582 : Page := ⟨75000,24618,339763,61,64,38768616,5464,48752,4404,99,8,1114,2462,5570⟩
private theorem pq582_0 : plan582.DiagStamped 0 10604 289927914368176899300039936 :=
  Page.DiagStamped.packT101 5000 [
    [(5000,0x3b6db6d8124204908844a2586c23b26)],
    [(10000,0x3b6db6d882084424917a75)],
    [(10604,0x207387a)]] (by decide +kernel)
private theorem pq582_1 : plan582.DiagStamped 10604 15094 0 :=
  Page.DiagStamped.packT101 4490 [
    [(14015,0x1)]] (by decide +kernel)
private theorem pq582_2 : plan582.DiagStamped 15094 19275 0 :=
  Page.DiagStamped.packT101 4181 [
    []] (by decide +kernel)
theorem audit582 : plan582.Stamped 0 plan582.stop 297890474202832238641672832 :=
  Page.Stamped.diag (Page.DiagStamped.append pq582_0 (Page.DiagStamped.append pq582_1 pq582_2)) (by decide +kernel)

def plan585 : Page := ⟨75000,24618,377204,73,74,38739616,5464,48752,4404,110,8,1034,2462,5168⟩
private theorem pq585_0 : plan585.DiagStamped 0 10348 330078598796215555332803840 :=
  Page.DiagStamped.packT101 5000 [
    [(5000,0xedb6db6c4840841024a0512896bf3b18)],
    [(8000,0x1db6db6c0824824928c3a5e),(10000,0x4908224a48afa5b)],
    [(10348,0x848)]] (by decide +kernel)
private theorem pq585_1 : plan585.DiagStamped 10348 14893 0 :=
  Page.DiagStamped.packT101 4545 [
    [(14271,0x1)]] (by decide +kernel)
private theorem pq585_2 : plan585.DiagStamped 14893 19275 0 :=
  Page.DiagStamped.packT101 4382 [
    []] (by decide +kernel)
theorem audit585 : plan585.Stamped 0 plan585.stop 330084661271903206991890560 :=
  Page.Stamped.diag (Page.DiagStamped.append pq585_0 (Page.DiagStamped.append pq585_1 pq585_2)) (by decide +kernel)

def plan529 : Page := ⟨88021,28892,350000,18,18,36790041,5464,48752,4404,59,8,3521,2890,17605⟩
private theorem pq529_0 : plan529.DiagStamped 0 18369 380043243143927826218369216 :=
  Page.DiagStamped.packT101 8000 [
    [(8000,0x3b6db024840884969aad27b6d)],
    [(16000,0x1db60482536a2bace)],
    [(12893,0xedb06d)]] (by decide +kernel)
private theorem pq529_1 : plan529.DiagStamped 18369 22622 0 :=
  Page.DiagStamped.packT101 4253 [
    [(10524,0x1)]] (by decide +kernel)
theorem audit529 : plan529.Stamped 0 plan529.stop 413293749195416133150810368 :=
  Page.Stamped.diag (Page.DiagStamped.append pq529_0 pq529_1) (by decide +kernel)

def plan619 : Page := ⟨52000,17068,271072,79,80,40599528,5464,48752,4404,81,8,687,1707,3432⟩
private theorem pq619_0 : plan619.DiagStamped 0 6922 51822828552575321859727360 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x76db6c480812112594b67b03)],
    [(6800,0x76db6243f720927ffa40)],
    [(6922,0x824)]] (by decide +kernel)
private theorem pq619_1 : plan619.DiagStamped 6922 10250 0 :=
  Page.DiagStamped.packT101 3328 [
    [(10147,0x1)]] (by decide +kernel)
private theorem pq619_2 : plan619.DiagStamped 10250 13364 0 :=
  Page.DiagStamped.packT101 3114 [
    []] (by decide +kernel)
theorem audit619 : plan619.Stamped 0 plan619.stop 52158893771185039348161408 :=
  Page.Stamped.diag (Page.DiagStamped.append pq619_0 (Page.DiagStamped.append pq619_1 pq619_2)) (by decide +kernel)

def plan597 : Page := ⟨52000,17068,304246,6,6,40814128,5464,48752,4404,22,8,2081,1707,10401⟩
private theorem pq597_0 : plan597.DiagStamped 0 12323 39966741426305258237133312 :=
  Page.DiagStamped.packT101 5000 [
    [(5000,0xec08b8dae5939dee8c3a74f575f6d93ba6)],
    [(10000,0x3b067e3af978e81fa78ebcbb60)],
    [(2474,0xe8613a67),(7069,0x887e5e3a63)]] (by decide +kernel)
private theorem pq597_1 : plan597.DiagStamped 12323 13364 0 :=
  Page.DiagStamped.packT101 1041 [
    [(4746,0x1)]] (by decide +kernel)
theorem audit597 : plan597.Stamped 0 plan597.stop 39980044792570844927015072 :=
  Page.Stamped.diag (Page.DiagStamped.append pq597_0 pq597_1) (by decide +kernel)

def plan591 : Page := ⟨75000,24618,420070,91,100,48989430,5464,48752,4404,126,8,924,2462,4617⟩
private theorem pq591_0 : plan591.DiagStamped 0 9512 307958003122890604869957120 :=
  Page.DiagStamped.packT101 5000 [
    [(5000,0xedb6db6d902484092422112892b1fae5)],
    [(9512,0x3b6db6d8904104fb94747a02)]] (by decide +kernel)
private theorem pq591_1 : plan591.DiagStamped 9512 14618 0 :=
  Page.DiagStamped.packT101 5106 [
    [(14618,0x1)]] (by decide +kernel)
private theorem pq591_2 : plan591.DiagStamped 14618 19275 0 :=
  Page.DiagStamped.packT101 4657 [
    []] (by decide +kernel)
theorem audit591 : plan591.Stamped 0 plan591.stop 318148731966235208251974720 :=
  Page.Stamped.diag (Page.DiagStamped.append pq591_0 (Page.DiagStamped.append pq591_1 pq591_2)) (by decide +kernel)

def plan608 : Page := ⟨52000,17068,189046,21,24,40761928,5464,48752,4404,38,8,1801,1707,9003⟩
private theorem pq608_0 : plan608.DiagStamped 0 9932 21159461866955763626018944 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x76d8024a522d4ec6bb5a)],
    [(6800,0x76c027922219ea07ae4)],
    [(9932,0x1db076e4779cf)]] (by decide +kernel)
private theorem pq608_1 : plan608.DiagStamped 9932 13036 0 :=
  Page.DiagStamped.packT101 3104 [
    [(7137,0x1)]] (by decide +kernel)
private theorem pq608_2 : plan608.DiagStamped 13036 13364 0 :=
  Page.DiagStamped.packT101 328 [
    []] (by decide +kernel)
theorem audit608 : plan608.Stamped 0 plan608.stop 29818508263458828549818544 :=
  Page.Stamped.diag (Page.DiagStamped.append pq608_0 (Page.DiagStamped.append pq608_1 pq608_2)) (by decide +kernel)

def plan627 : Page := ⟨37000,12145,210177,11,12,45020679,5464,48752,4404,17,8,1481,1215,7401⟩
private theorem pq627_0 : plan627.DiagStamped 0 8385 8032473844722449607880320 :=
  Page.DiagStamped.packT101 3400 [
    [(3400,0x1d82ff26dce4746fd4a74d0fb9f)],
    [(6800,0x3b08ce50ba0feaa7b48)],
    [(5346,0x1c367a1f)]] (by decide +kernel)
private theorem pq627_1 : plan627.DiagStamped 8385 9509 0 :=
  Page.DiagStamped.packT101 1124 [
    [(3761,0x1)]] (by decide +kernel)
theorem audit627 : plan627.Stamped 0 plan627.stop 8257252887861648939456432 :=
  Page.Stamped.diag (Page.DiagStamped.append pq627_0 pq627_1) (by decide +kernel)

end Iris71.Geo.Radial.Quintic.Grid
