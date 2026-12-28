import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoW
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
private abbrev _lc (a:List FQ.R)(b:List Int):FQ.C:=⟨a,b⟩
private abbrev _R:=FQ.R
private abbrev _I:=Int
private abbrev _a:=FQ.E.add
private abbrev _s:=FQ.E.sub
private abbrev _m:=FQ.E.mul
def AfX:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (7284744809) (_s xv0 xv1)) (_m (3000) xv1)) (_m (-13145795054) xv2)) (_m (2862786722) xv3)) (_m (3876555665) (_s xv4 xv5))) (_m (-6739341987) xv6)) (_m (-2124628569) (_s xv7 xv5))) (_m (169855725) (_s (_a (_s xv8 xv9) (_m (2) YKw)) (_m (2) xv5)))) (_m (230870481) YKz)) (_m (52013241) YKy)) (_m (200) YKw)) (_m (19207723139) YKx)) (_m (44860150) YKt)) (_m (66241922) YJO)) (_m (220116717) YKu)) xk0
def AfY:_R:=.le (_m (-3) (.k 64)) YKu
def Af0:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x1086166aa122453535a827d8806b68440) (_s xv0 xv1)) (_m (0x1086166aa122453535a827d8806b68440) xv1)) (_m (-0x17bea9f41b024313478432eab95cef540) xv2)) (_m (0x4059cc6194c5c4bc2a063067eff45c4c) xv3)) (_m (0xabdbb0721ba84708c7c3af9662fd30b4) (_s xv4 xv5))) (_m (-0xec357cd3b06e0bc4f1c9dffe52f18d00) xv6)) (_m (0x78fe91969a9c5805cb744a190c709cc) (_s xv7 xv5))) (_m (0x4cfd4ac8fca1e7b2c1234dd6d822e55d) xv8)) (_m (0x65a14e0593cadac453c77c7097ea880) xv9)) (_m (0x9406c51e6264adf16ee556a3fea9140) YKw)) (_m (0x27df361ae8b2ac43b5823ed138f9d80c) YKz)) (_m (0x8e537b0ec1566371a0b7c985b3c9205) YKy)) (_m (0x20693c1780d389e1a1ce702914c8994) YKx)) (_m (0x6a533af26c8720b48eb0a783429a402) YKt)) xk0
def Agr:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (180480) (_s xv0 xv1)) (_m (90240) xv1)) (_m (-137088) xv2)) (_m (66416) xv3)) (_m (47248) (_s xv4 xv5))) (_m (-113664) xv6)) (_m (-23824) (_s xv7 xv5))) (_m (9187) xv8)) (_m (11712) xv9)) (_m (6650) YKw)) (_m (3186) YKz)) (_m (4851) YKy)) (_m (929) YKx)) xk0
def Ags:_R:=.le (.k 64) YKw
def Agy:_R:=.le (_s (_a (_a (_s (_m (2) xv0) xv1) xk1) xv2) xv3) xk0
def Agz:_R:=.le (_a xv4 xv5) xv2
def AgG:_R:=.le (_a (_m (-6) (.k 64)) (_m (1) (_m (4) (_a (_s xv3 xv4) xv7)))) YKu
def AgH:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (7284744809) (_s xv0 xv1)) (_m (3000) xv1)) (_m (-13145795054) xv2)) (_m (2862786722) xv3)) (_m (3876555665) (_s xv4 xv5))) (_m (-6739341987) xv6)) (_m (-2124628569) (_s xv7 xv5))) (_m (169855725) (_s (_a (_s xv8 xv9) (_m (2) YKw)) (_m (2) xv5)))) (_m (230870481) YKz)) (_m (120) xv6)) (_m (52013241) YKy)) (_m (200) YKw)) (_m (-1620938111) YKx)) (_m (19207723139) YKt)) (_m (44860150) YJO)) (_m (66241922) YKu)) (_m (220116717) YKA)) xk0
def AgI:_R:=.le (.neg (.k 64)) YJO
def AgJ:_R:=.le (_m (-2) (.k 64)) YKu
def AgK:_R:=.eq YKx (.k 64)
def AgL:_R:=.le (_m (-6) (.k 64)) YKA
def AgM:_R:=.eq YKx (_m (2) (.k 64))
def AgN:_R:=.le (_m (-2) (.k 64)) YKA
def AgQ:_R:=.eq YKx (_m (3) (.k 64))
def AgR:_R:=.le (.neg (.k 64)) YKu
def Ahi:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (0x1086166aa122453535a827d8806b68440) (_s xv0 xv1)) (_m (0x1086166aa122453535a827d8806b68440) xv1)) (_m (-0x17bea9f41b024313478432eab95cef540) xv2)) (_m (0x4059cc6194c5c4bc2a063067eff45c4c) xv3)) (_m (0xabdbb0721ba84708c7c3af9662fd30b4) (_s xv4 xv5))) (_m (-0xec357cd3b06e0bc4f1c9dffe52f18d00) xv6)) (_m (0x78fe91969a9c5805cb744a190c709cc) (_s xv7 xv5))) (_m (0x4cfd4ac8fca1e7b2c1234dd6d822e55d) xv8)) (_m (0x19fa1165f35c0184e1644d43646b5c780) xv6)) (_m (0x65a14e0593cadac453c77c7097ea880) xv9)) (_m (0x9406c51e6264adf16ee556a3fea9140) YKw)) (_m (-0x997e17d42e8b451498f7ae839713ba66) YKz)) (_m (0x27df361ae8b2ac43b5823ed138f9d80c) YKy)) (_m (0x8e537b0ec1566371a0b7c985b3c9205) YKx)) (_m (0x20693c1780d389e1a1ce702914c8994) YKt)) (_m (0x6a533af26c8720b48eb0a783429a402) YJO)) xk0
def Ahy:_R:=.lt (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_m (180480) (_s xv0 xv1)) (_m (90240) xv1)) (_m (-137088) xv2)) (_m (66416) xv3)) (_m (47248) (_s xv4 xv5))) (_m (-113664) xv6)) (_m (-23824) (_s xv7 xv5))) (_m (9187) xv8)) (_m (137088) xv6)) (_m (11712) xv9)) (_m (-41232) YKw)) (_m (6650) YKz)) (_m (3186) YKy)) (_m (4851) YKx)) (_m (929) YKt)) xk0
def AhA:_R:=.le (_s YKw (.k 64)) xv8
def AhB:_R:=.le (_m (2) (.k 64)) YKw
def AhC:_R:=.le (_m (4) (_s (_s (_a YJO (_m (2) YKw)) xv7) xv4)) YKu
def AhD:_R:=.le (.k 64) YKx
def AhJ:_R:=.le (_s xv4 xv6) (_m (2) (.k 15))
def AhK:_R:=.eq YKw (.k 64)
def AhR:_R:=.le (_a (_m (-4) (.k 64)) (_m (2) YJO)) YKt
def AhT:_R:=.eq YKw (_m (3) (.k 64))
def AhU:_R:=.eq xv7 (_s (_a (_m (2) YKw) YJO) xv4)
def Ah0:_R:=.le (_s xv1 xv2) (_m (2) (.k 21))
def Ah9:_R:=.le (_s xv2 xv6) xv2
def Aib:_R:=.le (_m (2) (_a (.k 21) xk1)) (_s xv3 xv2)
def Ajz:_R:=.le (_m (0) (.k 64)) YKu
def AjH:_R:=.le (_s YKx (.k 64)) YKz
def AjI:_R:=.le (_a (_m (-6) (.k 64)) (_m (1) (_m (4) (_a (_s xv3 xv4) xv7)))) YKA
def AjM:_R:=.le YKC (.k 64)
def AjN:_R:=.le (_m (-4) (.k 64)) YKA
def AjO:_R:=.le (_m (4) (_s (_s (_a xv8 (_m (2) YKx)) xv7) xv4)) YKC
def AjP:_R:=.le (_s (_m (4) YKx) (_m (2) (_a xv4 xv0))) YKC
def AjQ:_R:=.le YKC (_m (2) (.k 64))
def AjR:_R:=.le (_m (2) (.k 64)) YJO
def AjS:_R:=.le (_m (1) (.k 64)) YKA
def AjT:_R:=.le YKC (_m (3) (.k 64))
def AjU:_R:=.le (.k 64) YKu
def AjV:_R:=.le (_m (6) (.k 64)) YKA
def AjW:_R:=.le (_m (4) (.k 64)) YJO
def AjX:_R:=.le (_m (3) (.k 64)) YKu
def AjY:_R:=.le (_s YKC (.k 64)) YJO
def AjZ:_R:=.le (_s YKC (_m (2) (.k 64))) YKu
def Aj0:_R:=.le (_a (_m (-2) (.k 64)) (_m (2) YKC)) YKA
def Aj3:_R:=.eq (_m (4) (_a (_s xv3 xv6) xv4)) (_m (2) (.k 64))
def Aj8:_R:=.le (_m (0) (.k 64)) YKA
def Akb:_R:=.eq xv4 (_m (3) (.k 64))
def Akd:_I:=90240
def Ake:_I:=11712
def Akf:_I:=9187
def Akg:_I:=6650
def Akh:_I:=3186
def Aki:_I:=4851
def Akn:_I:=0x27df361ae8b2ac43b5823ed138f9d80c
def Akr:_I:=0x779da250ba1804cb2086bc73aaed8824
def Aks:_I:=0x1aafa712c44032a54e2275c911b5b60f
def Akt:_I:=0x613bb446827a9da4e56b507b3e59cbc
def Aku:_I:=0x13ef9b0d74595621dac11f689c7cec06
def Akv:_I:=0x8e537b0ec1566371a0b7c985b3c9205
def Akw:_I:=0x20693c1780d389e1a1ce702914c8994
def Akx:_I:=0x6a533af26c8720b48eb0a783429a402
def Aky:_I:=0xe6f7e05af5e5b7184369e9848868b017
def AkA:_I:=0x4cfd4ac8fca1e7b2c1234dd6d822e55d
def AkF:_I:=23424
def AkI:_I:=52013241
def AkK:_I:=339711450
def AkL:_I:=38415446278
def AkM:_I:=89720300
def AkN:_I:=132483844
def AkO:_I:=440233434
def AkS:_I:=0x65a14e0593cadac453c77c7097ea880
def AkT:_I:=0x1bc144f5b272e09d44cb003ebfbfb3c0
def AkU:_I:=0x38c9e3482b1bff3bcd4eebc65f2d5280
def AkV:_I:=0x130e3ea10bb60904cfb567551c7bf980
def AkX:_I:=0x1fc26861be2f645d5a2e56e32f794a80
def Ak2:_I:=461740962
def Ak3:_I:=14569483618
def Ak6:_I:=0x59b5ccc5c2a90644923d7a1bf9e21d40
def Ak7:_I:=30080
def Alg:_I:=0x9406c51e6264adf16ee556a3fea9140
def Alh:_I:=-0x2fd8db7a2360d58c64afe2fd2b766193
def Ali:_I:=0x2530cafeabb1224d73abfc86e3a7a0200
def All:_I:=0x32d0a702c9e56d6229e3be384bf5440
def Alm:_I:=60160
def Alp:_I:=2091638546
def Alr:_I:=137088
def Als:_I:=46848
def Alu:_I:=230870481
def Alv:_I:=10243196579
def Alx:_I:=113664
def Alz:_I:=169855725
def AlA:_I:=1412215246
def AlB:_I:=0x124ff601bdb8a0b00bf18cbc4b21edf80
def AlD:_I:=19207723139
def AlE:_I:=44860150
def AlF:_I:=66241922
def AlG:_I:=220116717
def AlI:_I:=66816
def AlJ:_I:=203904
def AlK:_I:=43392
def AlN:_I:=156039723
def AlO:_I:=509567175
def AlP:_I:=-1951525771
def AlR:_I:=0x50756073dc82bb657b4f24b1b9f78c00
def AlS:_I:=53504
def AlV:_I:=1019134350
def AlX:_I:=-0x8f8a926e6a2280a52e0fa8f7826324b9
def AlY:_I:=160512
def AlZ:_I:=104026482
def Al0:_I:=57623169417
def Al1:_I:=134580450
def Al2:_I:=198725766
def Al3:_I:=660350151
def Al4:_I:=179440600
def Al5:_I:=264967688
def Al6:_I:=76830892556
def Al7:_I:=880466868
def Al8:_I:=0x10d21665147fb12cdb6b86e53eda657c0
def Al9:_I:=0xf160215b9588323071ed6e152de6a400
def Ama:_I:=0x17bea9f41b024313478432eab95cef540
def Amb:_I:=0xc75c0e868b7d5d528b8b3a161ce1383c
def Amc:_I:=16768
def Amh:_I:=7284741809
def Ami:_I:=339711650
def Amj:_I:=4987415291
def Amk:_I:=679423300
def Aml:_I:=923481924
def Amm:_I:=679422900
def Amq:_I:=247296
def Amr:_I:=692611443
def Ams:_I:=1019134950
def Amt:_I:=208052964
def Amu:_I:=269160900
def Amv:_I:=397451532
def Amw:_I:=115246338834
def Amx:_I:=1320700302
def AmC:_I:=0x5f4739253a8e2d180e8b04a98e6bdf80
def AmD:_I:=0x180f275ecef29867dc5b0853238ae7ad1
def AmE:_I:=0xa0eac0e7b90576caf69e496373ef1800
def AmF:_I:=0x36efe2053929e21023d4a634e165c9e80
def AmG:_I:=23824
def AmH:_I:=117120
def AmJ:_I:=520132410
def AmK:_I:=1385222886
def AmL:_I:=2038269900
def AmM:_I:=312079446
def AmN:_I:=-20486393158
def AmS:_I:=0x15136c2aa58018222f4d463bae468040
def AmT:_I:=0x1968538164f2b6b114f1df1c25faa20
def AmU:_I:=0x2c7a16749c6aff1382396ef9c82eda19
def AmV:_I:=0xa20e2c758421b168290830cd67eafe4
def AmW:_I:=0x213a026bc1ea3a386c97345904d0340a
def AmX:_I:=0x8ac658cc7c3e631257f70139bebe82c0
def AmY:_I:=0x256142b93a27817f7a2a1ae4256a3a8b4
def AmZ:_I:=0x856e435dd540fd3a86ac4ced588c8e4b
def Am0:_I:=0x1e62a85608c6514387b18926837c0fac
def Am1:_I:=0x63ae074345beaea945c59d0b0e709c1e
def Am2:_I:=0x409f9cbdfb31af47f80e26c79840430
def Am3:_I:=0x2501b14798992b7c5bb955a8ffaa450
def Am4:_I:=0x1e2c042b72b106460e3dadc2a5bcd4800
def Am5:_I:=107008
def Ane:_I:=1358846600
def Anf:_I:=4183277092
def Ang:_I:=448601500
def Anh:_I:=662419220
def Ani:_I:=192077231390
def Anj:_I:=1698557250
def Ank:_I:=2201167170
def Anl:_I:=2996088797
def Anm:_I:=20916385460
def Anw:_I:=0xaaefc3718af4c3b2ae110a78132ca40
def Anx:_I:=0x3f3a447ff08048668de7d2b30ad380c0
def Any:_I:=0x21a42cca28ff6259b6d70dca7db4caf80
def Anz:_I:=0xb36b998b85520c89247af437f3c43a80
def AnA:_I:=0x2e421d997ebf765b72a7ab133f94d640
def AnB:_I:=0x420f7093f3cdcf952b04a9606d1dfc61
def AnC:_I:=-16604
def AnK:_I:=46907000712
def AnL:_I:=3397116500
def AnM:_I:=4569790873
def AnS:_I:=0x168ec1c22f67057e38502cca63a5fb680
def AnT:_I:=0x3f84d0c37c5ec8bab45cadc65ef29500
def AnU:_I:=0x784eb40ba77ac7f681ab998cbe1fe780
def AnV:_I:=0x1a6a2e8b08d6bf04778a9284a81916002
def AnW:_I:=114864
def An9:_I:=16866810136
def Aoa:_I:=2824430492
def Aob:_I:=29138967236
def Aoc:_I:=6274915638
def Aod:_I:=67393418670
def Aoe:_I:=49393902734
def Aof:_I:=23453515356
def Aop:_I:=0x15bb45a581ad9cb6b505ad354be74f080
def Aoq:_I:=0x3461f8048c947b13bbc198ab35df1080
def Aor:_I:=0x8502ddcc59f4234f0c24891ad11d3880
def Aos:_I:=0x848aebee477aa52c222cf1d8ea154a40
def Aot:_I:=0x23f73cced0f9224caa96f0232f5494100
def Aou:_I:=0x2fc8f13cb531f99819439d33ed8bfda40
def Aov:_I:=0x3780c1006969c2fd7f9d89432ec98e180
def Aow:_I:=0x32495c4869d1b51f6d1176ef143ab7800
def Aox:_I:=0x17da9e81425a7e2be31362cb9aea1f90
def Aoy:_I:=0x6086b2925f28a71a3f09489be7ee8a72
def AoI:_I:=8366554184
def AoJ:_I:=5648860984
def AoK:_I:=1560397230
def AoL:_I:=2308704810
def AoM:_I:=26957367948
def AoN:_I:=20486393158
def AoY:_I:=0xcb429c0b2795b588a78ef8e12fd510
def AoZ:_I:=0x1a870ece672cf209e395f7a6c99524b80
def Ao0:_I:=0xf7585592a038596bea64f5197c051180
def Ao1:_I:=0x473bfddc5106c939d68c98c02c16cdfc0
def Ao2:_I:=0x482d761c6cd7c937951118f96aa0b7073
def Ao3:_I:=0xf9a81323f62f88b5c2acd31496939c0
def Ao4:_I:=0x1bbcd003597765fdc7efd71bffa7abec0
def Ao5:_I:=0xe582672195bc1825877d22063cd27f1b
def Ao6:_I:=0x1c991e82832f309bcbc8ded95a50be100
def Ao7:_I:=0x1add80ded38ec324d4fb300bee8ea4dc0
def Ao8:_I:=0x6c6abeb55709f34e1dbddbe8f26261c0
def Ao9:_I:=0x5211cf0286543aff5dd858f631e7d00c0
def Apa:_I:=0x3d4904b39941b1c8edf27ea596bc28e00
def Apb:_I:=0x562310f046a8b0c1345aebfe42a026cc0
def Apc:_I:=0xa92ebb200c2d18aeedb74f0f24b9e5100
def Apd:_I:=0xe46d7070e45cad38c325bce486b2cdc0
def Apo:_I:=13095625042
def App:_I:=1345804500
def Apq:_I:=1987257660
def Apr:_I:=140721002136
def Aps:_I:=576231694170
def Apt:_I:=10191349500
def Apu:_I:=5095671750
def Apv:_I:=6603501510
def Apw:_I:=-9263111596
def Apx:_I:=43708450854
def Apy:_I:=1951525771
def ApX:_I:=0x2277a8e6d6b8cb213a218d5f957377580
def ApY:_I:=0x9d25e80da5bd713b3344ca01a19d3180
def ApZ:_I:=0x73e6c8c808f343ce701e467194d1a580
def Ap0:_I:=0x98111c6d65aa2c53dbd9f06fed993200
def Ap1:_I:=0x45163d22f443ef8e30aa3853f37c5740
def Ap2:_I:=0x933a69f8ec85edf21de2a18cbd34f180
def Ap3:_I:=0x9871f5085db048267dab3aa8e3dfcc0
def Ap4:_I:=0xf9616025567acf1271c074d44840308
def Ap5:_I:=0x3909850a463fc96ae338ddce944b795c0
def Ap6:_I:=0x1298657f55d89126b9d5fe4371d3d0100
def Ap7:_I:=0x7db47c1767912ae29a0c452e7332cf3
def Ap8:_I:=0x12b2ce799ed636139044dd144153d4b00
def Ap9:_I:=-0x13de67a51a0653ef38dd2e6ac4609bf9
def Aqa:_I:=0x2d99f1858ea827a70aa988551afb8d4ce
def Aqb:_I:=0x4f3e8ba11a843d0d669fb78df84b42006
def Aqc:_I:=0x1be4983f00c4d9ba16c0fd652abdb8180
def Aqd:_I:=-0x4f799e9468194fbce374b9ab11826fe4
def Aqe:_I:=0x27df1f10b690bd6db8d89346c9306d100
def Aqf:_I:=0x17d1ce494ea38b4603a2c12a639af7e00
def Aqg:_I:=0x67d68b1ef5ad7e63f66cbce9a890b6200
def Aqh:_I:=0x3e88c06d2a73c89361eefed8902cdff1b
def Aqi:_I:=0x5f0dcc259faa547fda2f59ea8fb1c5dc0
def Aqj:_I:=0x2fd461ed5eda7e8a51cb76b0ca50b0f40
def AqF:_I:=14569480618
def AqG:_I:=706107623
def AqH:_I:=9974821582
def AqI:_I:=9512902416
def AqJ:_I:=1816447819
def AqK:_I:=4987412291
def AqL:_I:=6286024544
def AqM:_I:=180420960
def AqN:_I:=11535227812
def AqO:_I:=2770445772
def AqP:_I:=538321800
def AqQ:_I:=794903064
def AqR:_I:=230492677668
def AqS:_I:=2641400604
def AqT:_I:=40972786316
def AqU:_I:=24763405206
def AqV:_I:=81085588028
def AqW:_I:=13478683734
def AqX:_I:=154843228996
def AqY:_I:=41911487248
def AqZ:_I:=100844681188
def Aq0:_I:=23023519054
def Aq1:_I:=14122152460
def Aq2:_I:=47337027014
def Aq3:_I:=-61459179474
def Aq4:_I:=13709372619
def Aq5:_I:=-461740962
def Arv:_I:=0xd32e01ed438170e67ea94b1b233d8500
def Arw:_I:=0x1a30fc02464a3d89dde0cc559aef8840
def Arx:_I:=0x281e626124236b41af8ef8a5da351440
def Ary:_I:=0x7f8e419f78612d333ddc0bd9ebec4000
def Arz:_I:=0x71d1dfbc1d2704fd3411623b41fa6400
def ArA:_I:=0x9b4f86952ad40dd082a70c18ababf3c0
def ArB:_I:=0xe9e27a9bfdb2c66e1c4971197c7a8c80
def ArC:_I:=-0x2f4b757ce3f76245c2d7267c8ecf8a93
def ArD:_I:=0x26ec68a25b518fc46a79ab544f69b9540
def ArE:_I:=0x19da0aa69556d8e20480e690e98b6af
def ArF:_I:=0x23acc83deb077e51a3532039e9a1ecb5
def ArG:_I:=-0x2530cafeabb1224d73abfc86e3a7a0200
def ArH:_I:=0x38119ffb99a9a3eadb666c517c2d52480
def ArI:_I:=0xe7b4081aa99815c20c1dd4d634dd2e40
def ArJ:_I:=0x2dee59aecb095b8ca26668d7379a4b40
def ArK:_I:=0x6c14ec5b5555fa4b6d22ac44962f4d40
def ArL:_I:=0x2d692b78d9354ac92bd5023f00e46d26
def ArM:_I:=0x8ddc8246ad4f6dc626e8e20e57731e80
def ArN:_I:=0x1f941f50236c9ce9954e4b97d73e7837
def ArO:_I:=0x318b946ef6da5bafe0437f0851d67d48c
def ArP:_I:=0x123b31cd3876fd8eeb041f171bb0d634
def ArQ:_I:=0x113ffe191b38fcc6e3016d7c4f1f1fc5b8
def ArR:_I:=-0x18d6018e6087e8eb07147a057578c2f74
def ArS:_I:=0x820b68f3ca98beff8fbb9c0a207c3e78
def ArT:_I:=0xa834dff2ccfcebc0923344f47487f6d80
def ArU:_I:=0x4b6e0a6c9eba8faf239a32669e5813400
def ArV:_I:=0x5b0036dd3bc7316ad2e36f0cc097c3980
def ArW:_I:=0x5b27f9021a52f3ca97149b738a742f04
def ArX:_I:=-0xeed1cb93a4b0adbd3c9aada110cf0439
def ArY:_I:=0x2394550bacd84e3a055d8f2d9ce761c40
def ArZ:_I:=0x6bb5cf6fb0af4e789029fb0f51c34889
def Ar0:_I:=0x9cfe69f551fc9086df248bc92dd28dd
def Ar1:_I:=0x94369727068c1b726c2559d560f1c700
def Ar2:_I:=0x9c4a8abec5f2515b6b271eae53f9cf60
def Ar3:_I:=0x17fdeadfd7790b3f0bc167d53173c7d00
def Ar4:_I:=0x13d64bf9a778f665ad63d12a1e19d9cf9
def Ar5:_I:=-0x77366dde9c25f79b552f16809a43a7d6
def Ar6:_I:=0xa811e95567896457020e2f17085592e2
def Ar7:_I:=0x2e5a21e6c59c426c567c4f99455131146
def Ar8:_I:=0x1b44053e11c3a90d9966756f1401518ff
def Ar9:_I:=0x19deb722cd6b80d7515465b3dc98c276b
def AsG:_I:=-27072110016
def AsH:_I:=228600838764
def AsI:_I:=384154462780
def AuA:_I:=-0x4059cc6194c5c4bc2a063067eff45c4c
def AuB:_I:=0x2e402d32d85bf32ab5a848a8880a1260
def AuC:_I:=0x852b6c58acf6195e6ed2ab8f6bba2820
def AuD:_I:=0xcf978361e70854178d3391c1a78931c0
def AuE:_I:=0x56eb3f25d49a2633b92a62e6e3b015c0
def AuF:_I:=0x242a53a55cb6e8856bbba9fe58c78c80
def AuG:_I:=0xc32343e70d68e2312766094ec5bd640
def AuH:_I:=0x51d15e2e98089a1a406f80a98ee15a80
def AuI:_I:=0x44432c356bac2d4268d8c41ccd9bb5c0
def AuJ:_I:=0x2fa39c929d47168c07458254c735efc0
def AuK:_I:=0x1572a09056fcd9022964b5ff2c466780
def AuL:_I:=0x13d9813d16dd9eba585cf64dfdabce900
def AuM:_I:=0x4854a74ab96dd10ad77753fcb18f1900
def AuN:_I:=0xcd9c958dcb9c4a13025bc08d8eb3c2c0
def AuO:_I:=0xef051fca9afb3307ec2cffdf09ee5040
def AuP:_I:=0x4a8c438bde80542674db13541f1440
def AuQ:_I:=0x785b27236c6a41c50eace9f18e9f3cc0
def AuR:_I:=0x19a09d9009f6dc74541506e081a44c60
def AuS:_I:=0x904e45179cc06705676dc0aa94cdaca0
def AuT:_I:=0xddb7b80296417cf7964fee38fa60c520
def AuU:_I:=0xaa5da9d88153fdb367ecc3531d87f780
def AuV:_I:=0x4d6972eaf98115f22ee22d8e65931880
def AuW:_I:=0x4ce5d9337154edca0f25c41fc6aaeb00
def AuX:_I:=0x30943a666264c773cd90d242bd424720
def AuY:_I:=0x629492da17fec68ddc2894a7e9cc9f0
def AuZ:_I:=0xac06c13b0ea64bc5c80e408a4c460c20
def Au0:_I:=0x48013068151959fe5742498b83d5fb60
def Au1:_I:=0x3e44112e83e1767f087c63e592404270
def Au2:_I:=0xf9d8beae182c8801a7b6d3756797a258
def Au3:_I:=0x10f33b54209f742c2330cb0cad442aa70
def Au4:_I:=0x91c4f3a7fd5368a67349b97f4277b4d8
def Au5:_I:=0x18ded215a29ee9a43f530b722d0e4240
def Au6:_I:=0xa1a1bca8f26fcf3aeb521f0cd54f2360
def Au7:_I:=0x11411b78eb497caf507eb2e639d9644b0
def Au8:_I:=0x1280d8a3cc4c95be2ddcaad47fd5228
def Au9:_I:=0x1afee93a60aa48c608f0377684abe6300
def Ava:_I:=0x1333de3935f6724d756233cfe269e4ac0
def Avb:_I:=0x7193c6905637fe779a9dd78cbe5aa500
def Avc:_I:=-0x26199972527d517e23e14d81e011722d
def Avd:_I:=0xb9087665fafdd96dca9eac4cfe53590
def Ave:_I:=0x7998f48ba6e2b896d5295e5fe44a2eb0
def Avf:_I:=0xec357cd3b06e0bc4f1c9dffe52f18d00
def Avg:_I:=0x761abe69d83705e278e4efff2978c680
def Avh:_I:=0x24e330d81ec267e7e39a36dde4d9af71
def Avi:_I:=0x2c4a0767b114a234ed55d9ffaf8d4a700
def Avj:_I:=0x3192433fe366cf9fa0f87789814238cc0
def Avk:_I:=0x82c9650a0f874fd30ac2d242ef6c54c0
def Avl:_I:=0x15ff6ddad1b89148dd91809e76c60f340
def Avm:_I:=0x279444ce71ccade05d29f1102e1ba2c0
def Avn:_I:=0x6ea992885c4737b7aacea499ae8d0e53
def Avo:_I:=0x12a89d5306223e2a0b619fd8abe40ef80
def Avp:_I:=0x349360894ae48b0fcb2af8e78032bf040
def Avq:_I:=0x1f809c5ca9a0cbcd8516d2017b029000
def Avr:_I:=0xefb8f7722dd242fab756df1d1d0bc000
def Avs:_I:=0x18cdedf7fd38fb435ea9ba91ebea8f180
def Avt:_I:=0x9c314c6f54de3356bdf70c6b9f22a840
def Avu:_I:=0xfb68f82ecf2255c534188a5ce6659e6
def Avv:_I:=0x99fa9591f943cf6582469badb045caba
def Avw:_I:=0x1791d744636b380a7ce24cf8b59986d9
def Avx:_I:=0xe63476e74770971dc959252df375984
def Avy:_I:=0xada326d19c26dc611ffa149209461a27
def Avz:_I:=0x4890956c8450f21e2150b91ecd1e844c0
def AvA:_I:=0x53c02e0b862b1be4c3da8d571ce091b40
def AvB:_I:=0x176558401d4067112c61d0041696ae640
def AvC:_I:=0x6f9260fc031366e85b03f594aaf6e0600
def AvD:_I:=0xc62e51bbdb696ebf810dfc214759f523
def AvE:_I:=0x1cca9cd917aacc8794fa7ba80efa6813
def AvF:_I:=0x138db4092370c9e66e5638965534ef335
def AvG:_I:=0x421859aa848914d4d6a09f6201ada110
def AvH:_I:=-0x78fe91969a9c5805cb744a190c709cc
def AvI:_I:=0x50d09514d693a00d7831fd839ea58b3b
def AvJ:_I:=0xcd591b42dc18d3fdaffe39ec5074ba9a
def AvK:_I:=0x1086166aa122453535a827d8806b68440
def AvL:_I:=0xdcb72be8e70bb3c474a2c82cd10f1bc0
def AvM:_I:=0x45aaa5b7b5e491914e80b99fb679af00
def AvN:_I:=0x4348ab4d68ad82b2424bca0110259c944
def AvO:_I:=0x81eb6e332a5136fda5eb935a8cbae30cf
def AvP:_I:=0xf02cdfa8e641c7cfbf3624119f636687
def AvQ:_I:=0x36b19567a964f8acc10c5d455312829c
def AvR:_I:=0xb36c737917240730b0ca1aad80644c36
def AvS:_I:=0xa9d74c96b253cfdbb63006083d032d94
def AvT:_I:=0x428edd2dacf2dee903a4b49a4aaf8e1b
def AvU:_I:=0x91885f8511b528727cd531e96d6cbaa4
def AvV:_I:=0x74adaf1d7c103f816ed7b2469bb60d84
def AvW:_I:=0x2243d27f1ff98c0a2ffbedfbccf6b5aa5
def AvX:_I:=0x3077b58e7c654375fa0a9d15b2303240
def AvY:_I:=0x1e962d3be631ebd24f9a4e1f12f37c2c0
def AvZ:_I:=0x1bca3c57513a4525744700d8022d55500
def Av0:_I:=0x1027e72f7ecc6bd1fe0389b1e61010c0
def Av1:_I:=0x1bd37558e89f497417db8d4c98be645b0
def Av2:_I:=0xc3061abdc4b5051480a5c1693d2d7440
def Av3:_I:=0x39f364640479a1e7380f2338ca68d2c0
def Av4:_I:=0xfa313ad0c53f922cfd1313604eb8d170
def Av5:_I:=0xdfa01482ea31dfd90d1c0ffd41d525e0
def Av6:_I:=0x1573cb1e4cb412086eccb1b3e9e1f3b40
def Av7:_I:=0x1a40901a2d4479c7627d2275170040980
def Av8:_I:=0x1bc27d6a9799c7ec443e4ef52f915ce09
def Av9:_I:=0xb7d384cf23d990b1360847531d127c80
def Awa:_I:=0x1ec6580b6c44643607c0a7f560b39571b
def Awb:_I:=0x8f8a926e6a2280a52e0fa8f7826324b9
def Awc:_I:=0xeed1cb93a4b0adbd3c9aada110cf0439
@[reducible] def Awd:List FQ.C:=[_lc [Ft,Gr] [1,1]]
theorem Awe:FQ.YKv 1 Awd=true:=by decide +kernel
@[reducible] def Awf:List FQ.C:=[_lc [AC,CD,BI] [1,1,1],_lc [NU,Fs,Pu] [1,1,1],_lc [.le (.sub xv0 xv1) (.mul (2) (.k 28)),P2,.le (.add (.k 57) xk1) xv0] [1,1,1]]
theorem Awg:FQ.YKv 2 Awf=true:=by decide +kernel
@[reducible] def Awh:List FQ.C:=[_lc [BI,.le xv2 (.sub xv0 (.mul (2) xv3)),BT,.le (.add (.neg xk1) xk1) xv2,CD] [1,1,2,1,1]]
theorem Awi:FQ.YKv 4 Awh=true:=by decide +kernel
@[reducible] def Awj:List FQ.C:=[_lc [.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (6) (.k 64)),Iz,.eq xv2 (.sub (.add (.mul (2) xv4) xv3) xv1),.le xv1 (.k 44),.le (.add (.k 53) xk1) xv0,M7] [1,4,-4,8,4,8],_lc [.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (-2) (.k 64)),Bs,Hz,Kw,.le (.sub xv1 xv4) (.mul (2) (.k 16))] [1,-4,4,4,4],_lc [IH,.eq (.mul (4) (.add (.sub xv1 xv2) xv3)) (.mul (2) (.k 64)),H3,A7,IF,.le xv2 (.k 65)] [12,1,6,-6,2,10]]
theorem Awk:FQ.YKv 5 Awj=true:=by decide +kernel
@[reducible] def Awl:List FQ.C:=[_lc [Mx,.le (.sub xv3 xv4) (.mul (2) xk7),Ay,LN,.le (.mul (4) (.add (.sub xv0 xv3) xv1)) (.neg (.k 64))] [4,4,4,4,1],_lc [Mx,Aw,Ts,.le (.sub xv5 xv4) (.mul (2) xk7),.le (.mul (4) (.add (.sub xv0 xv5) xv1)) (.neg (.k 64))] [4,4,4,4,1],_lc [AJ,El,Bs,.le xk4 (.sub (.mul (2) xv5) xv1),M6,PR,.eq (.mul (4) (.add (.sub xv5 xv4) xv1)) (.mul (5) (.k 64))] [10,-6,-6,2,12,10,1],_lc [Fs,.le xv1 (.sub (.add (.mul (2) xv2) xv3) (.mul (4) xv0)),EF,.le (.sub (.add (.add (.sub (.mul (2) xv2) xv1) xk1) xv4) xv5) xk0,A8] [-5,1,1,1,1],_lc [Agy,Agz,A8,.le xv1 (.sub (.add (.mul (2) xv0) xv4) (.mul (4) xv5)),Bs] [1,1,-5,1,1],_lc [AJ,Ao,Bg,Aw,Er,.eq xv5 (.mul (3) (.k 64)),.le (.sub xv4 xv0) (.mul (2) (.k 63))] [5,3,3,3,1,-4,6],_lc [AJ,P3,Ab,.le (.sub xv3 xv0) (.mul (2) (.k 15)),M7,.le (.add xv5 xv2) xk1,.le (.sub (.mul (4) xv4) (.mul (2) (.add xv3 xv5))) xv1] [2,1,-2,2,4,2,1],_lc [BA,Aw,M7,Ao,.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv4))) (.add (.mul (3) (.sub xv3 xv0)) xv2),EE,KE] [1,3,4,3,1,2,6],_lc [An,Fg,Tr,AaF,LO,BT,Px] [2,1,2,1,2,2,1],_lc [An,Ao,Dx,.le (.add (.add xv5 xv2) xv0) xk1,CS,AL,LO] [7,1,1,3,1,2,3],_lc [An,AV,BX,CQ,Akb,C4,Adi] [3,2,1,1,-4,3,6]]
theorem Awm:FQ.YKv 6 Awl=true:=by decide +kernel
@[reducible] def Awn:List FQ.C:=[_lc [Bc,KA,.le (.add (.k 57) xk1) xv5,Av,Bo,An,.le (.add xv1 xv0) xv6,.eq (.mul (4) (.add (.sub xv3 xv5) xv4)) (.mul (3) (.k 64))] [4,12,4,4,12,28,12,-1],_lc [An,BX,XI,Tk,PQ,Ad2,XS,EM] [3,3,3,1,3,8,2,4],_lc [Dt,Ay,Ah9,VE,Gb,.le (.mul (2) (.add xk0 xk1)) (.sub xv2 xv6),Pv,Eb] [1,3,3,3,4,3,6,5],_lc [BA,LF,Qs,Ao,M7,XK,Aib,Acc] [3,1,8,3,4,3,2,3],_lc [IH,Ah0,VC,G6,S4,.le (.mul (2) (.add xk0 xk1)) (.sub xv5 xv6),Acc,Ax] [4,6,3,5,1,3,3,3],_lc [Dt,Gb,Ay,.le (.mul (2) (.add (.k 21) xk1)) (.sub xv0 xv4),.le (.mul (2) (.add xk1 xk1)) (.sub xv2 xv6),.le xv0 (.k 44),Ah9,VF] [1,4,3,2,3,8,3,3],_lc [An,AV,Av,Bc,FP,Mm,Aj3,.le (.mul (2) (.add (.k 31) xk1)) (.sub xv6 xv5)] [14,4,2,2,2,6,1,2],_lc [AJ,BY,CO,Qv,Akb,Ab,A8,.le (.sub xv6 xv0) (.mul (2) (.k 64))] [3,1,-1,1,-2,-5,-1,3]]
theorem Awo:FQ.YKv 7 Awn=true:=by decide +kernel
@[reducible] def Awp:List FQ.C:=[_lc [Dt,Ad3,Hq,Eb,.le xk2 (.sub (.add (.mul (3) xv4) xv6) (.mul (2) xv3)),Bo,Lw,.eq (.mul (4) (.add (.sub xv5 xv0) xv7)) (.mul (6) (.k 64))] [4,12,8,14,6,6,12,-3],_lc [Dm,Fo,QB,.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv4)) xv6),Hq,FK,.le (.sub xv3 xv6) (.mul (2) (.k 21)),.le (.add (.add (.sub (.sub (.sub (.mul (8) xv7) (.mul (4) xv0)) (.k 34)) (.mul (31) xv4)) xv2) xv6) xv5,.eq (.mul (4) (.add (.sub xv7 xv3) xv0)) (.mul (6) (.k 64))] [36,126,3,11,28,8,14,3,-6],_lc [.le xv0 (.k 52),Vu,Bt,.ge (.mul (2) (.sub (.mul (3) xv7) (.mul (2) xv5))) (.add (.mul (3) (.sub xv6 xv1)) xv3),HA,Av,BY,.eq (.mul (4) (.add (.sub xv0 xv7) xv4)) (.mul (6) (.k 64))] [12,4,12,4,8,12,8,-3],_lc [EE,.eq xv2 (.sub xv3 xv4),.le (.add (.sub (.mul (4) xv1) (.mul (3) xv0)) xv5) (.sub (.mul (2) xv2) xv4),.le xv6 (.mul (3) (.k 64)),.le xv2 xk9,M9,Ay,.le (.sub (.mul (4) xv7) (.mul (2) (.add xv3 xv0))) xv6,Ao] [8,-2,2,1,6,4,2,1,16],_lc [Sh,.le xv3 (.mul (3) (.k 64)),Ax,Ay,VN,.le xv0 xk9,M9,.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv4) (.sub (.mul (2) xv0) xv2),.le (.sub (.mul (4) xv7) (.mul (2) (.add xv1 xv6))) xv3] [-2,1,2,16,8,6,4,2,1],_lc [An,A4,Ls,Hx,.le (.add xv6 xv0) xv1,QD,.ge (.mul (2) (.sub (.mul (3) xv5) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv6)) xv1),.eq (.mul (4) (.add (.sub xv7 xv5) xv2)) (.mul (6) (.k 64))] [12,8,12,8,12,12,4,-3],_lc [IH,Ah0,VC,.le (.add xv4 (.mul (3) xv5)) xv6,Ax,.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv0))) (.add (.mul (3) (.sub xv6 xv3)) xv2),MW,.le (.sub xv7 (.mul (2) xv5)) (.mul (4) xk0),G6] [8,12,6,6,12,2,9,9,10],_lc [Dt,Ay,.eq xv6 (.sub (.add (.mul (2) xv1) xv2) xv0),.le xv2 (.add xk1 (.sub xv2 xv7)),.le (.sub (.add (.add (.sub (.mul (2) xv0) xv6) xk1) xv4) xv2) xk0,VF,.le (.sub xv2 xv7) (.mul (2) xk0)] [1,3,2,1,2,3,1],_lc [Agy,Agz,.eq xv1 (.sub (.add (.mul (2) xv6) xv3) xv0),Ay,.ge (.mul (2) (.sub (.mul (3) xv0) (.mul (2) xv6))) (.add (.mul (3) (.sub xv3 xv4)) xv2),.le xv3 (.add xk1 (.sub xv3 xv7)),.le (.sub xv3 xv7) (.mul (2) xk0)] [2,3,2,3,1,1,1],_lc [An,AV,Av,Bc,M8,Mm,Lu,Aj3,Cg] [14,6,2,2,2,5,-1,1,1]]
theorem Awq:FQ.YKv 8 Awp=true:=by decide +kernel
@[reducible] def Awr:List FQ.C:=[_lc [An,El,.le (.add (.sub (.mul (4) xv5) (.mul (3) xv6)) xv0) (.sub (.mul (2) xv7) xv1),Iz,.le (.add xv6 xv5) xv8,AdS,.le (.mul (2) (.add (.k 22) xk1)) (.sub xv4 xv8),Ay,M6,.eq (.mul (4) (.add (.sub xv7 xv4) xv1)) (.mul (5) (.k 64))] [2,-6,2,6,6,16,6,14,12,1],_lc [An,.le (.mul (2) (.add (.k 21) xk1)) (.sub xv1 xv2),.ge (.mul (2) (.sub (.mul (3) xv1) (.mul (2) xv3))) (.add (.mul (3) (.sub xv4 xv5)) xv2),.eq xv6 (.sub (.add (.mul (2) xv3) xv4) xv1),Hx,.le xv4 (.add xk1 (.sub xv4 xv7)),.le (.sub xv4 xv7) (.mul (2) xk1),KK,.le (.add xv5 xv0) xv2,.eq (.mul (4) (.add (.sub xv8 xv1) xv6)) (.mul (6) (.k 64))] [3,2,1,4,4,1,1,4,3,-1],_lc [BA,LF,Aib,CP,QD,Fw,.le (.sub xv5 xv8) (.mul (2) xk1),Ao,.le xv5 (.add xk1 (.sub xv5 xv8)),Lh] [3,1,2,4,4,4,1,3,1,-1],_lc [Dm,Ax,.le (.sub xv2 xv5) (.mul (2) xk1),KF,Hq,.le (.add xv7 xv4) xv8,.le (.mul (2) (.add (.k 21) xk1)) (.sub xv3 xv8),.le xv2 (.add xk1 (.sub xv2 xv5)),.ge (.mul (2) (.sub (.mul (3) xv3) (.mul (2) xv1))) (.add (.mul (3) (.sub xv2 xv7)) xv8),.eq (.mul (4) (.add (.sub xv6 xv3) xv0)) (.mul (6) (.k 64))] [4,3,1,4,4,3,2,1,1,-1],_lc [AJ,Ao,Bg,Aw,Ax,Bz,M9,Bv,.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (2) (.k 64)),.le (.sub xv8 xv0) (.mul (2) (.k 31))] [10,14,6,6,2,2,12,-6,1,10]]
theorem Aws:FQ.YKv 9 Awr=true:=by decide +kernel
@[reducible] def Awt:List FQ.C:=[_lc [AJ,.le xv1 (.k 99),.le (.add (.k 52) xk1) xv2,BT,Fw,.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv2) (.mul (4) xv5)) xv6) xv0)) (.mul (4) xv1)) (.mul (10) xv7)) (.mul (48) xv3)) (.k 28)) xv8,.eq xv5 (.sub (.add (.mul (2) xv4) xv6) xv9),.le xv8 (.k 30),Bi,.le (.sub xv9 xv0) (.mul (2) (.k 21)),.eq (.mul (4) (.add (.sub xv2 xv9) xv5)) (.mul (6) (.k 64))] [20,16,220,192,40,4,20,4,40,40,15]]
theorem Awu:FQ.YKv 10 Awt=true:=by decide +kernel
@[reducible] def Awx:List FQ.C:=[_lc [Agr,Aa,AQ,Ak,Ad,AA,Bn,AB,Av,Ap,Aq,Ar,As] [1,-66416,Ake,Akd,Ake,Akf,Akd,Ake,AlI,Akg,Akh,Aki,929],_lc [Agr,Aa,AQ,Ak,Ad,AA,Bn,AB,Av,Aq,Ar,NF,Ags] [1,-66416,Ake,Akd,Ake,Akf,Akd,Ake,AlI,Akh,Aki,929,Akg],_lc [Agr,Av,AB,AA,Bn,Ak,Ad,AQ,Ap,Pc,WJ,IQ,Ee] [1,AlI,Ake,Akf,Akd,Akd,Ake,Ake,Akg,Akh,Aki,929,AnC],_lc [Agr,Ags,Av,AB,AA,Bn,Ak,Ad,AQ,Pc,WJ,NF,Ee] [1,Akg,AlI,Ake,Akf,Akd,Akd,Ake,Ake,Akh,Aki,929,AnC],_lc [Agr,Av,AB,Ad,AA,Bn,Ak,AQ,Ap,Pc,WJ,NF,Dh] [1,AlI,Ake,Ake,Akf,Akd,Akd,Ake,Akg,Akh,Aki,929,AnC],_lc [Agr,Av,AB,Ad,AA,Bn,Ak,AQ,Ap,Pc,WJ,NF,EZ] [1,AlI,Ake,Ake,Akf,Akd,Akd,Ake,Akg,Akh,Aki,929,16604],_lc [Agr,Af,I1,AL,AA,Bn,Jg,Ae,Av,Ap,Pc,DX,IQ,La] [1,Alm,83584,Akd,Akf,Ak7,Ake,Ak7,133632,Akg,Akh,Aki,929,-9084],_lc [Agr,A0,I1,An,AA,Bn,BT,Jg,Ae,Ap,Pc,DX,IQ,Gw] [1,AkF,AkF,157056,Akf,Akd,AlI,Ake,Akd,Akg,Akh,Aki,929,5956],_lc [Agr,AK,Gs,I1,A3,AA,Bn,Af,An,AdN,Ap,Pc,DX,IQ] [1,41792,Ake,Alx,18768,Akf,66416,AmG,AmG,66416,Akg,Akh,Aki,929],_lc [Agr,Gs,Ae,I1,An,AA,Bn,A0,Ab,Ap,Pc,DX,IQ,Gw] [1,Ake,Akd,AkF,Akd,Akf,Akd,Akd,-133632,Akg,Akh,Aki,929,5956],_lc [Agr,Af,I1,AdN,AA,A0,Bn,An,Gs,Ap,Pc,DX,IQ,Gw] [1,21696,Alx,68544,Akf,25152,68544,21696,Ake,Akg,Akh,Aki,929,532],_lc [Agr,Af,Ae,TJ,AA,Ao,AL,Gs,Ap,Pc,DX,IQ,Av,La] [1,98048,Alx,121472,Akf,7808,AlJ,Ake,Akg,Akh,Aki,929,368768,-18556],_lc [Agr,Ae,I1,An,AA,Bn,BT,AK,Gs,Ap,Pc,DX,IQ,Gw] [1,Akd,AkF,180480,Akf,Akd,Akd,Als,Ake,Akg,Akh,Aki,929,5956],_lc [Agr,AP,I1,F4,AA,Bn,MH,Ai,Ap,Pc,DX,IQ,AW,Gw] [1,Akd,AkF,Ake,Akf,Akd,Akd,Alr,Akg,Akh,Aki,929,Alx,5956],_lc [Agr,Ags,Af,I1,AL,AA,Bn,Jg,Ae,Av,Pc,WJ,NF,La] [1,Akg,Alm,83584,Akd,Akf,Ak7,Ake,Ak7,133632,Akh,Aki,929,-9084],_lc [Agr,Ags,I1,An,AA,Bn,BT,Jg,Ae,A0,Pc,WJ,NF,Gw] [1,Akg,AkF,157056,Akf,Akd,AlI,Ake,Akd,AkF,Akh,Aki,929,5956],_lc [Agr,Ags,AK,Gs,I1,A3,AA,Bn,Af,An,AdN,Pc,WJ,NF] [1,Akg,41792,Ake,Alx,18768,Akf,66416,AmG,AmG,66416,Akh,Aki,929],_lc [Agr,Ags,Ae,I1,An,AA,Bn,A0,Ab,Gs,Pc,WJ,NF,Gw] [1,Akg,Akd,AkF,Akd,Akf,Akd,Akd,-133632,Ake,Akh,Aki,929,5956],_lc [Agr,Ags,Af,I1,AdN,AA,A0,Bn,An,Gs,Pc,WJ,NF,Gw] [1,Akg,21696,Alx,68544,Akf,25152,68544,21696,Ake,Akh,Aki,929,532],_lc [Agr,Ags,Af,Ae,TJ,AA,Ao,AL,Gs,Pc,WJ,NF,Av,La] [1,Akg,98048,Alx,121472,Akf,7808,AlJ,Ake,Akh,Aki,929,368768,-18556],_lc [Agr,Ags,I1,An,AA,Bn,BT,AK,Gs,Ae,Pc,WJ,NF,Gw] [1,Akg,AkF,180480,Akf,Akd,Akd,Als,Ake,Akd,Akh,Aki,929,5956],_lc [Agr,Ags,AP,I1,F4,AA,Bn,MH,Ai,Pc,WJ,NF,AW,Gw] [1,Akg,Akd,AkF,Ake,Akf,Akd,Akd,Alr,Akh,Aki,929,Alx,5956],_lc [Agr,AP,Ae,Am,AA,Bn,Av,A0,Gs,Ap,Pc,WJ,.le (.add (.mul (-6) (.k 64)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) YKx,E0] [1,Akd,AkF,AkF,Akf,Akd,AlI,Akd,Ake,Akg,Akh,Aki,929,11812]]
theorem Awy:FQ.YKv 14 Awx=true:=by decide +kernel
@[reducible] def Awz:List FQ.C:=[_lc [Agr,An,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Ap,Pc,DX,IQ,Gw] [1,Als,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akg,Akh,Aki,929,25188],_lc [Agr,Ags,Af,Ae,H6,AA,Bn,BZ,AP,Gs,An,Pc,WJ,NF,Gw] [1,Akg,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Als,Akh,Aki,929,25188],_lc [Agr,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Ap,Pc,DX,IQ,An,Gw] [1,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akg,Akh,Aki,929,Als,25188],_lc [Agr,AP,Af,H6,AA,BZ,An,Bn,Gs,Ap,Pc,DX,IQ,Ae,Gw] [1,96896,Ak7,Am5,Akf,AlS,Als,Alm,Ake,Akg,Akh,Aki,929,Amc,25188],_lc [Agr,An,Af,BZ,H6,AA,Bn,Ae,Gs,Ap,Pc,DX,IQ,AP,Gw] [1,Als,Ak7,AlS,Am5,Akf,Alm,Amc,Ake,Akg,Akh,Aki,929,96896,25188],_lc [Agr,Ags,Af,Ae,H6,AA,Bn,BZ,AP,Gs,Pc,WJ,NF,An,Gw] [1,Akg,Ak7,Amc,Am5,Akf,Alm,AlS,96896,Ake,Akh,Aki,929,Als,25188],_lc [Agr,Ags,Af,H6,AA,BZ,An,Bn,Gs,AP,Pc,WJ,NF,Ae,Gw] [1,Akg,Ak7,Am5,Akf,AlS,Als,Alm,Ake,96896,Akh,Aki,929,Amc,25188],_lc [Agr,Ags,Af,BZ,H6,AA,Bn,Ae,Gs,An,Pc,WJ,NF,AP,Gw] [1,Akg,Ak7,AlS,Am5,Akf,Alm,Amc,Ake,Als,Akh,Aki,929,96896,25188],_lc [Ahy,An,GH,Ah,A3,Af,AA,Bn,Ag,Gs,Aq,DX,EN,U0,Ags] [1,18368,47248,AkF,18768,AmG,Akf,66416,18368,Ake,Akg,Akh,Aki,929,53264],_lc [Ahy,Af,Ee,An,Ey,GV,Bn,Ah,AA,Gs,Aq,DX,As,DP,Az] [1,Ak7,-1564,Als,12272,41232,Alm,Amc,Akf,Ake,Akg,Akh,Aki,929,18928],_lc [Ahy,Af,Ee,An,GV,Ah,Bn,AhA,Az,Gs,Aq,DX,EN,DP,AhB] [1,Ak7,-1564,Als,AlS,Amc,Alm,Akf,6656,Ake,Akg,Akh,Aki,929,21459],_lc [Ahy,Af,Ah,Ey,GV,Bn,Az,An,AA,Gs,Aq,Ar,EN,DP,EW] [1,Ak7,Amc,12272,41232,Alm,18928,Als,Akf,Ake,Akg,Akh,Aki,929,1564],_lc [Ahy,AT,Bp,Ah,AP,GV,Bn,AhA,An,Gs,Aq,DX,EN,DP,EZ] [2,111512,17242,205208,141118,64090,163238,18374,333962,AkF,13300,6372,9702,1858,24587],_lc [Ahy,AT,Bp,Ah,AP,GV,Bn,Gs,AhA,An,Aq,DX,EN,DP,Js] [2,111512,17242,205208,141118,64090,163238,AkF,18374,333962,13300,6372,9702,1858,24587],_lc [Ahy,AT,Bp,Ah,AP,GV,Bn,AhA,An,Gs,Aq,DX,EN,DP,DT] [2,111512,17242,205208,141118,64090,163238,18374,333962,AkF,13300,6372,9702,1858,24587],_lc [Ahy,Ac,AhD,Af,AhA,AhK,Ao,NZ,Adh,Gs,Aq,Ah,Os,I8,Av] [1,-89840,Aki,Alx,Akf,32045,AkF,Alr,250752,Ake,Akg,AlY,929,Akh,478080],_lc [Ahy,Af,Ac,Ab,AhD,AhK,Bn,An,Ah,Gs,Aq,AhA,Os,I8,NZ] [1,Ak7,-6256,-60160,Aki,32045,Alm,Am5,76928,Ake,Akg,Akf,929,Akh,AlS],_lc [Ahy,Av,Ac,AhD,Af,F4,AhA,AhK,Ao,Adh,I8,NZ,Aq,Ah,Os,AO] [1,478080,-89840,Aki,Alx,Ake,Akf,32045,AkF,250752,Akh,Alr,Akg,AlY,929,AkF],_lc [Ahy,Bn,Ax,AQ,A3,Ah,AhK,Af,An,Gs,Aq,YT,AhA,ON,.le (.mul (15) (.k 64)) YKt] [1,66416,28880,18368,18768,41792,32045,AmG,65616,Ake,Akg,Aki,Akf,Akh,929],_lc [Ahy,XW,AhA,KA,AhK,Bn,BU,Af,Av,Gs,Aq,DX,EN,ER,Di] [1,68544,Akf,45120,32045,45120,91968,45120,AlK,Ake,Akg,Akh,Aki,929,-5324],_lc [Ahy,AhA,H0,An,AhK,Bn,HY,AK,Di,Gs,Aq,DX,EN,ER,Ah] [1,Akf,AkF,Alx,32045,Akd,Akd,Alx,5956,Ake,Akg,Akh,Aki,929,AkF],_lc [Ahy,EU,Ah,AhK,AhA,Bn,An,Az,Gs,Aq,DX,As,DO,Af,Dk] [1,AlS,Amc,32045,Akf,Alm,Als,Alm,Ake,Akg,Akh,Aki,929,Ak7,-1564],_lc [Ahy,AhA,OV,ET,AhK,Bn,BU,F4,AO,Aq,Ar,EN,DP,AK,Dl] [1,Akf,18048,41472,104237,Akd,100992,Ake,AkF,Akg,Akh,Aki,929,Alr,AnC],_lc [Ahy,Az,An,Dl,AhK,Bn,AK,Jg,FN,Aq,Ar,EN,DP,ET,AhA] [1,Als,Akd,5956,32045,Akd,Alr,Ake,Akd,Akg,Akh,Aki,929,AkF,Akf],_lc [Ahy,Ah,G8,AhA,FM,AhK,Bn,OV,Gs,Aq,Ar,EN,DP,AK,Dl] [1,99200,99200,Akf,61312,183597,Akd,37888,Ake,Akg,Akh,Aki,929,37888,-41404],_lc [Ahy,FM,OV,AK,AhA,AhK,Bn,G8,Gs,Aq,Ar,EN,DP,Ah,Dl] [1,61312,37888,37888,Akf,183597,Akd,99200,Ake,Akg,Akh,Aki,929,99200,-41404]]
theorem AwA:FQ.YKv 15 Awz=true:=by decide +kernel
@[reducible] def AwB:List FQ.C:=[_lc [Agr,Kl,AP,TJ,CL,AA,Bn,AK,An,Gs,Ap,Pc,DX,IQ,J8,La] [1,Akd,Alx,AlJ,Akd,Akf,Akd,Alr,Akd,Ake,Akg,Akh,Aki,929,Akd,-39164],_lc [Agr,Ags,AP,TJ,CL,AA,Bn,AK,An,Gs,Kl,Pc,WJ,NF,J8,La] [1,Akg,Alx,AlJ,Akd,Akf,Akd,Alr,Akd,Ake,Akd,Akh,Aki,929,Akd,-39164],_lc [Ahy,AG,.le (.add (.mul (2) YKw) YJO) (.add xv7 xv4),Az,Af,Au,AA,Bn,An,Av,Gs,Aq,DX,EN,U0,Ags] [5,18932,AlY,AmH,AlJ,AlY,45935,Amq,AlK,130176,58560,33250,15930,24255,4645,AnW],_lc [Ahy,Af,Ac,AaK,AA,Bn,Ah,Av,Gs,Aq,Qb,E5,DO,Abi,Ags] [1,Ak7,-6256,26752,Akf,Alm,AkF,6656,Ake,Akg,23566,Aki,929,Akh,65776],_lc [Ahy,Af,Ac,AaK,AA,Bn,Ah,Av,Gs,Aq,Qe,Ags,ER,Abl,I8] [1,Ak7,-6256,26752,Akf,Alm,AkF,6656,Ake,Akg,21901,65776,929,Aki,Akh],_lc [Ahy,Ux,Ac,AP,Abi,AcV,AA,Bn,AhJ,Gs,Aq,Ags,AaK,Os,Abl,Ag] [1,Akd,AmG,180480,Akh,105627,Akf,Akd,AlJ,Ake,Akg,413424,Alx,929,Aki,Alr],_lc [Ahy,Tv,Ac,Az,AK,AcV,AA,Bn,An,Gs,Aq,Ags,AaK,Os,Abl,Abi] [1,Akd,AmG,AkF,Alr,3675,Akf,Akd,AlI,Ake,Akg,5616,Ake,929,Aki,Akh],_lc [Ahy,Ac,AP,AhJ,Bn,AcV,AA,Abi,Ux,Ai,Gs,Aq,Ags,AaK,Os,Abl,AW] [1,AmG,AlK,AlI,Akd,37083,Akf,Akh,Akd,Alr,Ake,Akg,139248,45120,929,Aki,Alr],_lc [Ahy,Tv,Ac,Az,F4,AcV,AA,Bn,Ai,An,Aq,Ags,AaK,Os,Abl,Abi,AW] [1,Akd,AmG,AkF,Ake,3675,Akf,Akd,Alr,AlI,Akg,5616,Ake,929,Aki,Akh,Alx],_lc [Ahy,Af,Ac,AaK,Ah,Bn,AhA,Av,Gs,Aq,Abl,AhR,.le YJO (.sub (.mul (4) YKw) (.k 64)),Abi,AhB] [1,Ak7,-6256,26752,AkF,Alm,Akf,6656,Ake,Akg,Aki,929,16857,Akh,7535],_lc [Ahy,Af,OQ,An,AhR,Ac,Bn,Az,Av,Gs,Aq,ZN,HE,AF,Abl,AhB] [1,Ak7,Akh,Ak7,929,-6256,Alm,AkF,Akd,Ake,Akg,6709,-9187,AlS,Aki,7535],_lc [Ahy,Af,OQ,An,Ja,AhR,Bn,Az,Av,Gs,Aq,ZN,Ac,AF,Abl,AhT] [3,Akd,9558,Akd,Akf,2787,180480,70272,270720,35136,19950,20127,-18768,AlY,14553,-13418],_lc [Ahy,Af,OQ,An,DS,AhR,Bn,Az,Av,Gs,Aq,ZN,Ac,AF,Abl,AhA] [1,Ak7,Akh,Ak7,7535,929,Alm,AkF,Akd,Ake,Akg,6709,-6256,AlS,Aki,1652],_lc [Ahy,Aj,Av,Gs,CX,Af,AA,Ah,Au,Ags,AhU,Aq,Ar,EN,DP,Dh] [1,67968,180480,Ake,22272,45696,Akf,45696,AkF,50160,-45696,Akg,Akh,Aki,929,17380],_lc [Ahy,Ah,AhU,Av,Au,Af,AA,AP,KC,Ags,Gs,Aq,DX,EN,ER,Di] [1,Akd,-180480,314112,180480,Akd,Akf,AlI,Amq,319728,Ake,Akg,Akh,Aki,929,28516],_lc [Ahy,Ab,Af,Ags,An,AA,Bn,A6,Di,AhU,Gs,Aq,DX,EN,ER,Ah] [5,-247296,AlJ,AnW,AlY,45935,Amq,-160512,18932,-160512,58560,33250,15930,24255,4645,AmH],_lc [Ahy,Af,F4,Az,An,AA,Bn,Di,BD,Ags,AhU,Av,Aq,DX,EN,ER,Ai] [5,AlJ,58560,AmH,AlK,45935,Amq,18932,AlY,AnW,-160512,Amq,33250,15930,24255,4645,AmH],_lc [Ahy,Av,AhU,Bn,Af,Az,An,AA,Be,Os,AB,Ay,Aq,Ar,E5,Ags,Dj] [5,290688,-160512,Amq,AlJ,AmH,AlK,45935,AlY,4645,58560,364416,33250,15930,24255,AnW,18932],_lc [Ahy,CX,AhU,FM,GR,AA,Gs,Ags,Av,Aq,DX,As,DO,Dk] [1,45120,-45120,Als,68544,Akf,Ake,49008,AlK,Akg,Akh,Aki,929,5956],_lc [Ahy,P0,Be,F4,AhU,AhK,Az,Ai,FN,An,AhA,Aq,Ar,EN,DP,Bn,Dl] [1,68544,Ake,80256,-11712,8621,AkF,125376,101952,Akd,Akf,Akg,Akh,Aki,929,Akd,8884],_lc [Ahy,AhU,AhA,AK,FL,Te,AhK,Bn,Jg,GQ,Aq,Ar,EN,DP,Dl] [1,Akd,Akf,Alr,76928,Ak7,92205,Akd,Ake,AlS,Akg,Akh,Aki,929,AnC],_lc [Ahy,AhA,Ah,Jg,AhU,AhK,Bn,ET,G8,AK,Aq,Ar,EN,DP,Te,Dl] [1,Akf,115392,Ake,205632,169133,Akd,AkF,115392,21696,Akg,Akh,Aki,929,68544,-45452],_lc [Ahy,AhU,FL,C9,AhA,AhK,Bn,AK,Gs,Aq,Ar,EN,DP,GQ,Dl] [1,45120,182208,45120,Akf,122285,Akd,91968,Ake,Akg,Akh,Aki,929,Alx,AnC],_lc [Ahy,BC,AK,Az,ET,AhK,Bn,AhA,AhU,Gs,Aq,Ar,EN,DP,An,Dl] [1,45120,Alr,Als,68544,122285,Akd,Akf,45120,Ake,Akg,Akh,Aki,929,Akd,AnC],_lc [Ahy,AhU,Ab,ET,AhK,Bn,An,AhA,Ah,Gs,Aq,Ar,EN,DP,A6,Dl] [1,Akd,-90240,AlJ,212525,Akd,317568,Akf,227328,Ake,Akg,Akh,Aki,929,Akd,AnC],_lc [Ahy,Au,GD,AP,An,AA,Bn,FN,AK,Gs,Aq,Ar,EN,DP,AhU,Dl] [1,2808,17808,12192,125856,Akf,Akd,128664,154896,Ake,Akg,Akh,Aki,929,-20616,15562],_lc [Ahy,Az,FN,DZ,An,AA,Bn,AK,Ags,Gs,Aq,Ar,EN,DP,Dl,AhU] [1,Als,Alr,AkF,Akd,Akf,Akd,Alr,5616,Ake,Akg,Akh,Aki,929,17668,-23424],_lc [Ahy,AhU,FN,Ah,AK,Dl,AA,Bn,DZ,Gs,Aq,Ar,EN,DP,An,Ags] [1,-23424,Alr,Als,Akd,17668,Akf,Akd,AkF,Ake,Akg,Akh,Aki,929,Alr,5616],_lc [Ahy,An,Te,AhU,Ah,AhK,Bn,Az,AhA,AS,Gs,Aq,DX,EN,DP,DT] [1,AlK,22272,AlI,AlK,76589,Akd,2304,Akf,AkF,Ake,Akg,Akh,Aki,929,16604],_lc [Ahy,DU,AhU,Te,An,Ah,AhK,Bn,Az,AhA,AS,Gs,Aq,DX,EN,DP] [1,16604,AlI,22272,AlK,AlK,76589,Akd,2304,Akf,AkF,Ake,Akg,Akh,Aki,929],_lc [Ahy,An,AhU,Az,HE,Au,Te,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,.eq YKw (.mul (2) (.k 64))] [3,27444,-28152,76436,-27561,84948,18932,171096,12768,99624,35136,19950,9558,14553,2787,-35897],_lc [Ahy,An,Ja,Az,Au,Te,AhU,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,AhT] [3,27444,Akf,76436,84948,18932,-28152,171096,12768,99624,35136,19950,9558,14553,2787,-26710]]
theorem AwC:FQ.YKv 16 AwB=true:=by decide +kernel
@[reducible] def AwD:List FQ.C:=[_lc [Ahy,An,AhU,Az,Au,DS,Te,Bn,Ah,Af,Gs,Aq,DX,EN,Gh,.le (.mul (4) (.k 64)) YKw] [3,27444,-28152,76436,84948,27561,18932,171096,12768,99624,35136,19950,9558,14553,2787,8336]]
theorem AwE:FQ.YKv 16 AwD=true:=by decide +kernel
@[reducible] def AwF:List FQ.C:=[_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,Mq] [2,Ak2,AkM,AkN,3917343080,9356080682,Anf,Ak3,AkL,1220685780,Alp,AkK,2983720982,8934565762,AlP,AkO,AlA,AkI],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,MB] [4,Aml,Al4,Al5,18237334360,25300505224,AqL,Aob,Al6,14086980,Anf,Amm,1459627744,22030190804,-3903051542,Al7,Aoa,17337747],_lc [AfX,Aq,Ag,Bn,Af,As,Ar,A2,Iv,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW] [3,Amr,2440665509,20037777608,AqJ,Al0,AlN,3137457819,AlO,10705123545,AqI,9188993686,Al1,Al2,Al3,2118322869,14144458214,7072229107],_lc [AfX,Aq,Pd,Ge,Az,Av,Ag,Ax,Bn,As,KH,A2,KI,Ak,Ee,AfY,A5,Mr] [2,Ak2,AkM,AkN,2217603118,12239461640,13380066484,2102747452,Ak3,AkL,AqM,Alp,AkK,Apo,AlP,AkO,AlA,AkI],_lc [AfX,Aq,Pd,Ge,Ag,Ax,Bn,As,Ap,A2,Iv,Ae,Ad,Ak,Ee,AfY,JZ,Ec] [2,Ak2,AkM,AkN,4446470407,9013242122,Ak3,AkL,360250564,319172736,AkK,4592115837,1772465810,6854036122,AlP,AkO,AkI,4161059280],_lc [AfX,Aq,Pd,Ge,Ag,Ax,Bn,As,A2,Iv,Ae,Ad,Ak,Ee,AfY,A5,J1,Ec] [2,Ak2,AkM,AkN,4966602817,9533374532,Ak3,AkL,1879569966,AkK,5112248247,212068580,7894300942,AlP,AkO,1200146666,AkI,3640926870],_lc [AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,HN,KI,Ae,E0,AgG,AK,AN,H8,FW] [3,Amr,Al1,Al2,4445353391,16464520210,5389705217,Al0,Ams,AlN,AlO,15616632847,5085201950,Al3,2261931447,Aoc,22039475920,11352541409],_lc [Ahy,Ac,Az,Af,Au,AhC,AA,Bn,An,Av,Gs,Aq,Abv,E5,DO,PI,Ags] [5,75728,AmH,AlJ,AlY,40128,45935,Amq,AlK,130176,58560,33250,24198,57,4645,15930,AnW],_lc [Ahy,Ac,Az,Af,Au,AhC,AA,Bn,An,Av,Gs,Aq,D9,Ags,ER,Abv,I8] [5,75728,AmH,AlJ,AlY,40128,45935,Amq,AlK,130176,58560,33250,15873,AnW,4645,24255,15930],_lc [Ahy,Ac,Az,Af,Au,AhD,AA,Bn,An,Av,Gs,Aq,Ags,AhC,Os,Abv,PI] [5,75728,AmH,AlJ,AlY,57,45935,Amq,AlK,130176,58560,33250,AnW,40128,4645,24198,15930],_lc [Ahy,Ac,Az,Af,Au,AhC,Av,Bn,An,AhA,Gs,Aq,Abv,E5,.le (.add (.mul (-4) (.k 64)) (.mul (2) YKu)) YKt,PI,AhB] [5,75728,AmH,AlJ,AlY,40128,130176,Amq,AlK,45935,58560,33250,14908,9347,4645,15930,160799],_lc [AfX,Aq,Av,Bn,Af,As,Ar,FS,KI,Ae,Ad,GJ,Aa,At,Au,Bh,AZ,Fa] [2,Ak2,7655371078,11244541824,3324941794,AkL,AlZ,339708850,AkK,6649882788,6828801186,2600,924310144,AkM,AkN,AkO,5926149215,5246725915],_lc [AfX,Aq,Az,Av,Ax,Af,As,Ar,Iv,Ae,Ad,Aa,At,Au,Bh,Ci,G9] [1,Alu,8536246254,31974868046,8330561282,Amh,AlD,AkI,Alz,AqF,AqG,-5160113240,AlE,AlF,AlG,Ami,An9],_lc [AfX,Aq,An,Bn,As,Ar,AQ,Ay,Iv,Ad,Aa,At,Au,Bh,Ci,Fo,Ez] [1,Alu,Ae3,Amh,AlD,AkI,166444460,11733579808,Alz,6572897527,2124628569,AlE,AlF,AlG,Ami,4987414891,Amj],_lc [AfX,Aq,Ag,Bn,Af,As,Ar,Iv,Aa,At,Au,Bh,Ci,CS,AN,AK,Bo] [3,Amr,AqH,An9,Amj,Al0,AlN,AlO,1386470416,Al1,Al2,Al3,Ams,Alv,4236645738,AqI,20218025961],_lc [AfX,Aq,Av,Bn,As,Ar,Iv,Ae,Ak,Aa,At,Au,Bh,Ci,CS,AN,BU] [1,Alu,AqJ,Amh,AlD,AkI,Alz,AqK,Amj,-2862786722,AlE,AlF,AlG,Ami,1751927096,AlA,3235485595],_lc [AfX,Aq,Av,Bn,Af,As,Ar,KI,Ae,Ad,GJ,Aa,At,Au,Bh,Ci,AW,F8] [1,Alu,3657831114,5622270912,1662470897,AlD,AkI,Alz,3324941394,3414400593,1300,462155072,AlE,AlF,AlG,Ami,5416585940,169854425],_lc [AfX,Aq,Az,Av,Ax,Af,As,Ar,A2,KI,Ae,Aa,At,Au,Bh,A5,Ha,G9] [1,Alu,7830138631,30562652800,9376380355,Amh,AlD,AkI,1045819273,Alz,AqF,-5499824690,AlE,AlF,AlG,AqG,Alz,17036665861],_lc [AfX,Aq,An,Bn,As,Ar,Ap,AQ,Ay,Iv,Ad,Aa,At,Au,Bh,Fo,Ez] [1,Alu,Ae3,Amh,AlD,AkI,Ami,166444460,11054156508,Alz,6572897527,2124628569,AlE,AlF,AlG,4987414891,Amj],_lc [AfX,Aq,AP,Bn,As,Ar,A2,KI,Ak,Aa,At,Au,Bh,A5,Ha,CS,AK,PZ] [1,Alu,6739338987,Amh,AlD,AkI,1045819273,AqK,Ae3,-7850199013,AlE,AlF,AlG,AqG,AqK,11726751678,13145789054,4817556566],_lc [AfX,Aq,Ag,Bn,Af,As,Ar,A2,Aa,At,Au,Bh,A5,CS,AK,NW,Bo] [3,Amr,AqH,An9,Amj,Al0,AlN,3137457819,1386470416,Al1,Al2,Al3,2118322869,Alv,AqI,AlO,20218025961],_lc [AfX,Aq,Av,Bn,As,Ar,A2,Ae,Ak,Aa,At,Au,Bh,A5,CS,NW,BU] [1,Alu,AqJ,Amh,AlD,AkI,1045819273,AqK,Amj,-2862786722,AlE,AlF,AlG,AqG,1751927096,Alz,3235485595],_lc [AfX,Aq,An,Bn,As,Ar,Ap,Iv,Aa,At,Au,Bh,Ha,Ab,FC,AN,A9,AE] [1,Alu,Ae3,Amh,AlD,AkI,Ami,Alz,-7850202013,AlE,AlF,AlG,Amj,13145795054,Amj,Alp,6739341987,11726757678],_lc [AfX,Aq,Bn,Af,As,Ar,A2,Iv,Ae,Ak,A0,Aa,At,Au,Bh,A5,H8,FW] [3,Amr,20037777608,AqJ,Al0,AlN,3137457819,AlO,13145789054,7072236907,2440665509,11629659195,Al1,Al2,Al3,2118322869,14144458214,7072229107],_lc [AfX,Aq,Bn,Af,As,Ar,A2,KI,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW,JZ] [147,33937960707,889186699161,181670346762,2823535301433,726346709,153735433131,24968791575,741018059698,232366213096,895824679863,6594442050,9737562534,32357157399,103797820581,0xfe2eb9e8a1,419945215844,3459799859],_lc [AfX,Aq,Av,Bn,Af,As,A2,KI,Ae,Ak,Aa,At,Au,Bh,A5,H8,FW,J1] [8,1846963848,3847141169,46920969395,11356965077,153661785112,AoI,1358845800,42163300859,10711170217,52552407828,358881200,529935376,1760933736,AoJ,61062890010,23929014165,Amt],_lc [AfX,Aq,Bn,Af,Ar,Ap,AQ,Ay,Iv,Ae,Ad,Ak,Aa,At,Au,AhD,Ajz] [1,Alu,5622270912,1662470897,AkI,Ami,1828915557,1079326326,Alz,3324941394,1585482436,2600,462155072,AlE,AlF,AlD,AlG],_lc [AfX,Aq,Pd,Ge,Av,Ag,Bn,As,Ar,AO,A2,KI,Ae,GJ,AR,Ee,AfY,To] [2,Ak2,AkM,AkN,73623691952,88528236632,Ak3,AkL,AlZ,Aoa,Amk,AkK,11387045428,2431349996,30211793142,-5614670453,AkO,Alp],_lc [AfX,Aq,Pd,Ge,Az,Ax,Bn,As,FS,Iv,Ae,Ad,Ak,AR,Ee,AfY,AZ,Aaw] [2,Ak2,AkM,AkN,5538748468,632017031,Ak3,AkL,AmJ,AkK,11223142366,791307521,6482850145,9733569357,-2471658181,AkO,263317372,AlZ],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,FS,Iv,Ad,Ak,AR,Ee,AfY,JE,H5] [54,12467005974,2422448100,3577063788,437599904348,421736943978,8116559517,393376057686,0xf17ef42ba2,14043575070,9172209150,30313203387,325532955721,40727168273,-54804237127,11886302718,596526688,Ams],_lc [AfX,Aq,Pd,Ge,Ag,Bn,As,KH,Ap,Ay,Ai,KI,Ae,Ad,Ee,AfY,JE,Ha] [4,Aml,Al4,Al5,8516074144,Aob,Al6,22391032724,Ane,15375963424,11170468520,Amm,20324588464,AqL,-9583976713,Al7,69350988,24110720444],_lc [AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,J2,Ec] [2,Ak2,AkM,AkN,13076652797,12059040680,2463589372,Ak3,AkL,Alp,AkK,13199645524,Apo,AlP,AkO,AlA,AkI,AmJ]]
theorem AwG:FQ.YKv 17 AwF=true:=by decide +kernel
@[reducible] def AwH:List FQ.C:=[_lc [AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,FW,Mp] [2,Ak2,AkM,AkN,14376983822,10498643450,1683390757,Ak3,AkL,Alp,AkK,13719777934,AqN,AlP,AkO,AlA,780198615,AkI],_lc [AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,MB] [4,Aml,Al4,Al5,25300505224,18237334360,AqL,Aob,Al6,14086980,Anf,Amm,26760132968,22030190804,-3903051542,Al7,Aoa,17337747],_lc [AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,A2,Iv,KI,Ae,Ak,Ee,AfY,A5,My] [8,1846963848,358881200,529935376,52653366128,39914044160,11241377248,58277934472,153661785112,AoI,665335920,693509880,54185601856,45447401368,-7806103084,1760933736,AoJ,17337747],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,J3,Ec] [2,Ak2,AkM,AkN,2696657300,6835063877,6624648652,Ak3,AkL,Alp,AkK,4284052007,8934565762,AlP,AkO,AlA,AkI,AoK],_lc [AfX,Aq,Pd,Ge,Az,Ax,Bn,As,KH,A2,KI,Ae,Ak,AR,Ee,AfY,A5,Mr] [2,Ak2,AkM,AkN,9477938782,2102747452,Ak3,AkL,AqM,Alp,AkK,13380066484,6975894222,6119730820,AlP,AkO,AlA,AkI],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,VP] [2,Ak2,AkM,AkN,9118667180,12476875142,3143012272,Ak3,AkL,AqM,Alp,AkK,903191342,11015095402,AlP,AkO,AlA,AkI],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J3,Mp] [2,Ak2,AkM,AkN,7579400420,11005740292,3776381832,Ak3,AkL,Alp,AkK,1740956632,10562146802,AlP,AkO,AlA,31668478,20344763],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J3,My] [32,7387855392,1435524800,2119741504,145684122320,198471083972,52284204112,233111737888,614647140448,33466216736,5435383200,13613972012,177132254032,-31224412336,7043734944,22595443936,99800388,61034289],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,Iv,Ae,Ak,Ee,AfY,A5,FW,J0] [2,Ak2,AkM,AkN,10498643450,12036387977,1683390757,Ak3,AkL,Alp,AkK,1683389957,AqN,AlP,AkO,AlA,780198615,AkI],_lc [AfX,Aq,Pd,Ge,Az,Ax,Bn,As,Ap,A2,Iv,Ae,Ad,Ak,Ee,AfY,JZ,Ec] [2,Ak2,AkM,AkN,4446470407,9013242122,Ak3,AkL,360250564,319172736,AkK,9038586244,1772465810,6854036122,AlP,AkO,AkI,4161059280],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,JZ,Ms] [22,5079150582,986923300,1457322284,98574274060,138322463722,34573134992,160264319798,422569909058,23008024006,3736825950,6958158922,121250571302,-21466783481,4842567774,15534367706,190010868,382134783],_lc [AfX,Aq,Pd,Ge,Av,Ag,Bn,As,Ap,Ay,KI,Ad,Ak,AR,Ee,AfY,JZ,Mz] [184,42480168504,8254267600,12188513648,982517835888,1228970108768,1340392492856,3534221057576,62506943600,193452765584,31253453400,289157129024,797029879504,230961618040,-179540370932,40501475928,199600776,382134783],_lc [AfX,Aq,Pd,Ge,Az,Ax,Bn,As,Ap,Ay,Iv,Ae,Ad,Ee,AfY,FW,J1,Ec] [2,Ak2,AkM,AkN,1019452346,9533374532,Ak3,AkL,Amk,19923762894,AkK,2184550122,12053519993,AlP,AkO,3947150471,AkI,AqN],_lc [AfX,Aq,Pd,Ge,Az,Av,Ax,Bn,As,KH,A2,KI,Ae,Ak,Ee,AfY,A5,Mr] [2,Ak2,AkM,AkN,15597669602,12239461640,2102747452,Ak3,AkL,AqM,Alp,AkK,13380066484,Apo,AlP,AkO,AlA,AkI],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ae,Ak,Ee,AfY,A5,J1,Ms] [10,AoL,Ang,Anh,47397545500,64212560080,15715061360,72847418090,Ani,10458192730,Anj,2687772340,55977581810,-9757628855,Ank,7061076230,95005434,165060771],_lc [AfX,Aq,Pd,Ge,Av,Ag,Ax,Bn,As,A2,KI,Ad,Ak,Ee,AfY,A5,J1,Mz] [80,18469638480,3588812000,5299353760,428787152280,535202659360,100917096740,582779344720,1536617851120,58862147700,13588458000,24803394140,447820654480,-78061030840,17609337360,31685215700,99800388,165060771],_lc [AfX,Aq,Pd,Ge,Az,Bn,HN,Iv,KI,JI,Ae,Ad,Ak,GJ,AR,Ee,AhD,Ajz] [12,AqO,AqP,AqQ,48764948296,87416901708,114591417,555081996,1483186704,169855825,101295380798,13568966226,14658113699,1597778121,53561760055,-10516101250,AqR,AqS],_lc [AfX,Aq,Pd,Ge,Az,Bn,As,HN,Iv,KI,JI,Ae,Ad,Ak,GJ,AR,EW,.le (.mul (-6) (.k 64)) YKu] [12,AqO,AqP,AqQ,48764948296,87416901708,AqR,114591417,555081996,1483186704,169855825,101295380798,13568966226,14658113699,1597778121,53561760055,10516101250,AqS],_lc [AfX,Aq,Pd,An,Bn,Af,As,Ar,A2,AM,Iv,Ae,A0,Am,La,AgI,AgJ] [4,Aml,Al4,10400,27651073190,1487894046,Al6,Amt,Ane,AoJ,Amm,AoM,9837118042,8495602430,3876555665,Al5,Al7],_lc [AfX,Aq,Pd,Ge,An,Bn,Af,Ar,A2,AM,Iv,Ae,A0,Am,La,AhD,Ajz] [4,Aml,Al4,Al5,10400,27651073190,1487894046,Amt,Ane,AoJ,Amm,AoM,9837118042,8495602430,3876555665,Al6,Al7],_lc [AfX,Aq,Pd,Ge,AP,Av,Bn,Af,As,Ar,Ap,Iv,Ae,Am,AgG,AN,Zn] [12,AqO,AqP,AqQ,31200,2921176652,67467240544,19949661164,AqR,624158892,4076539800,2038268700,80872072644,AqT,AqS,25099662552,8988266391],_lc [AfX,Aq,Pd,Ge,An,A3,Bn,As,Ar,Iv,AgG,NZ,AK,AN,Z4,Ci,CM] [2,Ak2,AkM,AkN,5200,800,Ak3,AkL,AlZ,AkK,AkO,13478683974,26291590108,Aoa,1871626595,Amk,9974829782],_lc [AfX,Aq,Pd,Ge,Av,Ag,Af,As,Ar,Iv,AgG,NZ,AN,Ci,Dw,Bo,G9] [1,Alu,AlE,AlF,30562652800,AqF,Amh,AlD,AkI,Alz,AlG,Anl,AlA,Ami,6040580108,3743253190,10826230028],_lc [AfX,Aq,Pd,Ge,Bn,Af,As,Ar,Iv,E0,AgG,AK,AN,Ci,Dw,Bo,Ez] [4,Aml,Al4,Al5,29138961236,Ae0,Al6,Amt,Amm,Anl,Al7,52583156216,AoJ,Ane,7007714384,AoM,26957357548],_lc [AfX,Aq,Pd,Ge,AP,Av,Bn,Af,As,Ar,Ae,E0,AgG,AN,Ci,Dw,NW] [4,Aml,Al4,Al5,10400,28288916428,15660282462,13478684774,Al6,Amt,26957357548,Anl,Al7,AoJ,Ane,AoN,Amm],_lc [AfX,Aq,Pd,Ge,An,A3,Bn,As,Ar,Ap,Iv,AgG,NZ,AK,AN,Z4,CM] [2,Ak2,AkM,AkN,5200,800,Ak3,AkL,AlZ,Amk,AkK,AkO,13478683974,26291590108,Anf,1871626595,9974829782],_lc [AfX,Aq,Pd,Ge,Av,Ag,Af,As,Ar,Ap,KI,Ae,AgG,NZ,AN,Ha,Dw,G9] [1,Alu,AlE,AlF,30562652800,10826227428,Amh,AlD,AkI,Ami,Alz,3743253190,AlG,Anl,Alp,Alz,6380291558,10656374303],_lc [AfX,Aq,Pd,Ge,Bn,Af,As,Ar,Ap,E0,AgG,AK,AN,Dw,Ez,NW,Bo] [4,Aml,Al4,Al5,29138961236,Ae0,Al6,Amt,Ane,Anl,Al7,52583156216,AoI,7007714384,26957357548,Amm,AoM],_lc [AfX,Aq,Pd,Ge,AP,An,Bn,As,Ar,Ap,E0,AgG,AK,AN,Dw,NW,BT] [4,Aml,Al4,Al5,AoM,12000,Aob,Al6,Amt,Ane,Anl,Al7,52583180216,AoI,7007708384,Amm,26957369548],_lc [AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,J3] [6,AmK,Amu,Amv,12791699857,33553199312,10155251542,Amw,AmL,AlV,26864153450,10170403900,Amx,11389610706,12549831276,49072222976,22705082818,AlN],_lc [AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,JZ] [12,AqO,AqP,AqQ,23502870074,66066133804,21350767904,AqR,4076539800,2038268700,55808836540,22161271235,AqS,16537632492,25099662552,103345770052,40208841536,AmM],_lc [AfX,Aq,Pd,Ge,AP,Bn,Af,As,Ap,KI,Ae,E0,AgG,AK,AN,H8,FW,J1] [6,AmK,Amu,Amv,10711170217,32512934492,11195516362,Amw,AmL,AlV,28944683090,11210668720,Amx,5148021786,12549831276,51152752616,20624553178,AlN]]
theorem AwI:FQ.YKv 17 AwH=true:=by decide +kernel
@[reducible] def AwJ:List FQ.C:=[_lc [AfX,Aq,Pd,Ge,AP,Bn,As,AM,KI,Ae,E0,AgG,NZ,AK,AW,AZ,F8,Aaw] [4,Aml,Al4,Al5,624169292,Aob,Al6,32432839004,Amm,22446284732,2284426521,Al7,2846649104,30136895484,26146814460,526634744,1719687720,Amt],_lc [AfX,Aq,Pd,Ge,An,Bn,As,Ar,Ap,Iv,E0,AgG,Ab,EJ,AN,A9,Bi] [4,Aml,Al4,Al5,12000,Aob,Al6,Amt,Ane,Amm,Anl,Al7,52583180216,13478684774,AoI,AoM,AoN],_lc [AfX,Aq,Pd,Ge,Ag,Bn,As,Ar,Ap,Iv,A0,AgG,Ab,AN,A9,Dg,.le (.mul (2) (.add (.k 16) xk1)) (.sub xv4 xv6)] [1,Alu,AlE,AlF,3743250590,Amh,AlD,AkI,Ami,Alz,3743253590,AlG,1916037284,Alp,3743253190,1244161701,Anl]]
theorem AwK:FQ.YKv 17 AwJ=true:=by decide +kernel
@[reducible] def AwL:List FQ.C:=[_lc [AgH,Aq,AgI,AgJ,Ag,Bn,At,A2,KI,Ah,HG,HD,AgK,DT,AgL,A5,JC,GF,JK] [6,AmK,Amu,Amv,65898247484,Apx,Amw,Aoc,AlV,10512083040,21642600186,58078295322,39311818566,7414974543,Amx,4236645738,9429036816,2464439800,AmM],_lc [AgH,AgI,AgJ,Ag,Bn,At,A2,KI,Ah,HG,HD,AgM,Hv,AgN,AK,Gl,A5,JC,JK] [2,AkM,AkN,22787562428,Ak3,AkL,Alp,AkK,1039587880,7214200062,19359431774,12642198560,Aq5,AkO,2464439800,2471658181,AlA,3143012272,AlZ],_lc [AgH,Av,Ag,Af,At,Ar,Ap,KI,Ah,HG,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,JC] [3,96836242947,39229516088,21854225427,Al0,AlN,Ams,AlO,9627210313,1716094849,-22471289343,-47405884711,Alu,Al3,8780022672,Al1,Al2,Aoc,28129141065],_lc [Ahy,OQ,Az,AhR,Bh,ZI,Av,Bn,An,AhA,Gs,Aq,ZN,Af,AbB,PN,Ac,AhB] [5,57,AmH,4645,AlY,40128,130176,Amq,AlK,45935,58560,33250,9290,AlJ,24255,15873,75728,198187],_lc [AgH,AgI,AgJ,AP,Ag,A3,Bn,Af,At,Ar,Ap,Ai,AM,Iv,AjH,AhD,AjI,JF] [1,AlE,AlF,6739341867,6739339387,593100505,6040580108,1244161701,AlD,AkI,Ami,1429808863,661829683,Alz,Alu,4602109964,AlG,Anl],_lc [AgH,AgI,AgJ,AP,Av,Ag,AA,Bn,Af,At,Ar,Ap,FS,Iv,AjH,AhD,AG,AjI,H4] [30,App,Apq,202180256010,48705720248,Apr,40542794014,148181708202,70360546068,Aps,AoK,Apt,Anm,Apu,6926114430,81216330048,7105871109,Apv,61459179474],_lc [AgH,AgI,AgJ,AP,An,Ag,Bn,Af,At,Ar,Ap,Ai,Iv,AjH,P7,Ey,Ow,AgL] [3,Al1,Al2,14145031912,3237986778,13212808360,An9,Amj,Al0,AlN,Ams,Aoc,AlO,Amr,4170202890,6072993689,346617604,Al3],_lc [AgH,AgJ,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AjH,AhD,Ah,Dh,Au,AgL,JF] [3,Al2,40436043762,1239861338,An9,Amj,Al0,AlN,2707944213,Ams,AlO,AlO,Amr,16316190268,20218018161,346617604,Al1,Al3,Alv],_lc [AgH,AgJ,AP,AA,Bn,At,Ar,A2,FS,Iv,AjH,Bp,Ey,AT,Dh,Au,AgL,H4,AK] [6,Amv,38264882406,1345772398,43708444854,Amw,AmM,AmL,Aoa,AlV,AmK,Ae0,2171162796,34094670636,-4294177083,Amu,Amx,4170202890,76050315832],_lc [AgH,Aq,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,Ab,AN,.le (.add (.k 65) xk1) xv4,AgK] [3,Amr,Al2,20218025601,AqH,An9,Amj,Al0,AlN,Ams,AlO,346617604,Al1,Al3,AqI,Aoc,Alv,4862814333],_lc [AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,AgM,Hv] [10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,AsG,-2308704810],_lc [AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,AgQ,Jb] [10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,-26302541746,769568270],_lc [AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Dh,Au,AgL,H4,Ab,FC,AN,Gy,E2] [10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AnM,Ang,Ank,AoN,Apw,AmN,Anm,AqU,AoL],_lc [AgH,AgI,AgJ,AP,An,Ag,Bn,At,Ap,HN,Ai,FS,Iv,AjH,P7,Ey,AT,EZ,AgL] [2,AkM,AkN,13067044248,19091551038,22316365980,Ak3,AkL,Amk,AlZ,3871197646,AlZ,AkK,Ak2,2780135260,307613004,11223148366,1639446325,AkO],_lc [AgH,Aq,AP,Bn,Af,At,Ar,Ap,AQ,Iv,Ac,AgK,AjW,AjX,AjV,AK,AN,KG] [1,Alu,2480,7284740309,1500,AlD,AkI,Ami,6739339387,Alz,-2862783722,1620938111,AlE,AlF,AlG,13145789054,Alp,4987410791],_lc [AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,Ap,Iv,Ac,AgK,AjW,AjX,AjV,AN,LQ] [2,Ak2,AqW,14144458214,13478678774,7830141231,6739342387,AkL,AlZ,Amk,AkK,7753111330,3241876222,AkM,AkN,AkO,Anf,Alv],_lc [AgH,Aq,AP,Ag,Bn,At,AM,A1,KI,Ac,AgK,AjW,AjX,AjV,AK,AW,AZ,F8,Aaw] [1,Alu,6479275662,6323233459,Amh,AlD,8108209751,711662276,Alz,3164893389,1620938111,AlE,AlF,AlG,6822561595,7960028167,131658686,429921930,AkI],_lc [AgH,Aq,AP,Ag,Bn,Af,At,Ar,Ap,Iv,Bk,AgK,AjW,AjX,AjV,Ab,AN,BE] [3,Amr,9974829022,10668056790,17560045344,4294180083,Al0,AlN,Ams,AlO,693235208,4862814333,Al1,Al2,Al3,8819667208,Aoc,Alv],_lc [AgH,Aq,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,AhD,Ii,HD,Di,.le (.mul (-3) (.k 64)) YKA] [30,6926114430,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,74290215618,Aq2,Aq3,Aq4,Apv],_lc [AgH,Aq,AP,Av,Ag,Bn,At,Ar,Ap,Iv,AhD,Ii,HD,Dj,Au,AgR,AgN,AN,.le xv7 (.k 77)] [3,Amr,13478683214,998660160,13478675774,8375540653,Al0,AlN,Ams,AlO,8615870441,6739342387,-6739342387,1222581152,Al1,Al2,Al3,Aoc,1483561099],_lc [AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,Ap,KI,HD,AgK,Dj,Au,AgR,AgN,AN,.le (.add (.k 77) xk1) xv7] [2,Ak2,AqW,15163592564,13818390224,7660285506,6909198112,AkL,AlZ,Amk,AkK,AkK,3921299122,2023205695,AkM,AkN,AkO,Anf,11092475204],_lc [AgH,Aq,AP,Av,Ag,Bn,Af,At,Ar,AO,KI,AhD,HD,Dj,Au,AgR,AgN,AZ,F8] [10,AoL,Aod,9263111596,AnK,Aoe,Aof,Ani,AmJ,Anm,Anj,AqU,AmN,AnM,Ang,Anh,Ank,AnL,22184950408],_lc [AgH,Aq,AgI,AP,Av,Ag,Bn,Af,At,Ar,Ap,Iv,AhD,Ii,HD,Dk,Bh,Aj8,AN] [10,AoL,Ang,46907025512,9263111596,AnK,28907509576,2967122198,Ani,AmJ,AnL,Anj,AqU,AoN,AmN,AnM,Anh,Ank,Anm],_lc [AgH,Aq,AgI,AP,Av,Ag,Bn,Af,At,Ar,AO,KI,AhD,HD,Dk,Bh,Aj8,AZ,F8] [10,AoL,Ang,Aod,9263111596,AnK,Aoe,Aof,Ani,AmJ,Anm,Anj,AqU,AmN,AnM,Anh,Ank,AnL,22184950408],_lc [AgH,Aq,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgK,Dl,Au,Aj8] [6,AmK,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25996428870,-4918338975,Amu,Amx],_lc [AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,Ai,KI,HG,HD,AS,Jt,AgK,DT,AgL,AZ,Aaw] [4,Aml,Al4,Al5,17774727068,20726597012,Aob,Al6,AqL,Amm,7929145338,25507123734,6392639665,106615121,26207879044,4943316362,Al7,526634744,Amt],_lc [AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,A2,Iv,HD,AgK,DT,AgL,A5,FY,JS,IY,AK] [2,Ak2,AkM,AkN,11015094362,2184550122,Ak3,AkL,Alp,AkK,6287746316,15817368854,Apy,AkO,AlA,5767613906,AkI,8231203278,24107039986],_lc [AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,Ap,Iv,HD,AS,AgK,DT,AgL,JS,Ab,FC,AN] [2,Ak2,AkM,AkN,AqW,10695898454,Ak3,AkL,Amk,AkK,3544011890,8511348332,10329900002,Apy,AkO,AkI,-18449701674,3023879480,Anf],_lc [AgH,Aq,AgI,AgJ,AP,AA,Bn,At,A2,Iv,HG,HD,AgK,DT,AgL,A5,AX,JT,AK] [2,Ak2,AkM,AkN,32430567113,711662276,Ak3,AkL,Alp,AkK,4775806576,Apo,10329900002,Apy,AkO,AlA,7215720105,AkI,34547575033],_lc [AgH,Aq,AgI,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgK,AgL,DU] [6,AmK,Amu,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25996428870,Amx,4918338975],_lc [AgH,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgM,Hv,AgN,Gv] [30,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-81216330048,-6926114430,Apv,Aq4],_lc [AgH,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgM,Hv,AgN,Fp,Au] [30,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-81216330048,-6926114430,Apv,Aq4,App]]
theorem AwM:FQ.YKv 18 AwL=true:=by decide +kernel
@[reducible] def AwN:List FQ.C:=[_lc [AgH,AgI,AgJ,AP,Ag,Bn,At,Ar,FS,Iv,HG,HD,AS,AgM,Hv,AgN,AK,Gl,H5] [54,2422448100,3577063788,244256363980,359625063292,393376057686,0xf17ef42ba2,1789580064,34252377328,9172209150,114572422088,314560563686,15907959028,245895091040,-12467005974,11886302718,252363656184,48838970247,Ams],_lc [AgH,AgI,AgJ,AP,Av,Ag,Bn,At,A2,Iv,HD,AS,AgM,Hv,AgN,Gl,A5,GG,JS] [2,AkM,AkN,7430924774,12401942714,13719777934,Ak3,AkL,Alp,AkK,3544011890,5487468852,9868159040,Aq5,AkO,Apy,AlA,3023879480,AkI],_lc [AgH,AgI,AgJ,AP,AA,Bn,At,A2,Iv,HG,HD,AgM,Hv,AgN,AK,Gl,A5,AX,JT] [2,AkM,AkN,32430567113,711662276,Ak3,AkL,Alp,AkK,4775806576,Apo,9868159040,Aq5,AkO,34547575033,Apy,AlA,7215720105,AkI],_lc [AgH,AgI,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,HD,AgM,Hv,AgN,Ab,FC,AN,Gv] [10,Ang,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AmN,AsG,-2308704810,Ank,Apw,AmN,Anm,AnM],_lc [AgH,AgJ,AP,Ag,Bn,Af,At,Ar,Ap,Iv,HD,AgM,Hv,AgN,Ab,FC,AN,Fp,Au] [10,Anh,Aod,AnK,Aoe,Aof,Ani,AmJ,AnL,Anj,AmN,AsG,-2308704810,Ank,Apw,AmN,Anm,AnM,Ang],_lc [AgH,AgI,AgJ,AP,Ag,Bn,At,Ap,HN,Iv,HD,AS,AgM,Hv,AgN,Ab,FC,AN,Gl] [2,AkM,AkN,13374657252,11736163274,Ak3,AkL,Amk,AlZ,AkK,2711800034,8511348332,8203735328,Aq5,AkO,-19489966494,2607773552,Anf,1639446325],_lc [AgH,AgI,AgJ,AP,Av,Ag,Bn,Af,At,Ar,A2,FS,Iv,Ii,HD,AgQ,Jb,AgN,Gu] [30,App,Apq,AqX,AqY,Apr,AqZ,Aq0,Aps,AoK,Apt,Aq1,Apu,Aq2,Aq3,-78907625238,AoL,Apv,Aq4],_lc [AgH,Bn,Af,At,Ar,KI,Ah,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,I0,AK,PZ] [7,46005773852,4987418811,134454061973,364092687,19949650604,9974816622,19949650604,50168472407,538697789,1540817019,-2516167358,314021050,463693454,9885506722,2377981550,57150209691,62096073512,18760660529],_lc [AgH,AP,Bn,Af,At,Ar,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,I0,AK,NW,.le xv7 (.k 257)] [2,4960,AqF,Ae3,AkL,AlZ,2934048914,153913654,AkO,-1431391861,AkM,AkN,Aoa,Amk,13478678774,26291578108,AkK,AqH],_lc [AgH,AP,Av,Ag,Bn,Af,At,Ar,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,Ci,.le (.add (.k 257) xk1) xv7] [2,AqW,15163592564,13818390224,7660285506,6909198112,AkL,AlZ,AkK,AkK,3613471814,153913654,AkO,2023205695,AkM,AkN,Aoa,Amk,11092475204],_lc [AgH,Bn,Af,At,Ar,Ap,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,FY,I0,AK,PZ] [4,29138961236,Ae0,Al6,Amt,Ane,9974826542,14962234853,35792567534,307827308,Al7,-2862783722,Al4,Al5,AoI,4987408311,31944775779,52583156216,9295403642],_lc [AgH,Ag,Bn,At,Ar,Ap,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,FY,GG,I0,AK,NW] [6,19949641084,Apx,Amw,AmM,AmL,14962245873,38726638488,Ak2,Amx,-4294180083,Amu,Amv,12549831276,4987416331,9974829542,25473808449,48950299698,AlV],_lc [AgH,An,Bn,At,Ap,Iv,Ah,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,JS,Ab,FC,N6] [2,9870811140,Ak3,AkL,Amk,AkK,12055361262,12055360222,27044769358,153913654,AkO,AlP,AkM,AkN,Anf,AkI,14236228846,AqN,25534044996],_lc [AgH,AP,AA,At,Ar,Ap,Iv,HG,Ii,HD,AgQ,Jb,AgN,Fq,Au,AgR,AN,AK,A4] [18,83285148632,7239148044,345739016502,936238338,6114809700,3057403050,20966613334,17056391640,38604300318,19748587526,AmK,3962100906,-4354344429,807482700,1192354596,37649493828,168398744412,97012569282],_lc [AgH,AP,Ag,Bn,Af,At,AO,Ai,KI,HD,AgQ,Jb,AgN,Fq,Au,AgR,AZ,Aaw,TD] [3,19437826986,7866659938,14175937606,7678287821,Al0,3856944468,857573940,AlO,1289765790,6980604951,Alu,Al3,131656639,Al1,Al2,394976058,AlN,12392806229],_lc [AgH,AgI,AgJ,AP,Ag,Bn,At,HN,A2,Ai,FS,KI,HG,HD,AS,AgQ,Jb,AgN,Gm] [6,Amu,Amv,31173798026,44158663552,Apx,Amw,AmM,AmL,2035329204,2145987424,AlV,8950173730,26035747562,7633697536,25072946946,Ak2,Amx,4918338975],_lc [AgH,AgI,AgJ,AP,Ag,Bn,Af,At,Ar,A2,FS,Iv,HG,Ii,HD,AS,Gy,E2,AgN] [21,942063150,1391080362,112803377292,102695850220,104786371440,11925314613,403362185919,1092278061,7133944650,9885506722,3566970225,10588855947,18133945968,3747115151,10810824217,821493155,4848280101,4622451057]]
theorem AwO:FQ.YKv 18 AwN=true:=by decide +kernel
@[reducible] def AwP:List FQ.C:=[_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,Au,AgR,AjM,AjN,AjO] [20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,897203000,1324838440,Alv,4402334340,Alv],_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,Au,AgR,AjM,AjN,AjP] [6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Amu,Amv,Alv,Amx,Alv],_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,AjQ,AjR,Bh,AjS,AjO] [20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,Alv,897203000,1324838440,4402334340,Alv],_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,AjQ,AjR,Bh,AjS,AjP] [6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Alv,Amu,Amv,Amx,Alv],_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,Ap,Ay,FS,Iv,AhD,Ah,Ac,AjT,AjR,AjU,AjV,AjO] [20,4617409620,AsH,59499009508,98787805468,46907030712,AsI,1040264820,6794233000,AqV,AqT,3397114500,49526810412,93814001424,36558326984,Alv,897203000,1324838440,4402334340,Alv],_lc [AgH,Aq,AP,Av,Bn,Af,At,Ar,AO,A2,FS,KI,AhD,Ah,Ac,AjT,AjR,AjU,AjV,AjP] [6,AmK,80872087524,2479722676,33733620272,9974830582,Amw,AmM,5415888426,AmL,AlV,AlV,31247157650,40436036322,2772940832,Alv,Amu,Amv,Amx,Alv],_lc [AgH,AP,Av,Ag,AA,Bn,Af,At,Ar,Ap,FS,Iv,AjH,Ac,AgR,AjY,AjZ,EX,Aj0,AjO] [60,404360512020,97411440496,281442004272,AqV,296363416404,140721092136,1152463388340,3120794460,20382699000,41832770920,10191343500,13852228860,109674980952,2350540623,2691609000,1623974697,162432660096,13207003020,30729589737],_lc [AgH,AP,Bn,Af,At,Ar,AQ,A2,Ai,FS,KI,AjH,Ah,Ac,AF,AjY,AjZ,EX,Aj0,AjP] [3,28059365672,An9,Amj,Al0,AlN,5441494547,Ams,2707944213,AlO,AlO,Amr,13282834618,1386470416,1493688996,Al1,Al2,2445823182,Al3,1654006518]]
theorem AwQ:FQ.YKv 19 AwP=true:=by decide +kernel
@[reducible] def AwZ:List FQ.C:=[_lc [Af0,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Ay,Aq,Ar,As,At] [1,AuA,AuB,AkU,AuC,AkA,AuD,AkS,Alg,AuE,Akn,Akv,Akw,Akx],_lc [Af0,Aa,AQ,Ak,Ad,AA,An,AB,Ap,Ay,Ar,As,DP,DM] [1,AuA,AuB,AkU,AuC,AkA,AuD,AkS,Alg,AuE,Akv,Akw,Akx,Akn],_lc [Af0,BH,AR,Ae,AA,Ak,Ag,Ax,A5,A2,Aq,DX,IR,DP,Dh] [3,AkS,0x1610b1ead81c4d7f8accb0169f7e2fcc0,0x1fe3106bb27824933e00fcb6b99802e40,Aky,0xc66f6fbfe9c7da1af54dd48f5f5478c0,0xe8aff78a155a96339e1e17786943c000,ApY,Au9,Ava,Akr,Aks,Akt,Aku,-0x6fc82a0cabf31c47d3e1521452e9da39]]
theorem Aw0:ucx.ucv 15 AwZ=true:=by decide +kernel
@[reducible] def Aw1:List FQ.C:=[_lc [Af0,A5,I1,AK,AA,Ao,Af,An,AB,A2,Aq,DX,Ch,Gh,AP,La] [3,Al9,Ali,Ap5,Aky,AkU,AkU,ArD,AkV,Al8,Akr,Aks,Akt,Aku,Avb,Avc],_lc [Af0,AZ,AN,I1,AK,AA,Ao,Af,An,AB,Aq,DX,Ch,Gh,AP,La] [3,AkT,Any,Ali,Ap5,Aky,AkU,AkU,ArD,AkV,Akr,Aks,Akt,Aku,Avb,Avc],_lc [Af0,Bi,Ae,A2,An,AA,Ao,Af,AB,Ai,Aq,DX,Ch,Gh,Ab,Gw] [1,Ap6,Avf,Alg,0x9246a84039ed4d70e19d8d88dd3dbdc0,AkA,Avg,Avg,AkS,AmE,Akn,Akv,Akw,Akx,-0x1e9a098211a2b68e553b8bab2d6f4c9c0,Avh],_lc [Af0,Ai,Ae,An,AA,A0,G5,AB,Ab,A2,Aq,DX,Ch,Gh,Gw] [1,AmE,Avf,Ao4,AkA,AkU,Anz,AkS,-0x13634fe9594d95c5c2f3dc67ae3308f40,Alg,Akn,Akv,Akw,Akx,Avh],_lc [Af0,DM,Ae,Am,AA,An,AM,AB,Ai,A2,DX,Ch,DP,A0,Gw] [3,Akr,Avi,Any,Aky,Avj,Avk,AkV,Avl,AkT,Aks,Akt,Aku,Avm,Avn],_lc [Af0,Ae,Am,AA,An,AM,AB,Ai,A2,Aq,DX,Ch,U0,A0,E0] [3,Avi,Any,Aky,Avj,Avk,AkV,Avl,AkT,Akr,Aks,Akt,Aku,Avm,Avn]]
theorem Aw2:ucx.ucv 15 Aw1=true:=by decide +kernel
@[reducible] def Aw7:List FQ.C:=[_lc [Af0,C3,Ax,Az,Ak,AA,Ad,An,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [3,AmT,AuN,AuO,AnS,Aky,Al8,AuP,AkT,AuQ,Akr,Aks,Akt,Aku,AnT,AlX],_lc [Af0,CH,DD,Av,Ax,AA,Az,Ag,A5,A2,Aq,DX,IQ,Gh,Ak,Ee] [1,AkX,All,AuM,Aoq,AkA,0xa9eee2a7a6b74379bb82c78b1671f900,AmS,AlR,Ak6,Akn,Akv,Akw,Akx,Ao0,Alh],_lc [Af0,DB,CH,Ax,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,Ag,Ee] [1,All,AkX,Arw,Ap1,AkA,Ak6,AnU,Alg,0x3d31ce8bc9a38363dedc3ee1887b9480,Akn,Akv,Akw,Akx,AmS,Alh]]
theorem Aw8:ucx.ucv 16 Aw7=true:=by decide +kernel
@[reducible] def Aw9:List FQ.C:=[_lc [Af0,Av,Ae,Da,AR,AA,Es,Ag,AB,A5,A2,Aq,DX,IQ,Gh,Ee] [1,0xcc60742941b3788388adcc245bba2c2c0,0x927fb00dedc505805f8c65e2590f6fc0,Ak6,0x3b9e3e301c5b63de983b5b0de22027700,AkA,Ak6,0xdaf7231c7dd96b3eca3938b0ef8624840,AkS,AlR,Ak6,Akn,Akv,Akw,Akx,-0xc3820ca3ea837db82efc8051efc15193],_lc [Af0,D1,CH,Ae,Ad,Ag,AA,Df,Ap,Ay,Aq,DX,IQ,Gh,An,Ee] [3,AkS,0x1c833554830fe84fb938dd14fc8cb9600,0x14929b3c13840f3862ad475c30ae66c00,Aop,0x732d7553a27809409d3f6f96399c92c0,Aky,ApX,AkT,ApY,Akr,Aks,Akt,Aku,0xbe8e724a751c5a301d1609531cd7bf00,-0xf9a6cda806d648ccbc678792a8b7b799],_lc [Af0,CC,Ad,Az,Ak,AA,AR,An,Ap,Ay,Aq,DX,IQ,Gh,CI,Ee] [1,All,ApZ,0x1636f5fc4eb2361519d39ac3f2bdd60,0x69d0ef3a8d4e39292631a7c7658f1fa0,AkA,0x8d87665812ea2042c4334d521675f1e0,Anw,Alg,Aoq,Akn,Akv,Akw,Akx,AkX,Alh]]
theorem Axa:ucx.ucv 16 Aw9=true:=by decide +kernel
@[reducible] def Axb:List FQ.C:=[_lc [Af0,DD,Ak,Ag,AA,AR,Ax,Az,A5,A2,Aq,DX,IQ,Gh,CH,Ee] [1,All,Arv,AmS,AkA,AuF,Aoq,0x85c48f024a005af44fc71d8cbdaa6c80,AlR,Ak6,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,DC,Ap,Ak,AA,Ax,CH,DB,Ad,Ay,Aq,DX,IQ,Gh,Az,Ee] [1,0x10dc5688846679b4f2a4382fbe9ecd0,Alg,0x4e27dbb65c7a97b223110d156192e700,AkA,0x192cc10832dbdb08865b026cd9c39220,0x34d5d48c63af7c7f897b9d1eddbfcac0,0x21f4507a457ef3ad373f86088d56770,0x6fcd73ea7b9780e819108a40695493a0,0x2c2f4e4971dcf5470da62048dee4ecc0,Akn,Akv,Akw,Akx,0x31070bf2623239ed58e2bc010661cd20,Alh],_lc [Af0,CZ,A5,Av,Ad,B0,AA,Ak,Az,A2,Aq,DX,IQ,Gh,Ag,Ee] [1,All,AuG,AuH,AuI,AuJ,AkA,Ap0,0x8eead5b7d7d543a415d086fe55a1cf40,AuK,Akn,Akv,Akw,Akx,AmS,Alh],_lc [Af0,DF,Ag,Ap,AA,Az,Ak,Av,Ad,Ay,Aq,DX,IQ,Gh,CH,Ee] [3,AmT,Anx,AkT,Aky,AuL,AnS,0x154bb53b102a7fb66cfd986a63b0fef00,Aop,ApY,Akr,Aks,Akt,Aku,AnT,AlX],_lc [Af0,DE,Ag,CH,Ak,Av,AA,Az,Ap,Ax,Aq,DX,IQ,Gh,Ad,Ee] [3,AoY,Anx,AkX,AoZ,0x1369f0d2a55a81ba1054e18315757e780,Aky,0x12e89f08e1759fbc2a089ada568e0e540,AkT,0x4e92f406d2deb89d99a26500d0ce98c0,Akr,Aks,Akt,Aku,Al8,AlX],_lc [Af0,An,Ax,Az,Ak,AA,Ad,C0,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [1,Anw,Arw,0x103a4af6d696049be4dc041a710541640,Ao0,AkA,Ak6,All,Alg,0xe6acd4ab993fc571cca501f8f70cd340,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,DD,Ak,Ax,Ae,AA,Av,CH,A5,A2,Aq,DX,IQ,Gh,Az,Ee] [1,All,Ao0,Aoq,AmS,AkA,AuM,AkX,AlR,Ak6,Akn,Akv,Akw,Akx,0xbf024ed24c375b9bead00dc6c4b87940,Alh],_lc [Af0,An,B9,Az,Ax,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [1,Anw,All,Ap1,Ak6,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,CH,DB,Ax,Az,AA,Ad,Ak,A5,A2,Aq,DX,IQ,Gh,Ae,Ee] [1,AkX,All,AkU,0x3b90c207b4f245fe70895f1edd850d40,AkA,0x3b1ce57fddd74492a2cf5aab35a45300,AnU,0x15587af3feab76d2d87fca0684533900,0x1e98e745e4d1c1b1ef6e1f70c43dca40,Akn,Akv,Akw,Akx,AmS,Alh],_lc [Af0,Dd,B8,Az,An,AA,A5,Ak,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee] [1,AmT,AmT,0x291671d9f2a660d6025726483a837a80,Anw,AkA,0xacec4deabeb6ac1c0d926e8ad2ff8e0,AnU,0x45a69b95309750a3ba75fdc90cc79320,0x140f31309211b5a0d7c77c52ed1a8a20,Akn,Akv,Akw,Akx,0x4e029594968b57880fd69f8bb7835ce0,Alh],_lc [Af0,DF,Ak,Ag,AA,Av,CH,Az,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee] [3,AmT,AnS,Anx,Aky,0x8012e1b7f804c8f112febc2719f35600,AnT,0xd343dad4e888526aa761ffa04a2e9c80,Al9,AkT,Akr,Aks,Akt,Aku,0x6a5438fc8551993ade6d653f908e4c80,AlX],_lc [Af0,C2,Ak,CH,Az,AA,A5,Ag,Ad,A2,Aq,DX,IQ,Gh,Ax,Ee] [3,AoY,AoZ,AkX,Ap2,Aky,Ary,Anx,Arz,ArA,Akr,Aks,Akt,Aku,ArB,AlX],_lc [Af0,CA,A5,Ae,Ad,B0,AA,Ak,Av,A2,Aq,DX,IQ,Gh,Az,Ee] [1,All,AuG,AmS,AuI,AuJ,AkA,Ap0,AuH,AuK,Akn,Akv,Akw,Akx,AmS,Alh],_lc [Af0,An,AR,A2,Az,AA,C0,Ax,A5,Ak,Aq,DX,IQ,Gh,CI,Ee] [1,Anw,AuR,Ak6,AuS,AkA,All,ApZ,AlR,AuT,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,B9,Ax,An,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [1,All,Ak6,Anw,Ap1,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,Cz,B8,Az,Ad,AA,Ak,Ax,A5,A2,Aq,DX,IQ,Gh,Ag,Ee] [11,Ap3,0x1968538164f2b6b114f1df1c25faa200,0x2e4fac45117c1e41c536476a2e26cf800,0x1bbce3603340be5ee34bbb096997b2cc0,0x34ee236a2daf4f4ae4c84583b497fdaff,0x62974ff8e23c1ba8263d25025a7294680,0x33f1c6a952e6803f09c91564acb86efc0,0x1b93ceef74592276e17aae30c6427d740,0x21f01967c29375f0413e88e9d233c1500,0x1b6975327ffad66e8cc98b2fd72bc4884,0x61d9649a24eb645e1e7e5a8beb9a4637,0x1648595028916ecb1f3ded1c3e49e95c,0x49193886aa9ce67c2219732a3dca0c16,0x888e6cafe1f2dc5ff9c6ffe6ee9ba340,-0x20e516e3f85292d08538ec0e0de163151],_lc [Af0,DF,Ad,Az,Ax,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee] [3,AmT,0xb156b07f9985cdb7e86e1001a0ecf900,Ap2,AuU,Aky,AnS,AnT,0x400970dbfc026478897f5e138cf9ab00,0x5bcab5d1ae754515ce4a5e524cb95ec0,Akr,Aks,Akt,Aku,Anx,AlX],_lc [Af0,C2,Ad,Az,Ax,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee] [3,AoY,Arz,Ap2,ArB,Aky,AoZ,AkX,Ary,ArA,Akr,Aks,Akt,Aku,Anx,AlX],_lc [Af0,CH,A5,An,AQ,A2,AA,AK,C0,Ax,Dg,Aq,DX,IQ,Gh,Ee] [1,AkX,AlR,0xe244e967fab84149bb17aeddcdbe9140,AuV,Ak6,AkA,0x1bb6f70052c82f9ef2c9fdc71f4c18a40,All,0xde50daac334bbe8d774460364c510980,Ao0,Akn,Akv,Akw,Akx,Alh],_lc [Af0,AQ,B9,Az,CH,AA,Dg,An,AK,A1,A2,Aq,DX,IQ,Gh,Ee] [1,0x9bc01c5fd3eb505f767abb4c98fa0100,All,0xed1d8b15e0b71b2933bdff7d4745380,AkX,AkA,AnU,0x12c5e76d2577f46ed70f2e9f55e1db40,Ama,AlR,Alg,Akn,Akv,Akw,Akx,Alh],_lc [Af0,Ax,B8,AQ,Dg,AA,Be,An,AK,Ap,Ay,Aq,DX,IQ,Gh,Ee] [1,AmC,All,AuV,Ao0,AkA,AmC,0x82fdb042c02a1431ac8caa343f52b1c0,0x11ca3661c7596041c69b82a02076315c0,Alg,0x6a6a11e42a587abf072619c4b77f6400,Akn,Akv,Akw,Akx,Alh],_lc [Af0,C3,Az,An,Dg,AA,CH,AQ,AK,A1,A2,Aq,DX,IQ,Gh,Ee] [3,AmT,0x4c37f275d851b97513e1f6caacd64500,0x3851b6477067dd4c852d8bde01a591c0,AnS,Aky,AnT,0x1d340551f7bc1f11e637031e5caee0300,Ao1,Al9,AkT,Akr,Aks,Akt,Aku,AlX],_lc [Af0,C2,Az,An,Dg,AA,CH,AQ,AK,A1,A2,Aq,DX,IQ,Gh,Ee] [3,AoY,0x8bbcc33954b0822fc83ea4910bc8da00,0x77d6870aecc6a607398a39a4609826c0,AoZ,Aky,AkX,0x212c525e2f820b9d917ccdfac29e09800,Ao1,Al9,AkT,Akr,Aks,Akt,Aku,AlX],_lc [Af0,Cz,D1,Ae,Be,AA,An,AE,Ai,A2,Aq,DX,IQ,Gh,A6,Ee] [75,0x89dea39b5ae32c84e886357e55cddd60,0x42e2478125002d7a27e38ec65ed53640,0x4133e6fa7630ccb0b78413ca2ac594ece0,0x85786b0d656609e744624f046c7f8d90,0x168e34e8e2036ee15e9557cdf15239323f,0x5fbdb53ce2271b46f4649eec3a35d2a4a0,0x70493eb291173b5c3b801556fd1d197d00,0x2d945d42bb0467afc073389315b18d5f50,0x2b5dfbbfe6d37ef5bb7d30620b9b88dc0,0xbae64d9e22c5877d62d28674bb1324b84,0x29b2750d52a44f224a15d80a2babec777,0x97ed49ae2bdf9651a677adc0916c4e5c,0x1f26624505cb9694e5cdc113748330c96,0x27afc95b08a161494797fda8dfae568dd0,-0xcb61ce742a45dacbeb815b64be18486d1],_lc [Af0,An,Ak,A2,Ax,AA,C0,AR,A5,Az,Aq,DX,IQ,Gh,CI,Ee] [1,Anw,AuT,Ak6,ApZ,AkA,All,AuR,AlR,AuS,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,An,B9,Ax,Az,AA,Ad,Ak,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [1,Anw,All,Ak6,Ap1,AkA,Ak6,AnU,Alg,Arx,Akn,Akv,Akw,Akx,AkX,Alh],_lc [Af0,CB,B8,Az,Ad,AA,Ak,Ax,A5,A2,Aq,DX,IQ,Gh,Ag,Ee] [5,0x4c38fa842ed824133ed59d5471efe60,0xb1da4889c2a2fed7929d19c509da6e0,0x127aa808ef754eb7cab4316d24682f320,0x88c471969e47610a6b2512e81ed72a80,AmD,0x2f8558e22fc52dda34b41b22fa3fdfa00,0x1babd7a518e78f1fdc5724d4fc9411100,0x1098670acb04647f0fd66a49082fe9180,0x137c88e462f05be4c700e4fa3c29367c0,Amb,AmU,AmV,AmW,0x69611cd53b8078aaec825f2a67608140,-0xef3c4962b0e42bbdf76f6ef1d94fe7df],_lc [Af0,C3,Ak,Az,Ax,AA,Ad,An,Ap,Av,Aq,DX,IQ,Gh,CI,Ee] [3,AmT,AnS,AuO,AuN,Aky,Al8,AuP,AkT,AuQ,Akr,Aks,Akt,Aku,AnT,AlX],_lc [Af0,DF,Ax,AQ,AK,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Ag,Ee] [3,AmT,AuL,0x1e1c4686acffdfc5ca8b6e74e3b80780,0x162ad60ff330b9b6fd0dc200341d9f200,Aky,AnS,AnT,Al9,Al8,Akr,Aks,Akt,Aku,Anx,AlX],_lc [Af0,C2,Ax,Ag,Ad,AA,Ak,CH,A5,A2,Aq,DX,IQ,Gh,Az,Ee] [3,AoY,ArB,Anx,Arz,Aky,AoZ,AkX,Ary,ArA,Akr,Aks,Akt,Aku,Ap2,AlX],_lc [Af0,CB,D1,Ae,Be,AA,An,AE,Ai,A2,Aq,DX,IQ,Gh,A6,Ee] [15,0x2277a8e6d6b8cb213a218d5f95737758,0x8c7f7c7d9b43247336d4df8cbd6faf0,0xcfee42cfde451bd800709d72cf5b30798,0x14f312dc34c268a8b73033f97cca886c,Ao2,0x13a452777ba3ab08111c78ad14c85a09b8,0x189c87188a70322aec55504dc5903c8e80,0x92ee814ff390abbea4db5b0e754a2cebc,AmX,AmY,AmZ,Am0,Am1,0x8fdf3bd4529bb019298f54a8868c4766c,-0x2a1cd0540d22787d5e52bc6f990bcd0ed],_lc [Af0,Bb,Av,Ad,A1,AA,Ak,BF,Be,AR,Aq,DX,IQ,Gh,Ax,Ee] [1,Am2,AuW,AuX,AuY,AkA,AuZ,Am3,Ao3,Au0,Akn,Akv,Akw,Akx,Au1,ArC]]
theorem Axc:ucx.ucv 16 Axb=true:=by decide +kernel
@[reducible] def Axd:List FQ.C:=[_lc [Af0,DM,AR,Ae,Da,Bb,AA,Ak,Ag,Ax,Ad,BH,DX,IQ,DP,Ee] [3,Akr,Au2,Au3,Ap4,Ap4,Aky,Au4,Au5,Au6,Au7,Au8,Aks,Akt,Aku,-0x5b000cb43a138b064a669dad4ce480d9],_lc [Af0,Bb,AR,Ax,A1,Ad,AA,Ak,BF,Av,Be,Aq,DX,IR,DP,Dh] [1,Am2,Au0,Au1,AuY,AuX,AkA,AuZ,Am3,AuW,Ao3,Akn,Akv,Akw,Akx,ArC],_lc [Af0,BH,AR,Ae,Da,Bb,AA,Ak,Ag,Ax,Ad,Aq,DX,IJ,DP,EZ] [3,Au8,Au2,Au3,Ap4,Ap4,Aky,Au4,Au5,Au6,Au7,Akr,Aks,Akt,Aku,0x5b000cb43a138b064a669dad4ce480d9],_lc [Af0,AP,BF,I1,An,AA,MH,AB,Be,AK,Aq,DX,Ch,Gh,AO,Gw] [1,0x5b7b797b4a2b9800634cac14cedcf330,Am3,0x85297bf20692962db1d34924b42f6440,0xb3d63e6c3495737a48689182e7c97e00,AkA,0xc3903c14a75a624e2545ed001debd540,Am2,Avd,0x1705a17db5074539d9b9943e6c5e9bfb0,Akn,Akv,Akw,Akx,Ave,0x398d1db9d1dc25c77256494b7cdd661],_lc [Ahi,EB,Ah,Ag,A2,PU,AA,Bm,DM,A5,AM,Ar,E5,L5,U1,Zo] [3,AkS,Avo,Avp,Avq,Avr,Aky,Avs,0x14d4377831b7d992e0a5046b2b816b3ce,Avt,ApX,Akr,Aks,Akt,Aku,Ap7],_lc [Ahi,PU,Bm,Ah,EB,A2,Ag,AA,Z5,DM,Aev,A5,Ar,E5,L5,U1] [3,Avr,0x3b4596ded3f1c66498cb47f1815e06700,Avo,AkS,Ava,Avp,Aky,0x82035bd9e46a19d6bee5712b6e9ab06d,0x59c38945df296fd554e81f2a566859ece,ApX,Au9,Akr,Aks,Akt,Aku],_lc [Ahi,A3,Bm,AP,Z5,PU,AA,Ag,DM,A5,A2,Ar,E5,L5,U1,TY] [1,AkU,0x24b8222a3972c854c0576c06d3d582700,0xe4aaef8c8c886c39bc80d7fd55cfb200,0x7f7b58ac2921b3a6584863018175f2f,0x19816891811da78c2e0fbcc354993ec80,AkA,Ama,0x3fd862d72ffcdc58371f5d256e39c939a,AlR,Ak6,Akn,Akv,Akw,Akx,AkS],_lc [Ahi,D2,I0,AP,A5,Ah,Do,EB,An,AM,A2,Ar,E5,L5,U1,Zo] [3,Aky,ApY,0x1bc572914dab8fcc6c813e5594482fec0,Avt,Ao1,Ao5,AkS,Avs,ApX,Avq,Akr,Aks,Akt,Aku,Ap7],_lc [Ahi,Af,Ee,An,AA,Ao,Ah,Bm,AB,Ai,A2,Ar,E5,IK,Gj,Az,DM] [3,AkU,Ap9,Ao6,Aky,AkU,Ao7,Ali,AkV,Am4,AkT,Akr,Aks,Akt,Aku,Ao8,Aqa],_lc [Ahi,D2,Ee,AK,An,Ah,.le (.add (.k 70) xk1) xv4,Do,Ao,Af,AB,AN,A2,Ar,E5,IK,Gj] [3,Aky,Ap9,AvB,Avz,Any,Ali,Ao5,AkU,AkU,AkV,Am4,AkT,Akr,Aks,Akt,Aku],_lc [Ahi,AB,Af,Bm,Ah,An,AA,Ao,DM,Ai,A2,Ar,As,Pr,Gj,Az,EW] [3,AkV,AkU,Ali,Ao7,Ao6,Aky,AkU,Aqa,Am4,AkT,Akr,Aks,Akt,Aku,Ao8,0x26199972527d517e23e14d81e011722d],_lc [Ahi,Af,Ac,Do,Ao,An,Ah,AB,Ai,A2,Ar,D2,YU,EX,NZ,Ab,O5] [3,AkU,Aqd,Ao5,AkU,0x6dc1606b3002146b94fcb5a5b0c6246c0,0x46d4f7c8d4b084a72a830a51615c6b180,AkV,Am4,AkT,Akr,Aky,Aku,Aks,Ali,-0x2bf776ea0121c1825587da4572cdc63c0,Akt],_lc [Ahi,Ac,AQ,Al,Ah,Do,AH,Af,An,AB,Ao,A2,Ar,D2,Gy,O5,XA] [27,-0x2cb469337a8e3cda3ff1a87039d95ef04,0x315f8aae7290410649969863603036e40,0x10f8c258708393876802b1bd7d3a378800,0x26fb14350ebc3eea4375130599f2ed21c0,0x81195a02e439cd951c3663238236677f3,AvL,AvM,0x2be74cb7f1968c415756d1a789642dd900,0xab8033a96966512b4d60a1fe005bc580,AvM,0xf9cb6ca34609e5876b230234bdbd51c0,AvN,AvO,AvP,AvQ,AvR],_lc [Ahi,EU,Ah,Do,D2,Ao,AB,AN,An,Az,A2,Ar,E5,ER,Ge,Af,Dk] [3,Ali,Ap5,Ao5,Aky,AkU,AkV,Am4,0x5ff5edaca191592f4db28922e3b532b00,AvL,AkT,Akr,Aks,Akt,Aku,AkU,Ap9],_lc [Ahi,L0,AB,AZ,Af,Az,Do,Ai,D2,An,Ao,AW,Ar,E5,ER,Ge,Dk] [3,Ali,AkV,AkT,AkU,Any,Ao5,Ap5,Aky,ArD,AkU,AvB,Akr,Aks,Akt,Aku,Ap9]]
theorem Axe:ucx.ucv 16 Axd=true:=by decide +kernel
@[reducible] def Axf:List FQ.C:=[_lc [Ahi,A3,Bm,Av,BS,PU,AA,Bf,Ag,Z5,A5,A2,Ar,E5,L5,U1,DM] [1,Aor,0x153c8f475feee100d7940811acb0c7b80,AkX,AkS,0xb9c5ae6bde8eba3569b76bfefd42e300,AkA,AkS,0x19552f2c31516e7e58d350dc7bbc99740,ArE,0x46ee412356a7b6e3137471072bb98f40,0x502ead753cce01c22a62c6716ba42080,Akn,Akv,Akw,Akx,0x20e13d117cf50db06598953b1ff053c9a],_lc [Ahi,Bf,D2,Ai,Do,Ah,AP,BS,An,Z5,AM,A2,Ar,E5,L5,U1,I0] [1,AkS,AkA,0x8d9a47a535b4a771ac458f38655e600,0x4c80cd0b31e95d61d7d460acbef0d509,0x16cb6e5e7038c391118425df105fa66c0,0x18edf171049e29039f01dcd63aedeb40,AkS,Ap8,ArE,Aor,Alg,Akn,Akv,Akw,Akx,0x9a03460a205f55d80f89151bcdc99880],_lc [Ahi,A3,Dp,Ba,An,BS,Bm,Ah,Bf,Ag,EB,A5,A2,Ar,E5,L5,U1] [4,0x26199972527d517e23e14d81e011722d0,-0x267de7c553b430ea0e6ec576080006c9c,-0x133f52b23f2879ecb048d375b608b9574,0x1f6f3298fb42162836a7063b539646e26,Avu,0x1ccf0d84101744214231eed09bde1e060,0x2dd64f5b1023a5780e52d59859d7743e6,Avu,0x3028ef7d2d16447f4a89dd882eb5e3734,0x33b4154d2aadb1c40901cd21d316d5e,0x18b35527bbea562db013da66d9e0f7a2b,0x162a8e3cf973a03b14f744863e1177e5b,0x9f7cd86ba2cab10ed608fb44e3e76030,0x2394dec3b05598dc682df2616cf24814,0x81a4f05e034e27868739c0a45322650,0x1a94cebc9b21c82d23ac29e0d0a69008],_lc [Ahi,An,Bj,Ai,AP,Ah,Bm,BS,Bf,EB,AM,A5,Ar,E5,L5,U1,Dq] [6,0x25cd875a08443ac848e6b00913472de60,Avv,0x959448b709ee6740913d94fea1a3c6d9,0x3ee422b05302804ae6baf2fc5bf698bf5,0x83a599b8eb37f87efc373360e2b9c71ce,0x2b3694461822e631e34ae638e9cd2d090,Avw,Avw,0x4d8e1ff3c0048aa60d82b3b2bca240d,0x3926662b7bbbfa3d35d1f442d01a2b438,0x3cd2a6023b210ebe8aae0d0e9b73f9b8,0xef3b44a174300996410d78e755db1048,0x355f4e258880654a9c44eb92236b6c1e,0xc277688d04f53b49cad6a0f67cb3978,Akn,-0x301d324eddfa0c68bd81be7630fbad830],_lc [Ahi,An,Ai,AP,Ah,DS,Bm,BS,Bf,EB,AM,A5,Ar,E5,L5,U1,E2] [2,0xc99d7c8ad6c1398184ce5585bc264a20,0x31dc183d034f77c03069dc54e08becf3,0x14f6b63ac6562ac3a23e50fec95232ea7,0x2be1dde84e67fd7fa967bbcaf63ded09a,Avv,0xe6786c2080ba210a118f7684def0f030,Ap7,Ap7,ArE,0x130cccb9293ea8bf11f0a6c0f008b9168,0x1446375613b5af94d8e4af04de7bfde8,0x4fbe6c35d16558876b047da271f3b018,0x11ca6f61d82acc6e3416f930b679240a,0x40d2782f01a713c3439ce0522991328,0xd4a675e4d90e41691d614f068534804,0x99f4a898a45db7eaf12f90028fba6b94],_lc [Ahi,AG,CT,Ah,Af,An,AA,Ao,Az,Bf,AB,Ap,Ay,Ar,E5,L5,U1,DM] [5,ArF,Ali,Aos,AlB,Aot,AmD,AlB,Aou,Ali,AkX,AnA,Aov,Amb,AmU,AmV,AmW,AnV],_lc [Ahi,Ah,Bm,C8,Af,AP,AA,Ao,Bf,AB,An,A3,Ar,E5,L5,U1,AM,DM] [1,0x136ccfa217e982dd62942fa9b490c59a0,0x938cc3607b099f9f8e68db779366bdc4,Am3,Avx,0x77d0d92f999643b6281e1b9e8562e990,AkA,Avx,Avd,Am2,0x15716752d382401b0e342b0a69d6f19dc,0x1ecd713da3128d61ba5bd7a79bfb9a04,Akn,Akv,Akw,Akx,Ave,0x8d9b6eecc787fa2a83da086b8fb9c122],_lc [Ahi,Ah,CT,Az,AG,Af,AZ,AA,Ao,Bf,AB,An,Ay,Ar,E5,L5,U1,DM] [5,Aos,Ali,Aou,ArF,AlB,AnA,AmD,AlB,Ali,AkX,Aot,Aov,Amb,AmU,AmV,AmW,AnV],_lc [Ahi,Av,Ee,Ah,Af,Bh,AA,Ao,Bf,CT,AB,Ap,.le xv4 (.k 70),Ar,E5,IK,Gj,DM] [3,0x54922893f62b51df925180bdcf78f0540,Avy,Any,Ao4,0x3d59dbd3cbfbd1558f0909db4de240a40,Aky,Ao4,Anz,Avz,AkV,AkT,AvA,Akr,Aks,Akt,Aku,0x745986613fe7c74865f30184ede955a4e],_lc [Ahi,Bf,Ee,Ba,An,CT,Ah,Ao,Af,Az,AB,Ap,Ay,Ar,E5,IK,Gj,Dp] [5,Ali,AnB,-0x180f275ecef29867dc5b0853238ae7ad1,Aot,Ali,Aos,AlB,AlB,Aou,AkX,AnA,Aov,Amb,AmU,AmV,AmW,-0x327955e9d7c9576c53e59ad7cba3fdad3],_lc [Ahi,Bj,Az,Af,Bh,CT,Ee,Ao,Ah,An,AB,Bf,A2,Ar,E5,IK,Gj,Dq] [15,AmD,Ao9,AmF,Apa,AvC,AvD,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AmZ,Am0,Am1,-0x7f5cda5eb8696ddd1f55c8343f61115a8],_lc [Ahi,Ee,Az,Af,Bh,DS,CT,Ao,Ah,An,AB,Bf,A2,Ar,E5,IK,Gj,E2] [15,AvD,Ao9,AmF,Apa,Ao2,AvC,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AmZ,Am0,Am1,Aqb],_lc [Ahi,DM,Ee,Ab,An,Af,AA,Ao,Br,CT,AB,AN,A2,Ar,E5,IK,Gj,Ah] [5,AnV,AnB,-0xa98263e0980d74aa597a0ad09e45d840,AvA,AlB,AmD,AlB,ArG,Ali,AkX,Aow,AnA,Amb,AmU,AmV,AmW,ArH],_lc [Ahi,DM,Ee,Az,DJ,AZ,Af,AA,Ao,Ai,CT,AB,An,Ar,E5,IK,Gj,Av] [5,AnV,AnB,ArH,Ali,AnA,AlB,AmD,AlB,ArH,Ali,AkX,0x1bae8e0fec8177f9e8742105a0b33f6c0,Amb,AmU,AmV,AmW,0xa98263e0980d74aa597a0ad09e45d840],_lc [Ahi,AB,Af,CT,Ah,Az,An,AA,Ao,Bf,DM,Ap,Ay,Ar,As,Pr,Gj,Dh] [5,AkX,AlB,Ali,Aos,Aou,Aot,AmD,AlB,Ali,AnV,AnA,Aov,Amb,AmU,AmV,AmW,ArF],_lc [Ahi,AT,BS,Ah,Ey,BJ,Bf,D2,An,Ai,A2,Ar,E5,Pr,Gj,AA,EZ] [1,Aor,AkS,ArI,ArJ,ArK,AkS,ArL,Ap8,ArM,Alg,Akn,Akv,Akw,Akx,ArN,0x22de581d7fd27661e35130afc2e004cf],_lc [Ahi,AT,BS,Ah,Bf,Ey,BJ,A2,D2,Ai,An,Ar,E5,Gh,Gj,AA,Js] [1,Aor,AkS,ArI,AkS,ArJ,ArK,Alg,ArL,ArM,Ap8,Akn,Akv,Akw,Akx,ArN,AvE],_lc [Ahi,AT,BS,Ah,Bf,Ey,BJ,Ai,D2,An,A2,Ar,E5,IK,Gj,AA,DT] [1,Aor,AkS,ArI,AkS,ArJ,ArK,ArM,ArL,Ap8,Alg,Akn,Akv,Akw,Akx,ArN,AvE],_lc [Ahi,Af,Ac,An,BG,AA,Ao,Ah,AB,Ai,A2,Ar,D8,Nw,Ge,GO,Az,DM] [3,AkU,Aqd,Ao6,Ap6,Aky,AkU,Ao7,AkV,Am4,AkT,Akr,0x10ed6b0e29948dfc64f3d6e6e0b874af1,Akt,Aku,Aks,Ao8,Aqa],_lc [Ahi,Af,Ac,An,BG,AA,Ao,Ah,AB,Ai,A2,Ar,I9,D9,DM,Gk,Az,EX] [3,AkU,Aqd,Ao6,Ap6,Aky,AkU,Ao7,AkV,Am4,AkT,Akr,Akt,Ap6,Aqa,Aku,Ao8,Aks],_lc [Ahi,Ac,Ah,Af,Fj,AA,Ao,GO,Adh,AB,Ai,A2,Ar,DM,BG,YU,Av,O5] [1,-0x49a842c3ee32da553357e4039274aadc,Anz,AvG,0x71dcc1ea18d82a77e3824d349f7c5bc3,AkA,AvG,Akv,0x8d7f29b7627f3f42b692f25fa5db90b0,AkS,AmE,Alg,Akn,0x15189ce97e52afda75d3f78b053cffcba,0x7ac1f99b04ed90aefd8dc9ccfab8edc8,Akx,0xe0cd21dba057a572fd588c77d89ae180,Akw],_lc [Ahi,Tv,Ac,Az,AK,Fj,AA,An,AB,A5,A2,Ar,DM,BG,YU,GO,O5] [1,AkU,AvH,Anz,Ama,AvI,AkA,0x54f5cd1e8cd246ca3607895012f249c0,AkS,AlR,Ak6,Akn,AvJ,Ak6,Akx,Akv,Akw],_lc [Ahi,Ac,AK,Ci,Ah,Fj,AA,Tv,An,AB,Ar,DM,BG,YU,GO,AO,O5] [1,AvH,0xc87f05b62ad224ab53c83a73a20abac0,Alg,Anz,AvI,AkA,AkU,AvK,AkS,Akn,AvJ,Ak6,Akx,Akv,AmE,Akw],_lc [Ahi,Aj,Av,A2,Bf,Ah,Af,AA,Ao,Bh,DM,BO,AB,Ar,As,IS,Gj,Dh] [3,0x29e01705c3158df261ed46ab8e7048da0,0x536a1b09b9668883af73b610877b9e2c0,AkT,AmE,Any,Ao4,Aky,Ao4,0x14a1d25845ab0cbf0ff98ddd076f49f20,0x20995855b9bcab63a218742dd108c3f0e,-0x1eb07e66c13b642bbf6372733eae3b720,AkV,Akr,Aks,Akt,Aku,Avy],_lc [Ahi,Ah,BO,Af,Az,An,AA,Ao,Bf,DM,AB,Ap,Ay,Ar,E5,DP,Gk,Di] [5,Aos,ArG,AlB,Aou,Aot,AmD,AlB,Ali,AnV,AkX,AnA,Aov,Amb,AmU,AmV,AmW,AnB],_lc [Ahi,Ah,BO,Ao,Af,Az,An,AA,Bf,AB,YU,Ap,Ay,Ar,As,EO,DM,Dj] [5,Aos,ArG,AlB,AlB,Aou,Aot,AmD,Ali,AkX,AmW,AnA,Aov,Amb,AmU,AmV,AnV,AnB],_lc [Ahi,FM,BO,AB,Bh,B1,AA,Ao,AK,GR,DM,Bf,A2,Ar,E5,ER,Ge,Dk] [3,0x2701cb8f7ec274ca39b33c75ddd85c140,-0x1a87d7d26277dbdc823b8d71ef192b210,AkV,0x4149af3ee0dd087ea938af95789ab6e0,0xc6490cff8d9b3e7e83e1de260508e330,Aky,0x18c9219ff1b367cfd07c3bc4c0a11c660,0xb9b0e8df20fa22d862a3ca07395a3b00,0x2e08bd9a21d916419f152bacde05592b0,0x18480b2cfc359ac527c8aa2b31dea34ee,AmE,AkT,Akr,Aks,Akt,Aku,0x32e12d3697394bb2226c4ac50e8d2c5f]]
theorem Axg:ucx.ucv 17 Axf=true:=by decide +kernel
@[reducible] def Axh:List FQ.C:=[_lc [Ahi,Pz,D2,AK,FL,BQ,Do,An,C8,BO,GQ,AN,Ar,As,Gh,Gj,Dl] [3,AvX,Aky,Ao1,0x56b62bf9b3c836d5d79a35c2f91910580,0x196245f7b57254f3ead4ca78969638600,0x4d0599862b92310d2ff2c7a6c2c714a1b,AvY,AkV,0x521b457973ffe1ad41670fb45ca967180,0x40fae654321a9a1f2294888dad31c1500,AvZ,Akr,Aks,Akt,Aku,ArX],_lc [Ahi,G8,J6,D2,GQ,BO,BQ,Do,AK,C8,AN,Ar,As,Gh,Gj,FL,Dl] [3,AvY,AvX,Aky,0x4b2cf568298093653d1d4d42b382eab40,0x70b172b55a31cd7f91015dd36f9ce3440,ArY,0x6169b7ae1a5e239965045110cf696769b,Ao1,AkV,AvZ,Akr,Aks,Akt,Aku,0x60e83b0dab2e301bf222fa77ff6a39bc0,-0x1692a80833d785d067b03e61d5c9cf4e9],_lc [Ahi,FN,J6,AP,BO,An,AA,Bf,C8,DM,Ay,Ar,As,Gh,Gj,GQ,Dl] [1,0x3120efebd07498073258fd634ff327b40,Av0,0x1b0c073ce13d3adb401becbca738ec000,-0x15c2836dff1f4ccd71e14d7c86655aac0,ArY,AkA,Ama,AkS,0x21ed255ebb55e5499a332010d35979b1a,0x3df89469e09e0782afca4322d607b18c0,Akn,Akv,Akw,Akx,0x283ee75bb57551e9a806816e596cc4500,0x74e87bd3604226330a85bbace4dcf2bd],_lc [Ahi,AU,D2,Ah,BO,HZ,AK,Do,Dl,C8,BS,FL,Ar,As,Gh,Gj,AN] [1,Av1,AkA,Av2,Ao3,Apd,0xb8e48483eb6f2c1ff79d6d4258a18100,ArZ,Ar0,Am3,Am2,Ar1,Akn,Akv,Akw,Akx,Ar2],_lc [Ahi,D2,Ji,FL,BO,AI,AK,Do,AN,GQ,BS,BQ,Ar,As,Gh,Gj,Dl] [1,AkA,Alg,0x18ab5613006f9e7f19b5c211a2093fc80,Aor,0x3b2fe96cbcec2a2bceb814e5e73e7340,Ama,0xada57cbe8f87b1d19192b11d57028609,AmE,0xe3fdf165342136c1015a1c703fcd1300,AkS,0x2a3842f955927c8b97a2b071428a3000,Akn,Akv,Akw,Akx,-0x1cca9cd917aacc8794fa7ba80efa6813],_lc [Ahi,HV,Ji,Ah,AU,Do,Ag,BQ,FL,BO,AN,Ar,As,Gh,Gj,D2,Dl] [3,AkV,AkT,Ali,0x6e28667eac5858fe410644147b8087500,0x157162db1ebf4169d221af992fb2d241b,0x220b32dda555a6ec62e09c39486f2ddc0,AkU,Any,AuU,Am4,Akr,Aks,Akt,Aku,Aky,-0x304359492f94538d1f84a44df3f74539],_lc [Ahi,Av,D2,BS,BO,Do,ET,C8,Ah,G8,AN,Ar,As,Gh,Gj,BQ,Dl] [1,0x1040908fde35d48ac697703e27ebc4c58,AkA,Am2,0x389bf6442982404993af8131facad4cc8,0x2bd23bc254130012c7a0829ae3e9b5539,Ar1,Am3,0x27ff3a83f938179e0e1ba328e148b4198,0x295b7729f74645ed51ba78909dc914548,Ar2,Akn,Akv,Akw,Akx,0x128b6f65ac8405959f4ef174f766c0658,-0xd4b95224c11079fb09c108bf05f3dbe5],_lc [Ahi,FN,Uy,ET,An,AN,BO,Do,Az,BS,AK,Ar,As,Gh,Gj,D2,Dl] [1,0x7ea8c8ec00b775a2c6e81153c79e9000,Alg,0xa6b76fcad2d8b1309a0204a9e0c6e980,0x4378df7f43cb4b76f82ffc6de0601cc0,Anz,AkS,0x5934f6cbe462b8ba624d503ad1ee2609,0x1607d1e36b1676b6603b970a8de09cc80,AkS,Ama,Akn,Akv,Akw,Akx,AkA,0x2df9561e88310e11cbf88ace2ed3bed],_lc [Ahi,Av,D2,Bl,BO,Do,BS,C8,Ah,G8,AO,Ar,As,Gh,Gj,FM,Dl] [3,0x14fc11d91519baa23149961cc0de80860,Aky,Av1,0x2ecf8396be28e9a214806793dc3bad40,0x837fec48939e0486fa761445424e2f05b,0xc1ded639f1950dd7e82a7456c8c0c90,0x6f0513d6c9cb8275132c00fafefecf0,0x5c380fb5662083dc07d62edcecf54e820,0x604cc5a7604b0ec9d2b2af1422766f330,0x1d4dfa03c51d6f41241755c0afbed6e20,Akr,Aks,Akt,Aku,0x379db1b039d98e998c228e249aebb9ab0,-0x20f1577142d1261f893502fc636485c85],_lc [Ahi,BS,An,Dl,D2,Do,Ai,C8,GR,FN,AW,Ar,As,Gh,Gj,FM,BO] [1,Am2,Av4,Ar0,AkA,ArZ,Ama,Am3,Av2,Apd,Av5,Akn,Akv,Akw,Akx,Av6,Ao3],_lc [Ahi,BS,An,Dl,Az,BO,EU,Ai,C8,FN,Do,AW,Ar,As,Gh,Gj,D2] [1,Am2,Av4,Ar0,Av6,Ao3,Ar1,Ama,Am3,Apd,ArZ,Av5,Akn,Akv,Akw,Akx,AkA],_lc [Ahi,Dc,BO,FL,Cl,Ah,D2,Do,AK,A5,A2,Ar,As,Gh,Gj,GQ,Dl] [1,All,0x6bcaf69871047a87481b4f1b2645e380,0x1f658a0cd01447ab32f12dd15beb52ac0,0x4c088e36b2d51629edecf837f6cc9900,AmS,AkA,0x12416ba3c13f25270680afee30b7c9c09,0x11acea4e057cf02e85b08f037f0bbdc00,AlR,Ak6,Akn,Akv,Akw,Akx,0x1366949ce457c20bad1079e6c3316ec40,Alh],_lc [Ahi,Dc,Az,An,ET,Do,D2,BO,Ah,A5,A2,Ar,As,Gh,Gj,CJ,Dl] [1,All,0xdb89fbeca97577cad409ecddcdf94ec0,0x1fee84f84704e456624cfd8dfd521a700,Av7,Av8,AkA,Av9,Ama,AlR,Ak6,Akn,Akv,Akw,Akx,Ap0,Alh],_lc [Ahi,JO,Ce,AK,AeC,Ah,Do,D2,ET,A5,A2,Ar,As,Gh,Gj,BO,Dl] [31,0x1379c4ce08e643632d1bc32fbf71f7ca0,0x15b261c406f4112119384e43463e16cc20,0x1ae5901ab52a57281c1d0f7ce968ff4440,0x1aa5012964e6f64894125e4ddc7e891c0,0x131bd92e3f2a0acd3e731329ddbb106e80,0x4d00925df41338cd03f6083726e9cd20d7,0x952ac0e56979b0ea563466d042c39c643,0x1314335a60f92c69bc407dda5d74642520,0x9be36ae07b3d4b149ee95718584f9f400,0xadd03cbf29277c24db571c96342618ac0,0x4d4078d422da2dc32fac59b55e6412974,0x113c1be6c969760ac276416730c55ae9b,0x3ecbe46d8999db25297ff94f9844a8ec,0xce014235b245cf5dd476448e510adc3e,0x21de7cc4cc83fb3f1569a8411de551aa60,-0xe1ed2f0b9d0e6d2ae7709f4fd2ae0a98d],_lc [Ahi,Ce,BO,AK,Az,AA,DI,TN,An,A5,A2,Ar,As,Gh,Gj,D2,Dl] [1,0x61aa755e9e8359003fb2ee96e60a4a80,-0x28e09216736759c4726402d086dcf800,Ama,0x51c1242ce6ceb388e4c805a10db9f000,0x5405721b4e556270cf3a4f44ec91af7,0x8a8b077511eab2c4b216f1676ce74280,AkS,AvK,AlR,Ak6,Akn,Akv,Akw,Akx,0x47bcf3a747bc918bb42fa8e28959ca66,-0x101673186531712f0a818c19fbfd1713],_lc [Ahi,JP,D2,Ce,BO,ET,Do,AK,E7,A5,A2,Ar,As,Gh,Gj,An,Dl] [3,Ap3,Aky,0x20b6c0cf7a6c492d55e6023516cfbab00,0x14360e3c9530d6f95d851ed5172d1aa80,0x23fce04fc33590de91a21bbfca2dabb80,0x36c442eb43bd6f7513820fca92275d41b,0x59b1240189eb1e3f4fd62c6ac4a02bfc0,0x68c3f0091928f627778331566bbe2100,Al9,Al8,Akr,Aks,Akt,Aku,0x3d79dd56f5d08dd442ed873efcf23d540,AlX],_lc [Ahi,Dc,BO,Ab,ET,Do,An,D2,Ah,Ai,A2,Ar,As,Gh,Gj,Br,Dl] [1,All,Av9,-0x17c74bcd4627aee95caa8364141e866c0,Av7,Av8,0x2da724b7119c3bd30f8d9c5bda31af5c0,AkA,0x257749b2e5999a8ff4c4d1b8963c84400,AmE,Alg,Akn,Akv,Akw,Akx,Ap0,Alh],_lc [Ahi,Ct,DM,E7,AP,An,AA,FN,AK,A5,A2,Ar,As,Gh,Gj,BO,Dl] [1,All,0xecaa8f866fc79cd92e83099339cfb9a,Aoq,Aoq,0x16acb41d2d2109bce8cc9371768f5fcc0,AkA,Ar3,0x1efd16809b9177502e861751d2aa09ac0,AlR,Ak6,Akn,Akv,Akw,Akx,-0x542460664ac3df7115efef8e65585b00,0x301ed0053a83576fca55bc579a58bdad],_lc [Ahi,Db,BQ,Av,BO,C7,Do,D2,Ah,Az,A5,A2,Ar,As,Gh,Gj,Dl] [3,AkV,Aqe,Aqf,Aqg,Aop,Aqh,Aky,Aqi,Aqj,Al9,Al8,Akr,Aks,Akt,Aku,ArX],_lc [Ahi,Db,D2,Az,C7,Ah,BO,Do,Av,BQ,A5,A2,Ar,As,Gh,Gj,Dl] [3,AkV,Aky,Aqj,Aop,Aqi,Aqg,Aqh,Aqf,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,ArX],_lc [Ahi,Dy,Bf,Az,AS,Ah,Do,BQ,D2,BO,BS,An,Ar,E5,NH,Gj,DT] [27,0xde0a27ad939704ea265801f5fdfd9e0,0x62086484e3122fa76d5aaeae452513840,0xb1bcd6e3aec458ee3934c0971ee290a40,0x4e54725f110c938bd7fb4a72711596100,0xe5c1bebdb1f89531bda986498351d2180,0x8e7a9604fd9a6037541e9b4b659ec07f3,0x5a88d6aca2ddb7d22bdf609a7edb8d340,AvO,0xbbc24b5a526bb8f573b2dd48ef6b46e80,0x9d9f912e902ce0dcaafb21dea07beba0,0x1491fc4d7f9933207f85bc3dca0d7b120,AvN,AvP,AvQ,AvR,0x378639ebc48cf14c1c9970bb49367c901],_lc [Ahi,Dc,BO,An,Ce,Az,Do,D2,Av,A5,A2,Ar,E5,NH,Gj,AS,DT] [3,Ap3,0x83718cca9745159d7a46aea7e7336c00,0x91a62cac8ed88a4498f8149a6bb9840,AuF,0x1f61878fd333f3d1601b532a982852300,Awa,Aky,0x18bbada30cdd63c25879069499b851440,Al9,Al8,Akr,Aks,Akt,Aku,Ar3,Awb],_lc [Ahi,Ct,An,D2,Bl,AS,Do,Ah,A5,BQ,A2,Ar,E5,NH,Gj,BO,DT] [3,Ap3,0x140a4697d87106b8a2e2eaaa00c68fc40,Aky,0x4f760076ddc09d3bff2d7bff1024d6f0,0xec9be884837e0e7732724600b1c20870,Awa,Ar3,Al9,0x43ccc5021652083d8a76bb5355559da0,Al8,Akr,Aks,Akt,Aku,0x6c1f15e10867eba090d92d507194f960,Awb],_lc [Ahi,Db,Av,D2,BO,C7,Do,Az,BQ,A5,A2,Ar,E5,NH,Gj,Ah,DT] [3,AkV,Aqf,Aky,Aqg,Aop,Aqh,Aqj,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,Aqi,Awc],_lc [Ahi,Db,Az,D2,C7,BO,Do,Av,BQ,A5,A2,Ar,E5,NH,Gj,Ah,DT] [3,AkV,Aqj,Aky,Aop,Aqg,Aqh,Aqf,Aqe,Al9,Al8,Akr,Aks,Akt,Aku,Aqi,Awc],_lc [Ahi,DU,BS,Ah,BQ,Av,BO,Do,Az,D2,AS,Bf,A2,Ar,E5,IK,Gj] [3,0x565fd68b47006596beef72f82cef3839,AkV,0x1527a7d2defc9f54e62c6881529aa71c0,0x78dc1a08e6e43b3d2384560d5ac6be80,0x48e89694b25f706b73c13250c606dc00,0xdcb7cbd4075d43f143a42019b8e11d00,0xbb8196a608e5b31380b40a044379bf1b,0x153b2a81e92c6748efde411f528e4f5c0,Aky,0xb250cd91067f25fbe0c97b36ba768c80,AmE,AkT,Akr,Aks,Akt,Aku],_lc [Ahi,Bf,BO,Az,Ba,An,BQ,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,Dp] [3,Ar4,Ar5,Ar6,-0xe6f7e05af5e5b7184369e9848868b017,Ar7,AnB,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,-0x1112836eb71c71565cef3b07cac2cc215],_lc [Ahi,Bf,Bj,Az,An,BQ,BO,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,Dq] [3,Ar4,AkA,Ar6,Ar7,AnB,Ar5,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,-0xc42aec2275252db30dd062a5d409dcb8],_lc [Ahi,Bf,BO,Az,An,DS,BQ,Ao,Ah,Af,AB,Ap,Ay,Ar,E5,EO,Gi,E2] [3,Ar4,Ar5,Ar6,Ar7,Aky,AnB,Aoy,Ar8,Aoy,AkV,AkT,Ar9,Akr,Aks,Akt,Aku,0x2a3056907be15e4d8b89c6f823c411fe]]
theorem Axi:ucx.ucv 17 Axh=true:=by decide +kernel
@[reducible] def Axj:List FQ.C:=[_lc [Ahi,Ac,Az,Af,Bh,Ck,AA,Ao,Ah,An,AB,Bf,A2,Ar,Fk,Nw,Ge,GP,DM] [15,ArO,Ao9,AmF,Apa,Aqc,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,AvF,Am0,Am1,AmZ,Aqb],_lc [Ahi,Ac,Az,Af,Bh,Ck,AA,Ao,Ah,An,AB,Bf,A2,Ar,I9,Fl,DM,Gk,EX] [15,ArO,Ao9,AmF,Apa,Aqc,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,Am0,Aqc,Aqb,Am1,AmZ],_lc [Ahi,Ac,Az,Af,Bh,Fm,AA,Ao,Ah,An,AB,Bf,A2,Ar,DM,Ck,YU,GP,O5] [15,ArO,Ao9,AmF,Apa,AvF,Ao2,AmF,Apb,Apc,AmC,Aow,AmX,AmY,Aqb,Aqc,Am1,AmZ,Am0],_lc [Ahi,Dy,Ac,Az,AZ,Fm,AA,Ai,An,GP,Fa,Bf,Ar,D2,Cp,YU,Tv,O5] [1,AkS,0x7779b86d8f13cbf50c0216eb2d1e2034,Arv,0x3aaf482a31a9efd296eeb46bc4faaaa0,0x114bc4515a34d752c3d54fbd3fb2f63b,0x1c4322fde73f98c59faed0a9accd4bf7,0x15c2836dff1f4ccd71e14d7c86655aac0,0xd3ff6ea5858fd83f9ec0e4dcd0d773c0,Akv,0xa3c4539e91c7db105e40cb002ff7f260,AkX,Akn,0x30ba27cb15624eed21747d2d2b559966,Arw,Akx,0x1b5e6c7dd1554b39c077afe6c98dcd080,Akw],_lc [Ahi,Af,Ac,An,BG,Ah,Ao,D2,AB,Ai,A2,Ar,L8,US,G0,GO,Cp,Az,DR] [3,AkU,Aqd,Ao6,0x1174b2628251214dcb25bc520018c2acc,Ao7,AkU,Aky,AkV,Am4,AkT,Akr,Akt,Aku,0xd4bc48fa781f35f3aeb71085b6dc9cb1,Aks,ArP,Ao8,0x6da5d4c9ffeb59ba33262cbf5caf1221],_lc [Ahi,Af,C6,An,US,Ac,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ba,AF,L8,Cp,DR] [15,Aox,AmZ,ArQ,Am1,ArR,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,-0x482d761c6cd7c937951118f96aa0b7073,ArV,Am0,ArW,AvW],_lc [Ahi,Af,C6,An,Bj,US,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ac,AF,L8,Cp,Dq] [15,Aox,AmZ,ArQ,AmD,Am1,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,ArR,ArV,Am0,ArW,-0xa34ab205106f3a253a0e5a8a96bcdfd4],_lc [Ahi,Af,C6,An,DS,US,Ao,AH,Ah,AB,A1,A2,Ar,GA,Ac,AF,L8,Cp,D2] [15,Aox,AmZ,ArQ,AvW,Am1,Aox,ArS,ArT,AmC,ArU,AmX,AmY,Amb,ArR,ArV,Am0,ArW,0x25e9a39d4cde3d2d65152afd9daa015ce],_lc [Ahi,BS,An,Fd,Az,Fh,BO,Do,Ah,C8,Dl,AN,Ar,As,Gh,Gj,ET,D2] [1,Am2,0x2761bda127563c3617556420be487c6b0,Apd,0x1a42cf384e3d649c3fad3665c15b5e180,Apd,0xf407f1a323bfa5c41f508a15d01c0780,0x23490b0517968a8ea167574d85f28e409,Ama,Am3,ArC,Ar2,Akn,Akv,Akw,Akx,0x25d117808cf4575e3f270d39e6e576280,AkA],_lc [Ahi,AcK,An,Dl,Fe,BO,Do,AK,C8,Go,FN,AN,Ar,As,Gh,Gj,Az,D2] [1,Av0,ArY,0x246aad1bf557825fba78b8d032036a1d,Av3,-0x1a30fc02464a3d89dde0cc559aef8840,0x181ed506a554e24e1c12c8018911c489,Ama,AkS,Av3,0x1d017c3df5b9ef125e55bcac233cc58c0,ApZ,Akn,Akv,Akw,Akx,Arv,AkA]]
theorem Axk:ucx.ucv 18 Axj=true:=by decide +kernel
@[reducible] def Axl:List FQ.C:=[_lc [Ahi,Ac,Az,Af,Bh,Ck,An,Ao,Ah,D2,AB,Bf,A2,Ar,L9,Ax,UT,GP,Gz,DR] [3,0x92a13408a6565182ee4d7ad8aa294644,0xeecae22001de4837d405b22981db9e10,AvS,0xb23d7b03dca1fb14c40505622592793c,AvT,0x2471638bcad8967ca866290fdb68b1574,AvS,0x12b77ea828e17dd63996b2a7e59711170,Aky,AkV,AmE,AkT,Akr,Akt,0x1dc9a16216fb11b7ae5a4524e54cba9c,Aku,Aks,ArP,0x1c0ce10b59592cb99edc97b84f630a35d],_lc [Ahi,D2,Ac,BG,Az,OP,Af,Ao,Ap,Ah,Ax,EH,Ar,.le (.add (.mul (-3) (.k 64)) (.mul (3) YKu)) YKt,An,AB,AbF,.le (.add (.mul (-4) (.k 64)) (.mul (2) YKC)) YJO,FR,DR] [3,Aky,0x620359e5651902b07b97d29b0afc6064,ArP,0xa010067d4bb040511c770c82c356f4d0,AvT,AvU,AvU,AkT,0x17a32c6254445e54a50f9d02517f5bab0,0x72dddf1fc9265ba7f7182b90bbdb4ce4,0x56cfdb2b2e796f1aea17de3136f9fdec,Akr,Akt,0x2ba4777f9d4a56acf13f974d2ac716b1c,AkV,Aks,Aku,Anz,0x177e14980b3b6d55e41b8ff28876d4a8d],_lc [Ahi,D2,Ac,An,BG,Az,OP,Af,Ao,Ax,Ah,Ap,EH,Ar,AB,US,AbF,L9,FR,DR] [3,Aky,0x284df91639cf30ce5f9cd355678f0624,0x358fa42338bb06bfce0ebb2d22dde234c,Akn,0x2ca544def51c9c8ce4810df77c7c4050,0x2cead8dffcb73034392694e02d668c43,AvV,AvV,0xd7db488a54e78af3a80f6a4a99daaad4,0x1ed9d87c39ad9890e88efceb05ed06f30,AkT,0x3fc9f46d8ab447c01f5f48c1d5f68c,Akr,AkV,Aku,Aks,Akt,Anz,0x121513849f2c81a8b17c080401249432d]]
theorem Axm:ucx.ucv 19 Axl=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAoW
open ProximityPrize.SubmissionBinaryLower.uAoW
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1->q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10->q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11->q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14->q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15->q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16->q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17->q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18->q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19->q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2->q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3->q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4->q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5->q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6->q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7->q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8->q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9->q9
open ProximityPrize.SubmissionBinaryLower.ucx renaming f13->w13
open ProximityPrize.SubmissionBinaryLower.ucx renaming f14->w14
open ProximityPrize.SubmissionBinaryLower.ucx renaming f15->w15
open ProximityPrize.SubmissionBinaryLower.ucx renaming f16->w16
open ProximityPrize.SubmissionBinaryLower.ucx renaming f17->w17
open ProximityPrize.SubmissionBinaryLower.ucx renaming f18->w18
open ProximityPrize.SubmissionBinaryLower.ucx renaming f19->w19
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kNW:MixRules62 .aux 64 ⟨0x1086166aa122453535a827d8806b68440,0x1086166aa122453535a827d8806b68440,-0x17bea9f41b024313478432eab95cef540,0x4059cc6194c5c4bc2a063067eff45c4c,0xabdbb0721ba84708c7c3af9662fd30b4,-0xec357cd3b06e0bc4f1c9dffe52f18d00,0x78fe91969a9c5805cb744a190c709cc,0,0x4cfd4ac8fca1e7b2c1234dd6d822e55d,0x19fa1165f35c0184e1644d43646b5c780,0x65a14e0593cadac453c77c7097ea880,0x9406c51e6264adf16ee556a3fea9140,-0x997e17d42e8b451498f7ae839713ba66,0x27df361ae8b2ac43b5823ed138f9d80c,0x8e537b0ec1566371a0b7c985b3c9205,0,0x20693c1780d389e1a1ce702914c8994⟩ 0x6a533af26c8720b48eb0a783429a402:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have d:=h.q.hr
  have u3:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.q.hv.2
  have u7:=h.limit
  have u9:=h.pay.pole.1
  have v1:=h.pay.pos
  have v2:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0,n0⟩|⟨s,m,h0,n0,i1⟩;exact w15 Aw0 0 J o re erz ezr n u4 v1 u9 un h.cz f0 b1 n0;exact w15 Aw0 1 J o re erz ezr n u4 v1 u9 un f0 b1 i1 n0
  ·have mixZ:=ukU (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,h0⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩
    ·rcases h.noGPay with l|⟨l,i0⟩|l
     ·exact w16 Axa 0 J u5 ez az v2 n l u6 v1 j ut h.cz t f0 m o
     ·exact q1 Afw 0 l j
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·exact q1 Afw 0 c0 j
      ·exact w16 Axa 1 J l u7 ez ezr u6 n k0 u9 un h.cz t f0 m u4 o
      ·rcases h.ucM with x|x|x|x|⟨x,p0⟩|x|x|x;exact q1 Afw 0 x j;exact q3 AfA 1 x k0;exact w16 Axa 2 J r0 ezr u3 erz n v2 u4 u9 un h.cz t f0 m x o;exact w16 Axc 0 J x erz u6 n v2 d u3 j ut h.cz t f0 m u7 o;exact w16 Axc 1 J x u9 erz n d u7 p0 ezr un h.cz t f0 m u3 o;exact w16 Axc 2 J x j u5 ezr t0 n erz u3 ut h.cz t f0 m u6 o;exact w16 Axc 3 J x u6 u9 n u3 erz u5 ezr un h.cz t f0 m u7 o;exact w16 Axc 4 J x u6 u7 erz u5 n u3 u9 d h.cz t f0 m ezr o
      ·rcases h.ufO c0 k0 with ⟨x,alignedPay⟩|⟨⟨x,p0⟩,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩|⟨x,alignedPay⟩;rcases alignedPay with y|y;exact w16 Axc 5 J u4 d u3 erz n ezr x u9 u5 h.cz t f0 m y o;exact w16 Axc 6 J y erz d ez n u5 u7 j ut h.cz t f0 m u3 o;rcases alignedPay with y|⟨y,a1⟩;exact w16 Axc 7 J u4 p0 u3 d n ezr erz u9 u5 h.cz t f0 m y o;exact w16 Axc 8 J u7 a1 d u3 n ezr erz j ut h.cz t f0 m ez o;exact w16 Axc 9 J r0 x u3 u4 n j erz ezr ut h.cz t f0 m d o;rcases alignedPay with y|y;exact w16 Aw8 0 J x d u3 erz n ezr u4 u9 u5 h.cz t f0 m y o;exact w16 Axc 10 J y erz u6 n u5 u7 u3 ezr ut h.cz t f0 m d o;exact w16 Axc 11 J x erz u7 u3 n j u6 ezr ut h.cz t f0 m d o
      ·exact w16 Axc 12 J r0 j ez ezr t0 n erz u5 ut h.cz t f0 m u3 o
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.neg hz with y|⟨y,a1⟩;rcases h.ufO c0 k0 with ⟨g0,alignedPay⟩|⟨⟨g0,g1⟩,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩|⟨g0,alignedPay⟩;rcases alignedPay with m0|m0;exact w16 Axc 13 J u4 v2 ut u3 n g0 d j erz h.cz t f0 m m0 o;exact w16 Aw8 1 J u7 m0 u5 d n u3 u6 j ut h.cz t f0 m erz o;rcases alignedPay with m0|⟨m0,u1⟩;exact w16 Axc 14 J g1 d u4 u3 n ezr erz u9 u5 h.cz t f0 m m0 o;exact w16 Aw8 2 J u1 u7 d u3 n ezr erz u9 u5 h.cz t f0 m u6 o;exact w16 Axc 15 J r0 g0 u3 ezr n erz d j ut h.cz t f0 m u6 o;rcases alignedPay with m0|m0;exact w16 Aw8 0 J g0 d u3 erz n ezr u4 u9 u5 h.cz t f0 m m0 o;exact w16 Axc 16 J m0 ezr u3 d n erz u7 j ut h.cz t f0 m u6 o;exact w16 Axc 17 J g0 ezr u3 d n erz u7 j ut h.cz t f0 m u6 o;rcases h.zero67 with g0|g0|g0|⟨g0,g1⟩|g0|g0|g0;exact q1 Afw 1 j g0;exact q3 AfA 1 g0 k0;exact w16 Axc 18 J u7 j u4 re ut n x g0 d y h.cz t f0 m o;exact w16 Axc 19 J re g1 u3 u7 n y u4 x ur ut h.cz t f0 m o;exact w16 Axc 20 J d g0 re y n av u4 x u9 un h.cz t f0 m o;exact w16 Axc 21 J g0 u3 u4 y n u7 re x ur ut h.cz t f0 m o;exact w16 Axc 22 J g0 u3 u4 y n u7 re x ur ut h.cz t f0 m o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 Axc 23 J r0 l ez av n u4 vr uv ut h.cz t f0 m p0 o
      ·rcases h.vCases with x|⟨x,p0,x0,y0,f1,m1⟩
       ·rcases h.ufO c0 k0 with ⟨y,alignedPay⟩|⟨⟨y,a1⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with g0|g0;exact w16 Axc 24 J u4 erz ut d n y v2 j u3 h.cz t f0 m g0 o;exact w16 Aw8 1 J u7 g0 u5 d n u3 u6 j ut h.cz t f0 m erz o;rcases alignedPay with g0|⟨g0,g1⟩;exact w16 Axc 25 J u4 a1 d u3 n ezr erz u9 u5 h.cz t f0 m g0 o;exact w16 Aw8 2 J g1 u7 d u3 n ezr erz u9 u5 h.cz t f0 m u6 o;exact w16 Axc 26 J r0 y u3 ezr n erz d j ut h.cz t f0 m u6 o;rcases alignedPay with g0|g0;exact w16 Axc 27 J y erz u3 d n ezr u4 u9 u5 h.cz t f0 m g0 o;exact w16 Axc 28 J g0 d re x n erz u7 j ut h.cz t f0 m u6 o;exact w16 Axc 29 J y d u6 ezr n erz u7 j ut h.cz t f0 m u3 o
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
        exact w16 Axc 30 J r0 l ez av n u4 vr uv ut h.cz t f0 m p0 o
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w16 Axc 31 J v8 u5 ezr ur n erz i0 av v2 h.cz t f0 m d o
   ·exact w16 Axe 0 J m v2 ez az v8 n erz u6 d ezr rb t f0 h0 o
  ·have mixZ:=uih (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·rcases h.fix with j|⟨j,j0,o0⟩;exact w15 Aw0 2 J rb v2 ez n erz u6 d j ut h.cz t f0 m o;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;exact w16 Axe 1 J v8 v2 d ur ezr n erz i0 u5 av h.cz t f0 m o
  ·have mixZ:=uiS (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact w16 Axe 2 J rb v2 ez az v8 n erz u6 d ezr h.cz t f0 m o
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,h0⟩|⟨s,m,h0⟩|⟨s,m⟩
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.fix with l|⟨l,i0,u0⟩;obtain c0|c0:=h.byR74 7;exact q6 Awm 0 kwz c0 u5 ez o;exact w15 Aw2 0 J l c0 j n h.b0 h.so u4 v1 ut h.cz t f0 h0 h.q.he.2 s;rcases h.cash67 with c0|⟨c0,k0⟩;exact q1 Afw 1 c0 l;rcases h.uCases with x|⟨x,p0,x0,y0,f1⟩;obtain y|y:=h.byR74 7;exact q6 Awm 1 kwz u5 ez y o;exact w15 Aw2 1 J l x y j n h.b0 h.so u4 v1 h.cz t f0 h0 h.q.he.2 s;obtain y|y:=h.byR74 7;exact q6 Awm 1 kwz u5 ez y o;exact w16 Axe 3 J h.q.he.2 k0 y u4 n f1 v1 av j h.cz t f0 h0 um o
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;exact w15 Aw2 2 J l ez ut u4 n h.b0 h.so v1 uv h.cz t f0 h0 j o;exact w15 Aw2 3 J uv ez u4 n kz i0 v1 j ut h.cz t f0 h0 o
   ·exact w15 Aw2 4 J m ez kwz n u4 uk v1 uv ut t f0 h0 kz o
   ·exact w15 Aw2 5 J ez kwz n u4 uk v1 uv ut h.cz t f0 m kz s
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have x:=h.q.hi
  have d:=h.q.hc
  have u1:=h.pay.pos
  have u3:=h.pay.floor
  have u5:=h.q.he.1
  have u6:=h.q.he.2
  have u7:=h.q.hv.2
  have u9:=h.q.hK
  have v0:=h.q.hv.1
  have v1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a9,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,m⟩:=ust mix o
   rcases h.cash67 with j|⟨j,j0⟩;rcases hf with l|l;obtain c0|c0:=h.byR74 63;obtain y|y:=step53 p 2509;obtain t|t:=ubV hb0 (by decide) (-49);exact q8 AfM 4 u3 u6 u9 h.q.ha v0 c0 u7 y t;exact w17 Axg 0 J u9 l v0 u3 c0 d av u7 t j ut h.cz n f0 m hg;obtain t|t:=step53 w (-646);obtain g0|g0:=ubV hb0 (by decide) (-49);exact w16 Axe 4 J lf ie u7 ut c0 d l hg j uk h.cz n f0 m g0;exact w16 Axe 5 J c0 l ie lf ut u7 d g0 hg t j h.cz n f0 m;obtain g0|g0:=ubV hb0 (by decide) (-49);exact q6 AfG 22 u6 v0 c0 t u9 u7 g0;exact w16 Axe 6 J u9 l u6 g0 c0 d u7 hg j ut h.cz n f0 m y;rcases h.bucket hg with y|⟨y,p0⟩|⟨y,p0⟩|⟨y,p0⟩;obtain t|t:=ubV hb0 (by decide) (-49);exact w16 Axe 7 J cm c0 u6 j ie y lf x uk ut h.cz n f0 m t;exact w17 Axg 1 J av cm uv y ie u6 u3 x t uk ut h.cz n f0 m c0;exact w17 Axg 2 J u9 y p0 x u3 l ie av u7 lf j ut h.cz n f0 m;exact w17 Axg 3 J x p0 uv u6 ie l u3 av lf uk j h.cz n f0 m y;exact w17 Axg 4 J x uv u6 ie p0 l u3 av lf uk j h.cz n f0 m y;exact w17 Axg 5 J o l ie h.so x d h.b0 u5 av u1 v1 un h.cz n f0 m hg;rcases hf with l|l;exact w17 Axg 6 J ie l j0 h.so u6 d h.b0 av u1 x u9 h.cz n f0 m uk hg;exact w17 Axg 7 J ie l u5 o h.so j d h.b0 av u1 x un h.cz n f0 m hg
  ·obtain ⟨s,m,h0⟩:=uip mix o (by decide)
   rcases hf with j|j;exact w16 Axe 8 J h.so o x d h.b0 ie j u1 uv ut h.cz n f0 h0 u5 hg;obtain l|l:=step53 r 70;exact w17 Axg 8 J v0 o ie h.so h.q.ha d h.b0 av j u1 v1 l h.cz n f0 h0 hg;rcases h.uCases with c0|⟨c0,k0,t0,r0,j1⟩;rcases h.vCases with y|⟨y,p0,x0,y0,f1,m1⟩;rcases h.bucket hg with t|⟨t,a1⟩|⟨t,a1⟩|⟨t,a1⟩;exact w16 Axe 9 J cm o y x ie l t h.b0 h.so u1 c0 ut h.cz n f0 h0;exact w17 Axg 9 J av o a1 x j ie h.b0 h.so u5 u1 v1 un h.cz n f0 h0 t;exact w17 Axg 10 J a1 u5 h.so h.q.ha j o h.b0 ie x u1 av ut h.cz n f0 h0 t;exact w17 Axg 11 J o u5 h.so h.q.ha a1 j h.b0 ie x u1 av ut h.cz n f0 h0 t;exact w17 Axg 12 J hg o y x h.so d h.b0 p0 j u1 c0 ut h.cz n f0 h0 ie;exact w17 Axg 13 J hg o u5 t0 k0 h.so d h.b0 uv j u1 x h.cz n f0 h0 v0
  ·rcases usu mix o hp (by decide) with ⟨s,m,h0⟩|⟨s,m⟩;rcases hf with j|j;exact w16 Axe 10 J u1 h.so j ie x d h.b0 hg uv ut h.cz m s0 h0 u5 o;exact w17 Axg 14 J u1 h.so j ie u5 x d h.b0 av hg v1 un h.cz m s0 h0 s;exact w17 Axg 15 J hw u3 ie a9 gr av cm x uv ut h.cz n s0 m d s
  ·obtain ⟨s,m⟩:=uoU mix o (by decide) (by decide)
   exact w17 Axg 16 J hw u3 ie av a9 gr ut cm uv x h.cz n s0 m d o
  ·obtain ⟨s,m⟩:=uoU mix o (by decide) (by decide)
   exact w17 Axg 17 J hw u3 ie av a9 gr uv cm x ut h.cz n f0 m d o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have o:=h.q.he.1
  have u0:=h.q.hc
  have u3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;exact w18 Axk 0 J hk o h.so u3 j u0 h.b0 ie m n av ut h.cz s wax1 a0 lmu hg;exact w17 Axg 18 J h.so hk m j u0 h.b0 ie n uv ut h.cz s wax1 a0 lmu o hg
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;exact w18 Axk 1 J hk o h.so u3 j u0 h.b0 ie m n av ut h.cz wax3 s hg n0 wax1;exact w17 Axg 19 J h.so hk m j u0 h.b0 ie n uv ut h.cz wax3 s hg n0 o wax1
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·exact w18 Axk 2 J hk o h.so u3 s u0 h.b0 ie m n av ut h.cz hg j n0 lmu wax3
    ·have l:=j
     obtain x|x:=step53 k 10
     ·exact w17 Axg 20 J hk ie h.so wax0 u0 h.b0 lmu x n uv ut h.cz hg j n0 h.q.hv.1 wax3
     ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
      ·rcases h.fix with d|⟨d,a1,l1⟩;exact w17 Axg 21 J x hk o d0 wax0 u0 m n d ut h.cz hg j n0 lmu wax3;rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 d g0;obtain m0|m0:=h.byT74 0;exact w18 Axk 3 J l1 hk o d wax0 u0 uv m lmu m0 av h.cz cm j n0 x wax3;exact w17 Axg 22 J hk d0 m0 ie wax0 u0 x m n h.cz hg j n0 lmu um wax3
      ·have vr:=hv d0
       obtain d|d:=h.byR74 15;exact q6 Awm 6 h.q.he.2 wax0 d0 d hg h.q.hv.2 l;exact w16 Axe 11 J h.so hk g0x0 h.b0 m ie n uv ut h.cz cm n0 wax1 d d0 wax3
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact w16 Axe 12 J hk re ue ie g0x0 h.q.hs h.so m n h.b0 ut h.cz cm wax0 wax2 h0
  ·obtain ⟨R,ai,a7,xmu2,ab,a8,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=a8 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain s|s:=ai;rcases nu with j|j;exact w19 Axm 0 J hk o h.so u3 s m h.b0 ie cm n av ut h.cz y h.q.hr y2 a7 j g0x0;exact w19 Axm 1 J cm hk j o s h.so h.b0 h.pay.pole.1 ie h.q.hr u3 h.cz y m n a7 y2 av g0x0;rcases nu with j|j;exact w19 Axm 2 J cm hk m s o j h.so h.b0 h.q.hr ie h.pay.pole.1 u3 h.cz n y2 lmu y av g0x0;rcases uca ab with l|⟨l,i0⟩;exact w18 Axk 4 J h.so hk m s ie h.b0 cm n uv ut h.cz y y2 l a7 j o g0x0;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q1 Awe 0 x g0x0;exact w18 Axk 5 J h.so l m y2 hk h.b0 h.q.hs ie n ur ut h.cz i0 k0 rv y j g0x0;exact w18 Axk 6 J h.so l m k0 y2 h.b0 h.q.hs ie n ur ut h.cz i0 hk rv y j x;exact w18 Axk 7 J h.so l m k0 y2 h.b0 h.q.hs ie n ur ut h.cz i0 hk rv y j cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u2:=h.q.hi
  have u3:=h.q.hv.1
  have u5:=h.q.he.1
  have u8:=h.q.hL
  have u9:=h.q.hv.2
  have v1:=h.pay.floor
  have v2:=h.pay.pos
  have v3:=h.q.he.2
  have v5:=h.q.ha
  have v6:=h.q.hc
  have v7:=high.w2
  have v8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw m h.b0 u9 u3 h.so v5 wax0 hg
   ·exact q8 AfK 14 u3 v5 u9 wax0 h.b0 hw h.so m hg
   ·obtain ⟨s,a0,t⟩:=mixCell
    exact w17 Axg 23 J hw u3 ut av ie h.so v6 h.b0 v5 hg m v2 h.cz wax1 wax2 t wax0
   ·obtain ⟨s,a0⟩:=mixCell
    exact w17 Axg 24 J ie m h.so u5 u2 v6 h.b0 av hg v2 v8 un h.cz u8 wax1 a0 wax0
   ·obtain ⟨s,a0,t,n0⟩:=mixCell
    exact w17 Axg 25 J ie m h.b0 h.so u5 u2 v6 av v2 n0 v8 un h.cz wax1 wax3 hg wax0
   ·obtain ⟨s,a0,t⟩:=mixCell
    obtain j|j:=h.byR74 22;obtain l|l:=step53 r 44;exact q8 AfK 15 u9 u3 h.so l v5 m h.b0 hg wax0;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;exact w17 Axg 26 J l m v2 v5 la v6 h.b0 n j hg av ut h.cz u8 wax2 t wax0;exact q6 Awm 2 v3 m k0 r0 hg j wax0;rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;exact w16 Axe 13 J j ie g0x0 cm h.b0 v2 l u2 u5 ut h.cz u8 wax2 t h.so wax0;obtain n|n:=step53 r 46;exact q9 Aws 0 h.b0 m h.so u0 ie n j u3 hg wax0;exact w16 Axe 14 J n v2 i0 h.so u5 g0x0 uv cm u2 h.b0 l h.cz u8 wax2 t wax0
   ·obtain ⟨s,a0,t,_⟩:=mixCell
    rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩
    ·rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j l;obtain n|n:=h.byR74 21;obtain o|o:=h.byT74 23;obtain x|x:=step53 r 42;exact q6 AfG 14 ie hg v5 u3 lm x u9;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=h.byT74 22;exact w17 Axi 0 J v0 cm d x lm g0x0 u2 i0 m n m0 h.cz wax1 wax2 t wax0;obtain w0|w0:=step53 k 53;exact w17 Axi 1 J w0 o cm n m lm g0x0 d i0 m0 h.cz wax1 wax2 t x wax0;exact w17 Axi 2 J w0 o v3 m u2 v6 av i0 hg un h.cz wax1 wax2 t n wax0;exact q6 AfG 15 u9 hg n lm u3 o1 v3;exact q1 Afw 0 j r1;obtain x|x:=step53 r 42;exact q6 AfG 16 u3 v5 x hg lm u9 ie;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;rcases h.uCases with m0|⟨m0,u1,o1,z1,a2⟩;obtain v0|v0:=step53 p 30;obtain w0|w0:=step53 i 0;exact q8 Awq 1 m w0 v0 lm g0x0 x n v1 wax0;obtain d1|d1:=step53 T 99;obtain e1|e1:=step53 k 52;exact q8 Awq 2 e1 ie m lm g0x0 u3 u9 wax0;exact q10 Awu 0 v3 d1 e1 w0 g0x0 i0 m v0 un n wax0;obtain e1|e1:=step53 k 52;exact q8 AfK 16 u9 ie lm g0x0 u3 e1 m wax0;exact w17 Axi 3 J w0 cm ie m e1 d g0x0 wax0 i0 v1 x h.cz wax1 wax2 t m0;obtain w0|w0:=step53 i 0;exact w17 Axi 4 J cm o x m w0 d g0x0 m0 n v1 lm h.cz wax1 wax2 t wax0;exact w17 Axi 5 J v0 o ie w0 g0x0 u9 lm x m m0 h.cz wax1 wax2 t cm wax0;exact q6 AfG 17 o1 hg v3 lm u9 n u3;exact q2 Afy 16 r1 o un;rcases h.uCases with o|⟨o,p0,x0,y0,f1⟩;obtain x|x:=step53 k 53;exact w17 Axi 6 J u3 cm v1 m g0x0 n i0 ie x o h.cz wax1 wax2 t lm wax0;rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩;obtain m0|m0:=ubS (ubj a) (by decide) 0;exact w18 Axk 8 J v1 u2 m0 u5 ay m g0x0 ie i0 wax0 o h.cz wax1 wax2 t n cm;obtain v0|v0:=step53 T 91;exact w18 Axk 9 J v0 u2 wax0 ya m g0x0 d i0 m0 x o h.cz wax1 wax2 t u5 cm;exact w17 Axi 7 J x v0 n u2 o m g0x0 u5 v1 d h.cz wax1 wax2 t cm wax0;exact q1 Afw 1 r1 j;obtain x|x:=step53 k 53;obtain d|d:=ubS (ubj a) (by decide) 1;exact q9 Aws 1 u3 n lm m g0x0 ay d x ie wax0;obtain m0|m0:=step53 r 44;exact q7 Awo 1 u3 ie d lm ya m0 n hg;exact w17 Axi 8 J u3 cm high.w5 m g0x0 v1 i0 ie x um h.cz wax1 wax2 t m0 wax0;obtain d|d:=step53 r 44;exact q5 Awk 0 wax0 x0 m d x hg;obtain m0|m0:=h.byR74 22;exact w17 Axi 9 J v1 u2 wax0 cm g0x0 uv i0 m0 x o h.cz wax1 wax2 t d m;exact w17 Axi 10 J v1 u2 wax0 u5 m m0 uv i0 x g0x0 o h.cz wax1 wax2 t cm
    ·obtain l|l:=h.byR74 21;obtain n|n:=step53 r 42;exact q7 AfI 1 u3 u9 j0 n lm hg m v5;rcases h.vCases with o|⟨o,p0,x0,y0,f1,m1⟩;exact w17 Axi 11 J l0 m n o0 ie cm g0x0 o j ut h.cz wax1 wax2 t l wax0;exact q7 AfI 2 m o l v7 hg u9 p0 v3;rcases h.vCases with n|⟨n,k0,t0,r0,j1,n1⟩;rcases h.ueM high with ⟨o,p0⟩|o|⟨o,p0,x0,y0⟩|⟨o,p0,x0,y0⟩;exact q1 Afw 0 o j;exact w17 Axi 12 J l0 u5 u2 l g0x0 cm m ie j ut h.cz wax1 wax2 t o wax0;obtain x|x:=ubS (ubj a) (by decide) 0;exact q2 Awg 0 p0 x ay;obtain d|d:=step53 p 189;exact w17 Axi 13 J y0 j0 n d ie g0x0 cm l j ut h.cz wax1 wax2 t m wax0;exact w17 Axi 14 J j0 m n u5 v6 p0 d u2 j ut h.cz wax1 wax2 t cm wax0;exact w17 Axi 15 J y0 cm j0 m l g0x0 n x0 j ut h.cz wax1 wax2 t u2 wax0;exact w17 Axi 16 J l0 m n l g0x0 u2 cm ie uv ut h.cz wax1 wax2 t k0 wax0
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain n|n:=step53 k 53;exact q8 Awq 0 lm n g0x0 v3 j0 l m wax0;exact w17 Axi 17 J l0 hg o0 v3 u2 v6 n l j ut h.cz wax1 wax2 t m wax0;exact q6 AfG 13 u2 l o0 v3 v7 i0
    ·exact w17 Axi 18 J l0 lm u3 m j0 g0x0 cm ie u5 j ut h.cz wax1 wax2 t wax0
    ·exact w17 Axi 19 J l0 cm u5 j0 ie m g0x0 u3 lm j ut h.cz wax1 wax2 t wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;exact w17 Axi 20 J j0 av u5 v7 ie g0x0 lm cm m v1 u2 h.cz u8 y7 a0 wax0;exact w17 Axi 21 J l0 m u2 j0 u5 g0x0 cm u3 j ut h.cz u8 y7 a0 v7 wax0;exact w17 Axi 22 J l0 u2 cm high.w5 v7 g0x0 ie j lm ut h.cz u8 y7 a0 m wax0;exact w17 Axi 23 J l0 u3 cm m j0 g0x0 u5 lm j ut h.cz u8 y7 a0 ie wax0;exact w17 Axi 24 J l0 u5 cm j0 m g0x0 u3 lm j ut h.cz u8 y7 a0 ie wax0
    ·obtain ⟨s,a0⟩:=mixCell
     exact w17 Axi 25 J ge8 v1 ie lm u3 m g0x0 u5 cm v7 av ut h.cz u8 wax1 a0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact w17 Axi 26 J av m u5 g0x1 u2 lm h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact w17 Axi 27 J av g0x1 u5 u2 lm m h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact w17 Axi 28 J av m u5 u2 g0x1 lm h.b0 ie h.so v2 v8 un h.cz u8 y y2 g0x0
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kNX:MixRules62 .aux 64 ⟨180480,90240,-137088,66416,47248,-113664,-23824,0,9187,137088,0,11712,-41232,6650,3186,4851,0⟩ 929:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have u1:=h.q.hi
  have u2:=h.q.hX
  have u5:=h.q.he.2
  have u6:=h.q.hv.1
  have u7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩|⟨o,f0⟩
  ·have mixZ:=uo5 (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n,n0⟩|⟨s,m,n,n0,i1⟩;exact q14 Awy 0 J o re erz ezr t h.bi u7 u6 h.cz f0 s0 n0;exact q14 Awy 1 J o re erz ezr t h.bi u7 u6 f0 s0 i1 n0
  ·have mixZ:=ukU (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩|⟨s,m,n⟩;exact q14 Awy 2 J u6 u7 t h.bi erz ezr re h.cz x u2 m o;exact q14 Awy 3 J m u6 u7 t h.bi erz ezr re x u2 n o
  ·have mixZ:=uih (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact q14 Awy 4 J u6 u7 ezr t h.bi erz re h.cz x u2 m o
  ·have mixZ:=uiS (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m⟩
   ·exact q14 Awy 5 J u6 u7 ezr t h.bi erz re h.cz x u2 m o
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨s,m,n⟩|⟨s,m,n⟩|⟨s,m⟩
   ·obtain j|j:=h.byR74 7
    ·exact q6 Awm 0 kwz j u6 ez o
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·obtain d0|d0:=h.byT74 0;exact q2 Afy 2 c0 l d0;obtain y|y:=step53 k 0;exact q14 Awy 6 J h.so j y t h.bi d0 ez u6 h.cz x m n s;exact q14 Awy 7 J kz j u1 t h.bi y d0 ez h.cz x m n o
      ·obtain d0|d0:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·obtain d|d:=step53 r 16;exact q14 Awy 8 J y ut j h.q.hK t h.bi h.so u1 d h.cz x m n;exact q16 AwC 0 J ay u5 d k0 t h.bi y u1 ut h.cz x m n d0 s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         exact q14 Awy 9 J ut ez j u1 t h.bi kz y h.cz x m n o
       ·obtain y|y:=step53 k 0
        ·obtain d|d:=step53 r 16;exact q14 Awy 10 J h.so j d t kz h.bi u1 ut h.cz x m n o;exact q14 Awy 11 J h.so ez d t h.b0 y ut h.cz x m n u6 s
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·exact q14 Awy 12 J ez j u1 t h.bi y d ut h.cz x m n o
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact q2 Awg 1 d0 g1 ya
      ·exact q15 AwA 0 J u1 h.so ez k0 t h.bi t0 u5 ut h.cz x m n o
      ·exact q15 AwA 2 J h.so ez k0 t h.bi t0 u5 ut h.cz x m n u1 o
      ·exact q15 AwA 0 J u1 h.so ez k0 t h.bi t0 u5 ut h.cz x m n o
      ·exact q15 AwA 3 J u5 h.so k0 t t0 u1 h.bi ut h.cz x m n ez o
      ·exact q15 AwA 4 J u1 h.so t0 k0 t h.bi ez ut h.cz x m n u5 o
     ·exact q14 Awy 13 J u5 j i0 t h.bi z0 uv h.cz x m n l o
   ·obtain j|j:=h.byR74 7
    ·exact q6 Awm 0 kwz j u6 ez o
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩
     ·rcases h.ucJ with ⟨c0,k0⟩|⟨c0,k0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩|⟨c0,k0,t0,r0⟩
      ·obtain d0|d0:=h.byT74 0;exact q2 Afy 4 l d0 c0;obtain y|y:=step53 k 0;exact q14 Awy 14 J m h.so j y t h.bi d0 ez u6 x u2 n s;exact q14 Awy 15 J m j u1 t h.bi y d0 ez kz x u2 n o
      ·obtain d0|d0:=ubS (ubj a) (by decide) 0
       ·rcases h.vCases with y|⟨y,a1,l1,t1,p1,b2⟩
        ·obtain d|d:=step53 r 16;exact q14 Awy 16 J m y ut j h.q.hK t h.bi h.so u1 d x u2 n;exact q16 AwC 1 J m u5 d k0 t h.bi y u1 ut ay x u2 n d0 s
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
         exact q14 Awy 17 J m ez j u1 t h.bi kz y ut x u2 n o
       ·obtain y|y:=step53 k 0
        ·obtain d|d:=step53 r 16;exact q14 Awy 18 J m h.so j d t kz h.bi u1 ut x u2 n o;exact q14 Awy 19 J m h.so ez d t h.b0 y ut x u2 n u6 s
        ·rcases h.vCases with d|⟨d,g1,w1,x1,r1,y1⟩
         ·exact q14 Awy 20 J m j u1 t h.bi y d ut ez x u2 n o
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
          exact q2 Afy 21 g1 d0 ya
      ·exact q15 AwA 1 J m h.so ez k0 t h.bi t0 u5 ut u1 x u2 n o
      ·exact q15 AwA 5 J m h.so ez k0 t h.bi t0 u5 ut x u2 n u1 o
      ·exact q15 AwA 1 J m h.so ez k0 t h.bi t0 u5 ut u1 x u2 n o
      ·exact q15 AwA 6 J m h.so k0 t t0 u1 h.bi ut u5 x u2 n ez o
      ·exact q15 AwA 7 J m h.so t0 k0 t h.bi ez ut u1 x u2 n u5 o
     ·exact q14 Awy 21 J m u5 j i0 t h.bi z0 uv x u2 n l o
   ·exact q14 Awy 22 J u5 ez kwz t h.bi u6 kz ut h.cz x u2 m s
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,ai,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·obtain ⟨s,l⟩:=ust mix o
   rcases hf with j|j;exact q15 AwA 8 J m j ie h.q.hK h.so h.q.hc h.bi h.q.hv.2 ut h.cz n t l hg;exact q16 AwC 2 J o j y h.so h.q.ha h.q.hc h.bi m h.q.hv.1 ut h.cz n t l hg
  ·obtain ⟨s,l,x⟩:=uip mix o (by decide)
   rcases h.far1 hg more o with j|j;exact q15 AwA 9 J h.so o m ai gr h.bi ie h.q.hc ut h.cz n j x y;exact q15 AwA 10 J h.so o m gr ie h.bi cm y ut h.cz n t x j
  ·rcases usu mix o hp (by decide) with ⟨s,l,x⟩|⟨s,l⟩;exact q15 AwA 11 J h.so ie ai gr h.bi y m h.q.hc ut h.cz l t x o;exact q15 AwA 12 J hw ef ie h.q.he.2 gr h.bi cm m ut h.cz n t l s
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   exact q15 AwA 13 J hw ef ie h.q.he.2 gr h.bi ut cm m h.cz n t l o
  ·obtain ⟨s,l⟩:=uoU mix o (by decide) (by decide)
   exact q15 AwA 14 J hw ef ie h.q.he.2 gr h.bi cm m ut h.cz n t l o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.1
  have n:=h.q.hi
  have o:=h.q.he.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨s,a0⟩:=mixCell
    rcases nu with j|j;exact q17 AwG 7 J hk o h.so h.q.ha j u0 h.bi n m ut h.cz xmu hX a0 lmu hg;exact q16 AwC 3 J h.so hk j u0 h.bi ie m ut h.cz s hX a0 lmu hg
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j;exact q17 AwG 8 J hk o h.so h.q.ha j u0 h.bi n m ut h.cz s hg n0 xmu wax1;exact q16 AwC 4 J h.so hk j u0 h.bi ie m ut h.cz s hg n0 xmu wax1
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    rcases nu with j|j
    ·exact q17 AwG 9 J hk o h.so h.q.ha wax2 u0 h.bi n m ut h.cz hg j n0 xmu lmu
    ·have l:=j
     rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
     ·obtain d0|d0:=step53 k 9
      ·exact q8 Awq 3 h.q.hv.2 hk h.so wax0 d0 hg h.b0 l m
      ·obtain d|d:=h.byR74 15
       ·exact q16 AwC 5 J d0 hk h.q.he.2 lmu wax0 u0 h.bi d ut h.cz hg j n0 xmu h.q.hv.2
       ·obtain g0|g0:=step53 k 10
        ·exact q15 AwA 15 J hk wax2 h.so cm g0x0 h.b0 d g0 ut h.cz ie n0 wax1 m
        ·rcases h.vCases with m0|⟨m0,u1,o1,z1,a2,d2⟩
         ·exact q16 AwC 6 J g0 hk o m0 wax0 u0 h.bi n ut h.cz hg j n0 xmu lmu
         ·have vr:=hv m0
          exact q15 AwA 16 J h.so hk m0 wax2 g0x0 h.bi n ie ut h.cz cm n0 wax1 d
     ·obtain d0|d0:=step53 k 10;obtain d|d:=h.byR74 15;rcases h.cash67 with g0|⟨g0,g1⟩;exact q1 Afw 0 k0 g0;obtain m0|m0:=step53 k 9;exact q8 Awq 4 hk wax0 h.b0 m h.q.hv.2 m0 hg h.so l;exact q16 AwC 7 J hk h.q.he.2 d h.bi wax0 u0 lmu m0 uv ut h.cz hg j n0 xmu x;exact q15 AwA 17 J m hk wax2 h.so k0 cm g0x0 h.b0 d0 wax1 d h.cz ie n0 um;exact q16 AwC 8 J d0 hk o k0 wax0 u0 h.bi uv n h.cz hg j n0 xmu lmu x
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact q15 AwA 18 J h.bi h.q.hr re h.q.hK ie g0x0 h.so n ut h.cz wax1 cm wax0 h0
  ·obtain ⟨R,aj,a8,a7,ab,a9,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=a9 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain s|s:=aj;exact q17 AwG 10 J hk o h.so h.q.ha s m h.bi n cm ut h.cz a7 hX y2 a8 g0x0;rcases uca ab with j|⟨j,j0⟩;exact q16 AwC 9 J h.so hk s ie h.bi cm m ut h.cz a7 y2 j a8 g0x0;rcases nu with l|l;exact q18 AwM 3 J j o y2 h.q.ha l m h.bi n cm ut h.cz j0 h.so xmu lmu hk g0x0;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q1 Awe 0 x g0x0;exact q16 AwC 10 J h.so j n y2 hk h.bi o m ut h.cz j0 k0 rv a7 g0x0;exact q16 AwC 11 J h.so j n k0 y2 h.bi o m ut h.cz j0 hk rv a7 x;exact q16 AwC 12 J h.so j n k0 y2 h.bi o m ut h.cz j0 hk rv a7 cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have x:=h.q.hX
  have d:=h.q.hv.1
  have u3:=h.q.hi
  have u6:=h.q.hL
  have u7:=h.q.he.1
  have u8:=h.q.ha
  have v0:=h.q.hv.2
  have v1:=h.q.hc
  have v2:=h.q.he.2
  have v3:=h.q.hp
  have v4:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 13 hw n h.b0 v0 d h.so u8 wax0 hg
   ·exact q8 AfK 14 d u8 v0 wax0 h.b0 hw h.so n hg
   ·obtain ⟨s,a0,h0⟩:=mixCell
    exact q16 AwC 13 J hw d ut la h.so v1 ie u8 hg n h.cz wax1 x h0 wax0
   ·obtain ⟨s,a0⟩:=mixCell
    obtain j|j:=step53 r 57;exact q16 AwC 14 J ie n d u8 h.so v1 v2 j hg ut h.cz u6 x a0 wax0;rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;obtain m|m:=step53 k 35;obtain t|t:=step53 e 0;exact q7 Awo 0 h.so m j h.b0 t d ie wax0;obtain o|o:=ubS v3 (by decide) 28;exact q2 Awg 2 o v2 j;exact q15 AwA 19 J o cm m g0x0 h.bi t h.so d ut h.cz u6 x a0 wax0;rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;exact q15 AwA 20 J cm j u3 g0x0 h.bi m t wax0 ut h.cz u6 x a0 ie;exact q16 AwC 15 J t h.so hg u3 v1 h.bi p0 wax0 n ut h.cz u6 x a0 ie;exact q16 AwC 16 J h.so i0 u7 u3 v1 h.bi wax0 u0 hg n d h.cz u6 x a0 uv
   ·obtain ⟨s,a0,h0,n0⟩:=mixCell
    exact q16 AwC 17 J d n h.bi h.so u7 u3 v1 av n0 h.pay.pole.1 un h.cz wax1 wax2 hg wax0
   ·obtain ⟨s,a0,h0⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 22;obtain l|l:=step53 r 44;exact q8 AfK 15 v0 d h.so l u8 n h.b0 hg wax0;exact q16 AwC 18 J la n l j v1 ut hg d h.cz u6 wax1 h0 wax0;exact q15 AwA 21 J j ie g0x0 cm h.bi u3 u7 ut h.cz u6 wax1 h0 h.so wax0
   ·obtain ⟨s,a0,h0,_⟩:=mixCell
    rcases h.ubv high with ⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0,c1⟩|⟨j,j0,o0,l0,c1⟩;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=h.byT74 0;obtain t|t:=step53 k 53;rcases h.cash67 with o|⟨o,a1⟩;exact q1 Afw 0 j o;obtain g0|g0:=step53 e 0;exact q8 Awq 5 d g0 n g0x0 ie t lm wax0;obtain m0|m0:=ubS v3 (by decide) 21;exact q8 Awq 6 hg m0 v0 av d lm j m v2;exact q15 AwA 22 J cm high.w5 m0 g0x0 h.bi g0 j um h.cz wax1 x h0 l wax0;exact q16 AwC 19 J m av j n g0x0 u7 uv t u3 cm h.cz wax1 x h0 h.bi wax0;rcases h.cash67 with t|⟨t,p0⟩;exact q1 Afw 1 t j;obtain o|o:=ubS v3 (by decide) 21;obtain g0|g0:=step53 r 42;exact q6 Awm 7 ie u8 hg d lm v0 g0;exact q16 AwC 20 J n cm l g0 lm g0x0 h.bi m o h.cz wax1 x h0 wax0;obtain g0|g0:=step53 k 53;exact q16 AwC 21 J cm ie m n g0x0 h.bi o g0 l h.cz wax1 x h0 lm wax0;exact q15 AwA 23 J u7 u3 wax0 g0x0 h.bi l m g0 h.cz wax1 x h0 o cm;exact q1 Afw 0 j z0;obtain l|l:=ubS v3 (by decide) 21;obtain m|m:=step53 r 42;exact q7 AfI 1 d v0 j0 m lm hg n u8;rcases h.vCases with t|⟨t,p0,x0,y0,f1,m1⟩;exact q16 AwC 22 J n m o0 cm g0x0 h.bi t ut h.cz wax1 x h0 l wax0;exact q7 AfI 2 n t l v4 hg v0 p0 v2;rcases h.vCases with m|⟨m,k0,t0,r0,j1,n1⟩;exact q16 AwC 23 J j0 m u7 l g0x0 h.bi cm n ut h.cz wax1 x h0 u3 wax0;exact q16 AwC 24 J n m l g0x0 h.bi u3 cm ie ut h.cz wax1 x h0 k0 wax0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=step53 k 53;exact q8 Awq 0 lm m g0x0 v2 j0 l n wax0;exact q16 AwC 25 J u8 o0 v2 u3 v1 h.bi m l ut h.cz wax1 x h0 n wax0;exact q6 AfG 13 u3 l o0 v2 v4 i0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=ubS (ubj a) (by decide) 0;exact q8 Awq 7 lm d n ay j0 ie m;obtain t|t:=step53 k 53;obtain o|o:=ubS v3 (by decide) 21;exact q7 Awo 2 lm d ya v0 hg m o v2;obtain g0|g0:=ubS (ubj a) (by decide) 1;exact q9 Aws 2 ie lm o n t g0x0 g0 d ay wax0;obtain m0|m0:=step53 r 44;exact q7 Awo 3 ie lm m0 d hg g0 o ya;exact q15 AwA 24 J ie t cm m0 g0x0 h.bi high.w5 ut h.cz wax1 x h0 l wax0;exact q16 AwC 26 J u7 t j0 u3 v1 h.bi l hg ut h.cz wax1 x h0 wax0 n;exact q6 Awm 3 l v4 ie j0 i0;rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩;obtain m|m:=ubS (ubj a) (by decide) 0;exact q8 Awq 8 j0 ie n d lm ay m;obtain t|t:=step53 k 53;obtain o|o:=ubS v3 (by decide) 21;exact q7 Awo 4 hg o v0 v2 lm m ya d;obtain g0|g0:=ubS (ubj a) (by decide) 1;exact q9 Aws 3 n d g0 t g0x0 ie o ay lm wax0;obtain m0|m0:=step53 r 44;exact q7 Awo 5 lm hg d o g0 m0 ya ie;exact q15 AwA 25 J m0 high.w5 l cm g0x0 h.bi t ut h.cz wax1 x h0 ie wax0;exact q16 AwC 27 J n t ie l wax0 v1 h.bi j0 ut h.cz wax1 x h0 u3 hg;exact q6 Awm 4 j0 ie l v4 i0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨s,a0⟩:=mixCell
     exact q16 AwC 28 J u3 lm n ie g0x0 h.bi u7 cm v4 ut h.cz u6 x a0 wax0
    ·obtain ⟨s,a0⟩:=mixCell
     exact q16 AwC 29 J ge8 n lm u3 ie g0x0 h.bi u7 cm v4 ut h.cz u6 x a0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q16 AwC 30 J u3 n u7 g0x1 u8 lm h.bi ie h.so ut h.cz u6 x y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q16 AwC 31 J u3 g0x1 u7 u8 lm n h.bi ie h.so ut h.cz u6 x y2 g0x0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q16 AwE 0 J u3 n u7 u8 g0x1 lm h.bi ie h.so ut h.cz u6 x y2 g0x0
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem kNY:Rules53 .p 64 ⟨7284744809,3000,-13145795054,2862786722,3876555665,-6739341987,-2124628569,169855725,230870481,120,52013241,200,-1620938111,19207723139,44860150,66241922,220116717⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hr
  have u1:=h.pay.pos
  have u2:=h.q.hv.2
  have u4:=h.pay.pole.1
  have u9:=h.q.he.1
  have v2:=h.limit
  have v5:=h.q.he.2
  have v6:=h.q.hi
  have v7:=hz.hw
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨o,f0,s0,b1⟩|⟨o,f0,s0,b1,c2⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩
  ·rcases h.ucJ with ⟨s,a0⟩|⟨s,a0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩|⟨s,a0,h0,n0⟩
   ·obtain j|j:=h.byT74 0
    ·exact q17 AwG 11 J m y h.bi h.so h.cz u1 av ay ez ezr az o f0 s0 b1 s j
    ·obtain l|l:=step53 r 0
     ·obtain x|x:=step53 k (-1);exact q17 AwG 12 J m u9 y d h.so h.cz u1 yn ez ezr o f0 s0 b1 j x;exact q17 AwG 13 J m v6 h.bi h.cz u1 re un yn ezr o f0 s0 b1 j l x
     ·rcases h.uCases with x|⟨x,k0,t0,r0,j1⟩
      ·rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩
       ·obtain e0|e0:=step53 e 0;exact q17 AwG 14 J m u2 h.bi h.so h.cz u1 yn o f0 s0 b1 j l x d0 e0;exact q17 AwG 15 J m y h.bi h.cz u1 yn ez erz o f0 s0 b1 j l x e0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0
        exact q1 Afw 0 s f1
      ·exact q17 AwG 16 J m y h.bi h.so h.cz u1 ay ez ezr az o f0 s0 b1 j x t0
   ·obtain j|j:=step53 r 0
    ·obtain l|l:=step53 k (-1);exact q17 AwG 17 J m u9 y d h.so h.cz u1 ut ay ez o f0 s0 b1 s a0 l;exact q17 AwG 18 J m v6 h.bi h.cz u1 u4 re un yn ezr o f0 s0 b1 j l
    ·rcases h.vCases with l|⟨l,i0,u0,q0,z0,k1⟩
     ·obtain x|x:=ubS (ubj a) (by decide) 0;exact q17 AwG 19 J m v5 h.bi h.cz u1 ut ay erz o f0 s0 b1 s a0 j l x;obtain d0|d0:=step53 e 0;exact q17 AwG 20 J m u2 h.bi h.so h.cz u1 ut o f0 s0 b1 s j l x d0;exact q17 AwG 21 J m y h.bi h.cz u1 ut ez erz o f0 s0 b1 s j x d0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      exact q17 AwG 22 J m v6 h.bi h.cz u1 u4 yn o f0 s0 b1 a0 l i0 k1 ve vr
   ·exact q17 AwG 23 J m h.bi h.so h.cz u1 ut yn ez erz kz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 2 J m u2 h.bi h.so h.cz u1 ut yn ez erz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 2 J m u2 h.bi h.so h.cz u1 ut yn ez erz o f0 s0 b1 s a0 h0
   ·exact q17 AwG 24 J m h.bi h.so h.cz u1 ut ay ez erz o f0 s0 b1 s a0 h0 n0
   ·exact q17 AwG 25 J m y h.bi h.so h.cz ut ay ez erz o f0 s0 b1 s a0 h0 n0
  ·exact q17 AwG 26 J m h.bi h.so u1 u4 re un yn ez ezr erz o f0 s0 b1 c2
  ·rcases h.noGPay with s|⟨s,a0⟩|s;exact q17 AwG 27 J m n t y u2 h.bi h.cz u1 um ut ay ez az v7 o f0 s;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact q17 AwG 28 J m n t u9 d h.bi h.cz av yn ez ezr erz v7 o f0 s j0;rcases h.ucJ with ⟨j,j0⟩|⟨j,j0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩|⟨j,j0,o0,l0⟩;exact q17 AwG 29 J m n t y u2 d h.bi h.cz av yn ezr erz v7 o f0 s j0;exact q17 AwG 30 J m n t u2 h.bi h.cz v2 u4 un uv ay ez ezr o f0 s j0;rcases h.ucM with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;exact q17 AwG 31 J m n t u9 y d h.bi h.cz ut yn ez erz o f0 j l0 l;exact q17 AwG 3 J m n t u9 y u2 d h.bi h.cz v2 ut ay erz o f0 j l;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 0 J m n t u9 y d h.bi h.cz ut yn ez erz o f0 j o0 l;exact q17 AwI 1 J m n t u9 y d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 2 J m n t u9 y d h.bi h.cz ut yn ay ez erz o f0 j l;rcases h.ucM with l|l|l|l|⟨l,i0⟩|l|l|l;exact q1 Afw 1 j l;exact q3 AfA 0 j0 l;exact q17 AwI 3 J m n t y u2 d h.bi h.cz ut yn ez erz o f0 j l0 l;exact q17 AwI 4 J m n t u9 d h.bi h.cz v2 ut ay ez erz v7 o f0 j l;exact q17 AwI 5 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j i0;exact q17 AwI 6 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j l;exact q17 AwI 7 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;exact q17 AwI 8 J m n t y u2 d h.bi h.cz ut yn ez erz o f0 j o0 l0;rcases h.ufO j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;exact q17 AwI 9 J m n t u9 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 3 J m n t u9 y u2 d h.bi h.cz v2 ut ay erz o f0 j x;rcases alignedPay with x|⟨x,k0⟩;exact q17 AwG 4 J m n t u2 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 10 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;rcases alignedPay with x|x;exact q17 AwG 4 J m n t u2 d h.bi h.cz u4 ut yn ez ezr erz o f0 l0 x;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 11 J m n t y u2 h.bi h.cz u4 un ay ezr erz v7 o f0 l0 l;rcases h.ufO j j0 with ⟨l,alignedPay⟩|⟨⟨l,i0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with x|x;exact q17 AwI 12 J m n t u9 d h.bi h.cz u4 un yn ez ezr o f0 o0 l0 x;exact q17 AwI 13 J m n t u9 y d h.bi h.cz v2 ut ay ez erz o f0 j x;rcases alignedPay with x|⟨x,k0⟩;exact q17 AwG 5 J m n t u2 d h.bi h.cz ut yn ez ezr erz o f0 j l0 x;exact q17 AwG 0 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 14 J m n t y u2 d h.bi h.cz ut ay ez erz o f0 j l0 l;rcases alignedPay with x|x;exact q17 AwG 5 J m n t u2 d h.bi h.cz ut yn ez ezr erz o f0 j l0 x;exact q17 AwG 1 J m n t y u2 d h.bi h.cz v2 ut ay ez erz o f0 j x;exact q17 AwI 15 J m n t y u2 d h.bi h.cz ut ay ezr erz o f0 j l0 l
  ·exact q17 AwI 16 J m n t u9 h.bi v8 yn ay rb ez ezr erz az v7 o f0 s0
  ·exact q17 AwI 17 J m n t u9 h.bi h.cz v8 yn ay rb ez ezr erz az v7 o f0
  ·exact q17 AwI 18 J m n v6 h.bi h.so h.cz u1 ut uk yn ez kz kwz o f0 s0
  ·exact q17 AwI 19 J m n t v6 h.bi h.so u1 ut uk yn ez kz kwz o f0 s0
  ·obtain s|s:=h.byR74 15
   ·exact q6 AfG 5 y ez kwz o s
   ·rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩
    ·rcases h.uCases with l|⟨l,i0,u0,q0,z0⟩;obtain x|x:=ubV hb0 (by decide) (-3);exact q17 AwI 20 J m n t v5 y h.bi h.so h.cz u1 u4 yn ez kwz f0 l x;rcases h.ucJ with ⟨d0,p0⟩|⟨d0,p0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩|⟨d0,p0,x0,y0⟩;obtain e0|e0:=h.byT74 0;exact q2 Afy 0 l d0 e0;obtain g0|g0:=step53 w 0;exact q17 AwI 21 J m n t v6 h.q.hK h.bi h.cz u1 yn f0 s j l x e0 g0;obtain m0|m0:=step53 e 0;obtain v0|v0:=step53 k (-1);exact q17 AwI 22 J m n t y u2 h.so h.cz u1 yn f0 s l e0 g0 m0 v0;exact q17 AwI 23 J m n t h.bi h.so h.cz u1 yn o f0 j l e0 g0 m0 v0;obtain v0|v0:=ubS (ubj a) (by decide) 0;exact q6 Awm 8 y ay ez az g0 m0 v0;exact q17 AwI 24 J m n t v5 y h.bi h.so h.cz u1 ez o f0 l e0 g0 v0;obtain e0|e0:=step53 w 0;exact q17 AwI 25 J m n t v6 h.q.hK h.bi h.cz u1 u4 yn f0 s j l x e0;obtain g0|g0:=step53 k (-1);exact q17 AwI 26 J m n t y u2 h.so h.cz u1 u4 ay ez f0 s l p0 e0 g0;obtain m0|m0:=ubS (ubj a) (by decide) 0;exact q4 Awi 0 ay p0 e0 g0 m0;obtain v0|v0:=step53 k 0;obtain w0|w0:=step53 e 0;exact q17 AwI 27 J m n t h.bi h.so h.cz u1 u4 o f0 j l e0 g0 m0 w0;exact q6 Awm 9 y h.b0 h.so ez e0 v0 w0;exact q17 AwI 28 J m n t v5 v6 h.bi h.cz u1 u4 o f0 j l e0 m0 v0;exact q17 AwG 6 J m n t v5 h.bi h.so h.cz u4 v8 ay ez o f0 j l p0 x0;exact q17 AwI 29 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;exact q17 AwG 6 J m n t v5 h.bi h.so h.cz u4 v8 ay ez o f0 j l p0 x0;exact q17 AwI 30 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;exact q17 AwI 31 J m n t v5 h.bi h.so h.cz u4 ay ez o f0 j l p0 x0 y0;rcases h.fix with x|⟨x,k0,t0⟩;exact q1 Afw 0 i0 x;rcases h.cash67 with d0|⟨d0,p0⟩;exact q1 Afw 0 i0 d0;exact q17 AwK 0 J m n t v5 h.bi h.cz uk ay ez o f0 s j l i0 u0 p0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,i0⟩;exact q17 AwK 1 J m n t v6 h.bi h.cz u1 u4 yn o f0 j l0 h1 ve l;obtain x|x:=h.byR74 16;exact q5 Awk 1 o j ve i0 x;exact q17 AwK 2 J m n t u2 h.bi h.cz u1 u4 yn kz f0 j h1 ve l x
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hX
  have n:=h.q.he.2
  have t:=h.pay.pos
  have y:=h.q.hv.2
  have d:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,a7,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨o,f0⟩|⟨o,f0,s0⟩|⟨o,f0,s0⟩|⟨o,f0⟩;rcases hf with s|s;exact q18 AwM 4 J h.q.hL m n y h.q.hK h.bi h.so h.cz t d uv uk yn cm hg f0 s;exact q18 AwM 5 J h.q.hL m n h.q.hv.1 y h.q.ha h.bi h.so h.cz t d av yn cm hg o f0 s;exact q18 AwM 6 J h.q.hL m n h.q.hi y h.bi h.so h.cz t d uv yn cm gr a7 f0 s0;rcases hf with s|s;exact q18 AwM 7 J m n h.q.hv.1 h.bi h.so h.cz t um ut av ay cm hg ie o f0 s0 s;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact q18 AwM 8 J m n h.q.ha h.bi h.cz t ut av yn cm ef a7 hw o f0 s0 s j;obtain l|l:=step53 r 65;exact q5 Awk 2 hg o s j0 l0 l;rcases h.bucket hg with x|⟨x,k0⟩|⟨x,k0⟩|⟨x,k0⟩;exact q18 AwM 9 J h.q.hc m n y h.bi h.so h.cz t d yn o f0 s0 j h1 l x;exact q18 AwM 10 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 11 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 12 J m n y h.bi h.so h.cz t d yn o f0 s0 s j j0 h1 x k0;exact q18 AwM 13 J h.q.hL m n h.q.hi y h.bi h.cz d h.pay.floor uv av yn cm gr a7 hw o f0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hc
  have o:=h.q.hv.1
  have d:=h.pay.pole.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v<=r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with s|s;exact q19 AwQ 0 J x m o h.bi h.so h.cz n d un av yn hg ie hk hL hX wax0 wax1 s;exact q19 AwQ 1 J x m o h.bi h.so h.cz n um ut av ay hg ie hk hL hX wax0 wax1 s
   ·rcases nu with s|s;exact q19 AwQ 2 J x m o h.bi h.so h.cz n d un av yn hg ie hk wax0 wax1 wax2 wax3 s;exact q19 AwQ 3 J x m o h.bi h.so h.cz n um ut av ay hg ie hk wax0 wax1 wax2 wax3 s
   ·rcases nu with s|s;exact q19 AwQ 4 J x m o h.bi h.so h.cz n d un av yn hg ie hk wax0 wax1 wax2 wax3 s;exact q19 AwQ 5 J x m o h.bi h.so h.cz n um ut av ay hg ie hk wax0 wax1 wax2 wax3 s
   ·rcases h.vCases with s|⟨s,a0,h0,n0,i1,v1⟩
    ·rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;obtain l|l:=step53 w 1;exact q18 AwM 14 J x m h.bi h.so h.cz n d re yn hk g0x0 wax0 wax1 wax2 s j l;exact q18 AwM 15 J x m o u1 h.bi h.so h.cz n d yn hk g0x0 wax0 wax1 wax2 j l;rcases h.cash67 with l|⟨l,i0⟩;exact q1 Afw 0 j0 l;exact q18 AwM 16 J x m u1 h.bi h.cz uk ur ay hk g0x0 wax0 wax1 wax2 s j j0 o0 i0
    ·have vr:=hv s
     obtain j|j:=h.byR74 0;exact q2 Afy 1 m vr j;exact q18 AwM 17 J x m u1 h.bi h.so h.cz n d yn hs g0x0 wax0 wax1 wax2 s v1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with s|s;exact q19 AwQ 6 J m o u1 h.q.ha h.bi h.so h.cz n d av yn cm hk hX lmu xmu g0x0 y s;exact q19 AwQ 7 J m h.bi h.so h.cz n re ut uv av ay cm ie hk rv lmu xmu g0x0 y s
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have t:=h.q.he.2
  have u1:=h.q.hv.1
  have u2:=h.q.hX
  have u3:=h.q.hL
  have u4:=h.pay.pos
  have u7:=h.q.hc
  have u8:=h.pay.pole.1
  have v0:=high.w2
  have v3:=h.q.ha
  have v6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1<=w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,a8,a9,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 7 u1 n v3 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 6 u1 n v3 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;obtain j|j:=h.byR74 31;exact q9 Aws 4 t u1 n v3 h.b0 h.so hg m wax0 j;exact q7 Awo 6 u1 n h.b0 h.so ie hw wax0 j;exact q8 Awq 9 u1 n h.b0 h.so hg hw m wax0 o
   ·exact q18 AwM 18 J u7 u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn hg la m wax0 wax1
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;obtain j|j:=step53 w 77;exact q18 AwM 19 J u7 t u1 n h.bi h.cz u4 u8 yn hg la m wax0 wax1 wax2 wax3 s j;exact q18 AwM 20 J u7 t u1 n h.bi h.so h.cz u4 u8 ay m g0x0 wax0 wax1 wax2 wax3 s j;exact q18 AwM 21 J u7 t u1 n h.bi h.so h.cz u4 um ay hg m wax0 wax1 wax2 wax3 x o
   ·rcases h.uCases with s|⟨s,x,o,n0,i1⟩;exact q18 AwM 22 J u7 u3 t u1 n h.bi h.so h.cz u4 u8 yn hg la m wax0 wax1 wax2 s;exact q18 AwM 23 J u7 u3 t u1 n h.bi h.so h.cz u4 um ay hg m wax0 wax1 wax2 x o
   ·exact q18 AwM 24 J u7 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨s,x⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0⟩|⟨s,x,o,n0,i1⟩|⟨s,x,o,n0,i1⟩;rcases h.cash67 with j|⟨j,j0⟩;exact q1 Afw 0 s j;exact q18 AwM 25 J u7 u3 u2 t n h.bi h.cz uv ay lm m v0 high.w5 g0x0 wax0 wax1 s j0;obtain j|j:=h.byR74 20;exact q6 AfG 11 t u1 n v3 hg lm j;rcases h.vCases with l|⟨l,d,u0,q0,z0,k1⟩;exact q18 AwM 26 J u7 u3 u2 t n h.bi h.cz ut yn m g0x0 wax0 wax1 s x n0 j l;exact q18 AwM 27 J u7 u3 u2 t n h.bi h.cz u8 yn m v0 g0x0 wax0 wax1 n0 l d k1;rcases h.vCases with j|⟨j,j0,o0,l0,c1,h1⟩;exact q18 AwM 28 J u7 u3 u2 t v3 h.bi h.cz ut yn lm m g0x0 wax0 wax1 s x n0 j;exact q6 AfG 0 t h.q.hi v0 o j j0;exact q18 AwM 0 J u7 u3 u2 n h.bi h.cz ut ay ie lm m g0x0 wax0 wax1 s x o n0;exact q18 AwM 0 J u7 u3 u2 n h.bi h.cz ut ay ie lm m g0x0 wax0 wax1 s x o n0
    ·exact q18 AwM 29 J u7 u3 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 wax1 ge8
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with s|⟨s,x,o,n0,i1,v1⟩;rcases a8 g0x0 with j|⟨j,j0⟩|j;exact q18 AwM 30 J u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y j;exact q18 AwM 31 J u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y j j0;rcases h.ubv high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;exact q18 AwO 0 J u3 u2 t n h.bi h.cz u4 av yn lm m v0 g0x0 g0x1 y s j d;exact q18 AwO 1 J u3 u2 t u1 n h.bi h.cz ut yn m v0 g0x0 g0x1 y j l u0 q0;exact q18 AwO 2 J u3 u2 t v3 h.bi h.cz ut yn lm m g0x0 g0x1 y s j l d q0;exact q18 AwM 1 J u3 u2 n h.bi h.cz ut ay ie lm m g0x0 g0x1 y s j l d q0;exact q18 AwM 1 J u3 u2 n h.bi h.cz ut ay ie lm m g0x0 g0x1 y s j l d q0;rcases a8 g0x0 with j|⟨j,j0⟩|j;exact q18 AwO 3 J u3 u2 t n h.bi h.so h.cz u4 u8 yn m g0x0 g0x1 y s x v1 j;exact q18 AwO 4 J u2 t n h.bi h.so h.cz u4 u8 yn m g0x0 g0x1 y s x v1 j j0;exact q18 AwO 5 J u3 u2 t n h.bi h.cz u8 v6 yn m v0 g0x0 g0x1 y s x v1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases a9 g0x0 with s|⟨s,x,o⟩|s;exact q18 AwO 6 J u3 u2 t u1 n h.bi h.so h.cz u4 ut av yn la m g0x0 g0x1 y s;rcases h.uCases with j|⟨j,j0,o0,l0,c1⟩;rcases h.ubv high with ⟨l,d⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0⟩|⟨l,d,u0,q0,z0⟩|⟨l,d,u0,q0,z0⟩;obtain c0|c0:=h.byT74 0;exact q2 Afy 0 j l c0;obtain d0|d0:=h.byR74 63;exact q6 Awm 5 t u1 n v3 lm g0x0 d0;rcases h.vCases with e0|⟨e0,a1,l1,t1,p1,b2⟩;obtain g0|g0:=ubS (ubj a) (by decide) 0;exact q18 AwO 7 J h.bi h.so h.cz u4 ay ie m g0x0 g0x1 y s x o j c0 d0 e0 g0;obtain m0|m0:=step53 w 257;exact q18 AwO 8 J t h.bi h.so h.cz u4 g0x0 g0x1 y s x o j c0 d0 e0 g0 m0;exact q18 AwO 9 J t u1 n h.bi h.so h.cz u4 ay m g0x0 g0x1 y s x o j c0 m0;exact q1 Afw 0 l p1;obtain c0|c0:=h.byR74 63;exact q6 Awm 5 t u1 n v3 lm g0x0 c0;rcases h.vCases with d0|⟨d0,p0,x0,y0,f1,m1⟩;obtain e0|e0:=ubS (ubj a) (by decide) 0;exact q18 AwO 10 J h.bi h.so h.cz u4 u8 ay m g0x0 g0x1 y s x o j d c0 d0 e0;exact q18 AwO 11 J n h.bi h.cz u4 u8 m g0x0 g0x1 y s x o j d u0 c0 d0 e0;obtain e0|e0:=h.byR74 64;exact q7 Awo 7 t n m v0 g0x0 d0 p0 e0;exact q18 AwO 12 J h.q.hi h.bi h.cz u8 yn ie m g0x0 g0x1 y s x o j q0 d0 p0 e0;rcases h.vCases with c0|⟨c0,k0,t0,r0,j1,n1⟩;obtain d0|d0:=step53 b 0;exact q18 AwO 13 J t v3 h.cz u4 u8 yn lm la m g0x0 g0x1 y s x o j c0 d0;exact q4 AfC 0 t h.bi d c0 d0;exact q6 AfG 0 t h.q.hi v0 u0 c0 k0;exact q18 AwM 2 J u1 n h.so h.cz u4 u8 ay ie lm m g0x0 g0x1 y s x o j d;exact q18 AwM 2 J u1 n h.so h.cz u4 u8 ay ie lm m g0x0 g0x1 y s x o j d;rcases h.cash67 with l|⟨l,d⟩;exact q1 Afw 0 j0 l;obtain c0|c0:=step53 r 129;exact q6 Awm 10 u1 n ie lm g0x0 o0 c0;exact q18 AwO 14 J t n h.bi h.so h.cz um uv ay m g0x0 g0x1 y s x o j0 d c0;exact q18 AwO 15 J u3 u2 t n h.bi h.cz v6 ut uv av ay lm m v0 g0x0 g0x1 y s
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact q18 AwO 16 J u3 u2 t n h.bi h.so h.cz u4 ut av yn lm la m v0 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
