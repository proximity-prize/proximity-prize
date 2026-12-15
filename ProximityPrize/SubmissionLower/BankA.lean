import ProximityPrize.SubmissionLower.TrimBankCore
-- Layer6971LayerBanks
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6789 (q : ℕ) := LayerCard.charge (Bank.first).box (6789+2300-3050) q (LayerCard.center (Bank.first).box (6789+2300-3050) q)*(16951+(6789-q))
private theorem lay6789block0 : sumN (fun q => body6789 (0+q)) 56=4385850225372 := by decide +kernel
private theorem lay6789block1 : sumN (fun q => body6789 (56+q)) 56=29494124868348 := by decide +kernel
private theorem lay6789block2 : sumN (fun q => body6789 (112+q)) 56=78462322292508 := by decide +kernel
private theorem lay6789block3 : sumN (fun q => body6789 (168+q)) 56=150425105194812 := by decide +kernel
private theorem lay6789block4 : sumN (fun q => body6789 (224+q)) 56=244523745053532 := by decide +kernel
private theorem lay6789block5 : sumN (fun q => body6789 (280+q)) 56=359906122128252 := by decide +kernel
private theorem lay6789block6 : sumN (fun q => body6789 (336+q)) 56=495726725459868 := by decide +kernel
private theorem lay6789block7 : sumN (fun q => body6789 (392+q)) 56=651146652870588 := by decide +kernel
private theorem lay6789block8 : sumN (fun q => body6789 (448+q)) 56=825333610963932 := by decide +kernel
private theorem lay6789block9 : sumN (fun q => body6789 (504+q)) 56=1017461915124732 := by decide +kernel
private theorem lay6789block10 : sumN (fun q => body6789 (560+q)) 56=1226712489519132 := by decide +kernel
private theorem lay6789block11 : sumN (fun q => body6789 (616+q)) 56=1452272867094588 := by decide +kernel
private theorem lay6789block12 : sumN (fun q => body6789 (672+q)) 56=1693337189579868 := by decide +kernel
private theorem lay6789block13 : sumN (fun q => body6789 (728+q)) 56=1949106207485052 := by decide +kernel
private theorem lay6789block14 : sumN (fun q => body6789 (784+q)) 56=2218787280101532 := by decide +kernel
private theorem lay6789block15 : sumN (fun q => body6789 (840+q)) 56=2501594375502012 := by decide +kernel
private theorem lay6789block16 : sumN (fun q => body6789 (896+q)) 56=2796748070540508 := by decide +kernel
private theorem lay6789block17 : sumN (fun q => body6789 (952+q)) 56=3103475550852348 := by decide +kernel
private theorem lay6789block18 : sumN (fun q => body6789 (1008+q)) 56=3421010610854172 := by decide +kernel
private theorem lay6789block19 : sumN (fun q => body6789 (1064+q)) 56=3748593653743932 := by decide +kernel
private theorem lay6789block20 : sumN (fun q => body6789 (1120+q)) 56=4084828654848972 := by decide +kernel
private theorem lay6789block21 : sumN (fun q => body6789 (1176+q)) 56=4411553540284380 := by decide +kernel
private theorem lay6789block22 : sumN (fun q => body6789 (1232+q)) 56=4709845869914108 := by decide +kernel
private theorem lay6789block23 : sumN (fun q => body6789 (1288+q)) 56=4979576074418204 := by decide +kernel
private theorem lay6789block24 : sumN (fun q => body6789 (1344+q)) 56=5221606540750908 := by decide +kernel
private theorem lay6789block25 : sumN (fun q => body6789 (1400+q)) 56=5436793047085148 := by decide +kernel
private theorem lay6789block26 : sumN (fun q => body6789 (1456+q)) 56=5625984762812540 := by decide +kernel
private theorem lay6789block27 : sumN (fun q => body6789 (1512+q)) 56=5790024248543388 := by decide +kernel
private theorem lay6789block28 : sumN (fun q => body6789 (1568+q)) 56=5929747456106684 := by decide +kernel
private theorem lay6789block29 : sumN (fun q => body6789 (1624+q)) 56=6045983728550108 := by decide +kernel
private theorem lay6789block30 : sumN (fun q => body6789 (1680+q)) 56=6139555800140028 := by decide +kernel
private theorem lay6789block31 : sumN (fun q => body6789 (1736+q)) 56=6211279796361500 := by decide +kernel
private theorem lay6789block32 : sumN (fun q => body6789 (1792+q)) 56=6261965233918268 := by decide +kernel
private theorem lay6789block33 : sumN (fun q => body6789 (1848+q)) 56=6292415020732764 := by decide +kernel
private theorem lay6789block34 : sumN (fun q => body6789 (1904+q)) 56=6303425455946108 := by decide +kernel
private theorem lay6789block35 : sumN (fun q => body6789 (1960+q)) 56=6295786229918108 := by decide +kernel
private theorem lay6789block36 : sumN (fun q => body6789 (2016+q)) 56=6270280424227260 := by decide +kernel
private theorem lay6789block37 : sumN (fun q => body6789 (2072+q)) 56=6227684511670748 := by decide +kernel
private theorem lay6789block38 : sumN (fun q => body6789 (2128+q)) 56=6168768356264444 := by decide +kernel
private theorem lay6789block39 : sumN (fun q => body6789 (2184+q)) 56=6094295213242908 := by decide +kernel
private theorem lay6789block40 : sumN (fun q => body6789 (2240+q)) 56=6005021729059388 := by decide +kernel
private theorem lay6789block41 : sumN (fun q => body6789 (2296+q)) 56=5903448041992490 := by decide +kernel
private theorem lay6789block42 : sumN (fun q => body6789 (2352+q)) 56=5799269500741416 := by decide +kernel
private theorem lay6789block43 : sumN (fun q => body6789 (2408+q)) 56=5695554667075112 := by decide +kernel
private theorem lay6789block44 : sumN (fun q => body6789 (2464+q)) 56=5592305145913640 := by decide +kernel
private theorem lay6789block45 : sumN (fun q => body6789 (2520+q)) 56=5489520937257000 := by decide +kernel
private theorem lay6789block46 : sumN (fun q => body6789 (2576+q)) 56=5387202041105192 := by decide +kernel
private theorem lay6789block47 : sumN (fun q => body6789 (2632+q)) 56=5285348457458216 := by decide +kernel
private theorem lay6789block48 : sumN (fun q => body6789 (2688+q)) 56=5183960186316072 := by decide +kernel
private theorem lay6789block49 : sumN (fun q => body6789 (2744+q)) 56=5083037227678760 := by decide +kernel
private theorem lay6789block50 : sumN (fun q => body6789 (2800+q)) 56=4982579581546280 := by decide +kernel
private theorem lay6789block51 : sumN (fun q => body6789 (2856+q)) 56=4882587247918632 := by decide +kernel
private theorem lay6789block52 : sumN (fun q => body6789 (2912+q)) 56=4783060226795816 := by decide +kernel
private theorem lay6789block53 : sumN (fun q => body6789 (2968+q)) 56=4683998518177832 := by decide +kernel
private theorem lay6789block54 : sumN (fun q => body6789 (3024+q)) 56=4585402122064680 := by decide +kernel
private theorem lay6789block55 : sumN (fun q => body6789 (3080+q)) 56=4487271038456360 := by decide +kernel
private theorem lay6789block56 : sumN (fun q => body6789 (3136+q)) 56=4389605267352872 := by decide +kernel
private theorem lay6789block57 : sumN (fun q => body6789 (3192+q)) 56=4292404808754216 := by decide +kernel
private theorem lay6789block58 : sumN (fun q => body6789 (3248+q)) 56=4195669662660392 := by decide +kernel
private theorem lay6789block59 : sumN (fun q => body6789 (3304+q)) 56=4099399829071400 := by decide +kernel
private theorem lay6789block60 : sumN (fun q => body6789 (3360+q)) 56=4003595307987240 := by decide +kernel
private theorem lay6789block61 : sumN (fun q => body6789 (3416+q)) 56=3908256099407912 := by decide +kernel
private theorem lay6789block62 : sumN (fun q => body6789 (3472+q)) 56=3813382203333416 := by decide +kernel
private theorem lay6789block63 : sumN (fun q => body6789 (3528+q)) 56=3718973619763752 := by decide +kernel
private theorem lay6789block64 : sumN (fun q => body6789 (3584+q)) 56=3625030348698920 := by decide +kernel
private theorem lay6789block65 : sumN (fun q => body6789 (3640+q)) 56=3531552390138920 := by decide +kernel
private theorem lay6789block66 : sumN (fun q => body6789 (3696+q)) 56=3438539759756920 := by decide +kernel
private theorem lay6789block67 : sumN (fun q => body6789 (3752+q)) 56=3346002363242463 := by decide +kernel
private theorem lay6789block68 : sumN (fun q => body6789 (3808+q)) 56=3254003010460579 := by decide +kernel
private theorem lay6789block69 : sumN (fun q => body6789 (3864+q)) 56=3162629128246199 := by decide +kernel
private theorem lay6789block70 : sumN (fun q => body6789 (3920+q)) 56=3071962677928571 := by decide +kernel
private theorem lay6789block71 : sumN (fun q => body6789 (3976+q)) 56=2982079379721691 := by decide +kernel
private theorem lay6789block72 : sumN (fun q => body6789 (4032+q)) 56=2893049403280585 := by decide +kernel
private theorem lay6789block73 : sumN (fun q => body6789 (4088+q)) 56=2804937714089549 := by decide +kernel
private theorem lay6789block74 : sumN (fun q => body6789 (4144+q)) 56=2717804601717652 := by decide +kernel
private theorem lay6789block75 : sumN (fun q => body6789 (4200+q)) 56=2631705949556207 := by decide +kernel
private theorem lay6789block76 : sumN (fun q => body6789 (4256+q)) 56=2546693625143948 := by decide +kernel
private theorem lay6789block77 : sumN (fun q => body6789 (4312+q)) 56=2462815712355924 := by decide +kernel
private theorem lay6789block78 : sumN (fun q => body6789 (4368+q)) 56=2380116774270639 := by decide +kernel
private theorem lay6789block79 : sumN (fun q => body6789 (4424+q)) 56=2298638079112276 := by decide +kernel
private theorem lay6789block80 : sumN (fun q => body6789 (4480+q)) 56=2218417789460167 := by decide +kernel
private theorem lay6789block81 : sumN (fun q => body6789 (4536+q)) 56=2139491143431036 := by decide +kernel
private theorem lay6789block82 : sumN (fun q => body6789 (4592+q)) 56=2061890612156462 := by decide +kernel
private theorem lay6789block83 : sumN (fun q => body6789 (4648+q)) 56=1985646051125624 := by decide +kernel
private theorem lay6789block84 : sumN (fun q => body6789 (4704+q)) 56=1910784819806239 := by decide +kernel
private theorem lay6789block85 : sumN (fun q => body6789 (4760+q)) 56=1837331909035194 := by decide +kernel
private theorem lay6789block86 : sumN (fun q => body6789 (4816+q)) 56=1765310060634276 := by decide +kernel
private theorem lay6789block87 : sumN (fun q => body6789 (4872+q)) 56=1694739845380288 := by decide +kernel
private theorem lay6789block88 : sumN (fun q => body6789 (4928+q)) 56=1625639773117398 := by decide +kernel
private theorem lay6789block89 : sumN (fun q => body6789 (4984+q)) 56=1558026365067994 := by decide +kernel
private theorem lay6789block90 : sumN (fun q => body6789 (5040+q)) 56=1491914264875521 := by decide +kernel
private theorem lay6789block91 : sumN (fun q => body6789 (5096+q)) 56=1427316247414761 := by decide +kernel
private theorem lay6789block92 : sumN (fun q => body6789 (5152+q)) 56=1364243349991362 := by decide +kernel
private theorem lay6789block93 : sumN (fun q => body6789 (5208+q)) 56=1302704905011422 := by decide +kernel
private theorem lay6789block94 : sumN (fun q => body6789 (5264+q)) 56=1242708594103370 := by decide +kernel
private theorem lay6789block95 : sumN (fun q => body6789 (5320+q)) 56=1184260519640035 := by decide +kernel
private theorem lay6789block96 : sumN (fun q => body6789 (5376+q)) 56=1127365238998131 := by decide +kernel
private theorem lay6789block97 : sumN (fun q => body6789 (5432+q)) 56=1072025809267361 := by decide +kernel
private theorem lay6789block98 : sumN (fun q => body6789 (5488+q)) 56=1018243856892036 := by decide +kernel
private theorem lay6789block99 : sumN (fun q => body6789 (5544+q)) 56=966019587010724 := by decide +kernel
private theorem lay6789block100 : sumN (fun q => body6789 (5600+q)) 56=915351832086161 := by decide +kernel
private theorem lay6789block101 : sumN (fun q => body6789 (5656+q)) 56=866238101572582 := by decide +kernel
private theorem lay6789block102 : sumN (fun q => body6789 (5712+q)) 56=818674590116654 := by decide +kernel
private theorem lay6789block103 : sumN (fun q => body6789 (5768+q)) 56=772656220341931 := by decide +kernel
private theorem lay6789block104 : sumN (fun q => body6789 (5824+q)) 56=728176683381129 := by decide +kernel
private theorem lay6789block105 : sumN (fun q => body6789 (5880+q)) 56=685228445102353 := by decide +kernel
private theorem lay6789block106 : sumN (fun q => body6789 (5936+q)) 56=643802782132370 := by decide +kernel
private theorem lay6789block107 : sumN (fun q => body6789 (5992+q)) 56=603889774427429 := by decide +kernel
private theorem lay6789block108 : sumN (fun q => body6789 (6048+q)) 56=565478425912291 := by decide +kernel
private theorem lay6789block109 : sumN (fun q => body6789 (6104+q)) 56=528556526796659 := by decide +kernel
private theorem lay6789block110 : sumN (fun q => body6789 (6160+q)) 56=493110806862144 := by decide +kernel
private theorem lay6789block111 : sumN (fun q => body6789 (6216+q)) 56=459126869190148 := by decide +kernel
private theorem lay6789block112 : sumN (fun q => body6789 (6272+q)) 56=426589267889497 := by decide +kernel
private theorem lay6789block113 : sumN (fun q => body6789 (6328+q)) 56=395481455885801 := by decide +kernel
private theorem lay6789block114 : sumN (fun q => body6789 (6384+q)) 56=365785853965752 := by decide +kernel
private theorem lay6789block115 : sumN (fun q => body6789 (6440+q)) 56=337483812393647 := by decide +kernel
private theorem lay6789block116 : sumN (fun q => body6789 (6496+q)) 56=310555658050981 := by decide +kernel
private theorem lay6789block117 : sumN (fun q => body6789 (6552+q)) 56=284980671636278 := by decide +kernel
private theorem lay6789block118 : sumN (fun q => body6789 (6608+q)) 56=260737107452009 := by decide +kernel
private theorem lay6789block119 : sumN (fun q => body6789 (6664+q)) 56=237802199497806 := by decide +kernel
private theorem lay6789block120 : sumN (fun q => body6789 (6720+q)) 56=216152135555049 := by decide +kernel
private theorem lay6789block121 : sumN (fun q => body6789 (6776+q)) 14=50803433677364 := by decide +kernel
theorem layerFee6789 : LayerCard.cost (Bank.first).box 3050 16950 = 347829062217146229 := by
  change sumN body6789 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,lay6789block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6789block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6789block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6789block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6789block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6789block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6789block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6789block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6789block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6789block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6789block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6789block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6789block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6789block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6789block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6789block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6789block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6789block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6789block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6789block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6789block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6789block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6789block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6789block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6789block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6789block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6789block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6789block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6789block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6789block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6789block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6789block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6789block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6789block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6789block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6789block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6789block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6789block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6789block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6789block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6789block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6789block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6789block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6789block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6789block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6789block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6789block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6789block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6789block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6789block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6789block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6789block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6789block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6789block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6789block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6789block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6789block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6789block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6789block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6789block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6789block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6789block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6789block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6789block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6789block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6789block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6789block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6789block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6789block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6789block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6789block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6789block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6789block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6789block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6789block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6789block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6789block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6789block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6789block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6789block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6789block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6789block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6789block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6789block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6789block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6789block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6789block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6789block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6789block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6789block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6789block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6789block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6789block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6789block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6789block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6789block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6789block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6789block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6789block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6789block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6789block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6789block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6789block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6789block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6789block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6789block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6789block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6789block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6789block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6789block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6789block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6789block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6789block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6789block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6789block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6789block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6789block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6789block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6789block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6789block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6789block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6789block0]
  rfl
end
end Koala6971.TrimBank
end
