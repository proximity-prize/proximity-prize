import ProximityPrize.SubmissionLower.Layer6971LayerPhysical
import ProximityPrize.SubmissionLower.Layer6971MomentLinear

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def smallBody (q : ℕ) := LayerCard.charge (Bank.first).box (6789+2300-2476) q (LayerCard.center (Bank.first).box (6789+2300-2476) q)*(28801+(6789-q))
private theorem smallLayblock0 : sumN (fun q => smallBody (0+q)) 56=7208505267292 := by decide +kernel
private theorem smallLayblock1 : sumN (fun q => smallBody (56+q)) 56=48543236527996 := by decide +kernel
private theorem smallLayblock2 : sumN (fun q => smallBody (112+q)) 56=129339848876700 := by decide +kernel
private theorem smallLayblock3 : sumN (fun q => smallBody (168+q)) 56=248366453675452 := by decide +kernel
private theorem smallLayblock4 : sumN (fun q => smallBody (224+q)) 56=404397771067612 := by decide +kernel
private theorem smallLayblock5 : sumN (fun q => smallBody (280+q)) 56=596215129977852 := by decide +kernel
private theorem smallLayblock6 : sumN (fun q => smallBody (336+q)) 56=822606468112156 := by decide +kernel
private theorem smallLayblock7 : sumN (fun q => smallBody (392+q)) 56=1082366331957820 := by decide +kernel
private theorem smallLayblock8 : sumN (fun q => smallBody (448+q)) 56=1374295876783452 := by decide +kernel
private theorem smallLayblock9 : sumN (fun q => smallBody (504+q)) 56=1697202866638972 := by decide +kernel
private theorem smallLayblock10 : sumN (fun q => smallBody (560+q)) 56=2049901674355612 := by decide +kernel
private theorem smallLayblock11 : sumN (fun q => smallBody (616+q)) 56=2431213281545916 := by decide +kernel
private theorem smallLayblock12 : sumN (fun q => smallBody (672+q)) 56=2839965278603740 := by decide +kernel
private theorem smallLayblock13 : sumN (fun q => smallBody (728+q)) 56=3274991864704252 := by decide +kernel
private theorem smallLayblock14 : sumN (fun q => smallBody (784+q)) 56=3735133847803932 := by decide +kernel
private theorem smallLayblock15 : sumN (fun q => smallBody (840+q)) 56=4219238644640572 := by decide +kernel
private theorem smallLayblock16 : sumN (fun q => smallBody (896+q)) 56=4726160280733276 := by decide +kernel
private theorem smallLayblock17 : sumN (fun q => smallBody (952+q)) 56=5254759390382460 := by decide +kernel
private theorem smallLayblock18 : sumN (fun q => smallBody (1008+q)) 56=5803903216669852 := by decide +kernel
private theorem smallLayblock19 : sumN (fun q => smallBody (1064+q)) 56=6372465611458492 := by decide +kernel
private theorem smallLayblock20 : sumN (fun q => smallBody (1120+q)) 56=6958230815889912 := by decide +kernel
private theorem smallLayblock21 : sumN (fun q => smallBody (1176+q)) 56=7530343305476236 := by decide +kernel
private theorem smallLayblock22 : sumN (fun q => smallBody (1232+q)) 56=8056408176357548 := by decide +kernel
private theorem smallLayblock23 : sumN (fun q => smallBody (1288+q)) 56=8535961289780428 := by decide +kernel
private theorem smallLayblock24 : sumN (fun q => smallBody (1344+q)) 56=8970231584034028 := by decide +kernel
private theorem smallLayblock25 : sumN (fun q => smallBody (1400+q)) 56=9360441388626188 := by decide +kernel
private theorem smallLayblock26 : sumN (fun q => smallBody (1456+q)) 56=9707806424283436 := by decide +kernel
private theorem smallLayblock27 : sumN (fun q => smallBody (1512+q)) 56=10013535802950988 := by decide +kernel
private theorem smallLayblock28 : sumN (fun q => smallBody (1568+q)) 56=10278832027792748 := by decide +kernel
private theorem smallLayblock29 : sumN (fun q => smallBody (1624+q)) 56=10504890993191308 := by decide +kernel
private theorem smallLayblock30 : sumN (fun q => smallBody (1680+q)) 56=10692901984747948 := by decide +kernel
private theorem smallLayblock31 : sumN (fun q => smallBody (1736+q)) 56=10844047679282636 := by decide +kernel
private theorem smallLayblock32 : sumN (fun q => smallBody (1792+q)) 56=10959504144834028 := by decide +kernel
private theorem smallLayblock33 : sumN (fun q => smallBody (1848+q)) 56=11040440840659468 := by decide +kernel
private theorem smallLayblock34 : sumN (fun q => smallBody (1904+q)) 56=11088020617234988 := by decide +kernel
private theorem smallLayblock35 : sumN (fun q => smallBody (1960+q)) 56=11103399716255308 := by decide +kernel
private theorem smallLayblock36 : sumN (fun q => smallBody (2016+q)) 56=11087727770633836 := by decide +kernel
private theorem smallLayblock37 : sumN (fun q => smallBody (2072+q)) 56=11042147804502668 := by decide +kernel
private theorem smallLayblock38 : sumN (fun q => smallBody (2128+q)) 56=10967796233212588 := by decide +kernel
private theorem smallLayblock39 : sumN (fun q => smallBody (2184+q)) 56=10865802863333068 := by decide +kernel
private theorem smallLayblock40 : sumN (fun q => smallBody (2240+q)) 56=10737290892652268 := by decide +kernel
private theorem smallLayblock41 : sumN (fun q => smallBody (2296+q)) 56=10586517856161706 := by decide +kernel
private theorem smallLayblock42 : sumN (fun q => smallBody (2352+q)) 56=10430724132601528 := by decide +kernel
private theorem smallLayblock43 : sumN (fun q => smallBody (2408+q)) 56=10275392847506360 := by decide +kernel
private theorem smallLayblock44 : sumN (fun q => smallBody (2464+q)) 56=10120526874916024 := by decide +kernel
private theorem smallLayblock45 : sumN (fun q => smallBody (2520+q)) 56=9966126214830520 := by decide +kernel
private theorem smallLayblock46 : sumN (fun q => smallBody (2576+q)) 56=9812190867249848 := by decide +kernel
private theorem smallLayblock47 : sumN (fun q => smallBody (2632+q)) 56=9658720832174008 := by decide +kernel
private theorem smallLayblock48 : sumN (fun q => smallBody (2688+q)) 56=9505716109603000 := by decide +kernel
private theorem smallLayblock49 : sumN (fun q => smallBody (2744+q)) 56=9353176699536824 := by decide +kernel
private theorem smallLayblock50 : sumN (fun q => smallBody (2800+q)) 56=9201102601975480 := by decide +kernel
private theorem smallLayblock51 : sumN (fun q => smallBody (2856+q)) 56=9049493816918968 := by decide +kernel
private theorem smallLayblock52 : sumN (fun q => smallBody (2912+q)) 56=8898350344367288 := by decide +kernel
private theorem smallLayblock53 : sumN (fun q => smallBody (2968+q)) 56=8747672184320440 := by decide +kernel
private theorem smallLayblock54 : sumN (fun q => smallBody (3024+q)) 56=8597459336778424 := by decide +kernel
private theorem smallLayblock55 : sumN (fun q => smallBody (3080+q)) 56=8447711801741240 := by decide +kernel
private theorem smallLayblock56 : sumN (fun q => smallBody (3136+q)) 56=8298429579208888 := by decide +kernel
private theorem smallLayblock57 : sumN (fun q => smallBody (3192+q)) 56=8149612669181368 := by decide +kernel
private theorem smallLayblock58 : sumN (fun q => smallBody (3248+q)) 56=8001261071658680 := by decide +kernel
private theorem smallLayblock59 : sumN (fun q => smallBody (3304+q)) 56=7853374786640824 := by decide +kernel
private theorem smallLayblock60 : sumN (fun q => smallBody (3360+q)) 56=7705953814127800 := by decide +kernel
private theorem smallLayblock61 : sumN (fun q => smallBody (3416+q)) 56=7558998154119608 := by decide +kernel
private theorem smallLayblock62 : sumN (fun q => smallBody (3472+q)) 56=7412507806616248 := by decide +kernel
private theorem smallLayblock63 : sumN (fun q => smallBody (3528+q)) 56=7266482771617720 := by decide +kernel
private theorem smallLayblock64 : sumN (fun q => smallBody (3584+q)) 56=7120923049124024 := by decide +kernel
private theorem smallLayblock65 : sumN (fun q => smallBody (3640+q)) 56=6975828639135160 := by decide +kernel
private theorem smallLayblock66 : sumN (fun q => smallBody (3696+q)) 56=6831199541651128 := by decide +kernel
private theorem smallLayblock67 : sumN (fun q => smallBody (3752+q)) 56=6687035756671928 := by decide +kernel
private theorem smallLayblock68 : sumN (fun q => smallBody (3808+q)) 56=6543337284197560 := by decide +kernel
private theorem smallLayblock69 : sumN (fun q => smallBody (3864+q)) 56=6400104124228024 := by decide +kernel
private theorem smallLayblock70 : sumN (fun q => smallBody (3920+q)) 56=6257336276763320 := by decide +kernel
private theorem smallLayblock71 : sumN (fun q => smallBody (3976+q)) 56=6115033741803448 := by decide +kernel
private theorem smallLayblock72 : sumN (fun q => smallBody (4032+q)) 56=5973196519348408 := by decide +kernel
private theorem smallLayblock73 : sumN (fun q => smallBody (4088+q)) 56=5831824609398200 := by decide +kernel
private theorem smallLayblock74 : sumN (fun q => smallBody (4144+q)) 56=5690918011952824 := by decide +kernel
private theorem smallLayblock75 : sumN (fun q => smallBody (4200+q)) 56=5550476727012280 := by decide +kernel
private theorem smallLayblock76 : sumN (fun q => smallBody (4256+q)) 56=5410500754576568 := by decide +kernel
private theorem smallLayblock77 : sumN (fun q => smallBody (4312+q)) 56=5270996485809586 := by decide +kernel
private theorem smallLayblock78 : sumN (fun q => smallBody (4368+q)) 56=5132039176030964 := by decide +kernel
private theorem smallLayblock79 : sumN (fun q => smallBody (4424+q)) 56=4993764731288773 := by decide +kernel
private theorem smallLayblock80 : sumN (fun q => smallBody (4480+q)) 56=4856304980984280 := by decide +kernel
private theorem smallLayblock81 : sumN (fun q => smallBody (4536+q)) 56=4719782332719792 := by decide +kernel
private theorem smallLayblock82 : sumN (fun q => smallBody (4592+q)) 56=4584310688163007 := by decide +kernel
private theorem smallLayblock83 : sumN (fun q => smallBody (4648+q)) 56=4449996164581098 := by decide +kernel
private theorem smallLayblock84 : sumN (fun q => smallBody (4704+q)) 56=4316937711129031 := by decide +kernel
private theorem smallLayblock85 : sumN (fun q => smallBody (4760+q)) 56=4185227693665108 := by decide +kernel
private theorem smallLayblock86 : sumN (fun q => smallBody (4816+q)) 56=4054952380293294 := by decide +kernel
private theorem smallLayblock87 : sumN (fun q => smallBody (4872+q)) 56=3926192369325039 := by decide +kernel
private theorem smallLayblock88 : sumN (fun q => smallBody (4928+q)) 56=3799022943610457 := by decide +kernel
private theorem smallLayblock89 : sumN (fun q => smallBody (4984+q)) 56=3673514426034534 := by decide +kernel
private theorem smallLayblock90 : sumN (fun q => smallBody (5040+q)) 56=3549732478200836 := by decide +kernel
private theorem smallLayblock91 : sumN (fun q => smallBody (5096+q)) 56=3427738354702361 := by decide +kernel
private theorem smallLayblock92 : sumN (fun q => smallBody (5152+q)) 56=3307589163644821 := by decide +kernel
private theorem smallLayblock93 : sumN (fun q => smallBody (5208+q)) 56=3189338050060241 := by decide +kernel
private theorem smallLayblock94 : sumN (fun q => smallBody (5264+q)) 56=3073034424201535 := by decide +kernel
private theorem smallLayblock95 : sumN (fun q => smallBody (5320+q)) 56=2958724115846496 := by decide +kernel
private theorem smallLayblock96 : sumN (fun q => smallBody (5376+q)) 56=2846449563585372 := by decide +kernel
private theorem smallLayblock97 : sumN (fun q => smallBody (5432+q)) 56=2736249919676340 := by decide +kernel
private theorem smallLayblock98 : sumN (fun q => smallBody (5488+q)) 56=2628161235907687 := by decide +kernel
private theorem smallLayblock99 : sumN (fun q => smallBody (5544+q)) 56=2522216536705314 := by decide +kernel
private theorem smallLayblock100 : sumN (fun q => smallBody (5600+q)) 56=2418445979669438 := by decide +kernel
private theorem smallLayblock101 : sumN (fun q => smallBody (5656+q)) 56=2316876917731711 := by decide +kernel
private theorem smallLayblock102 : sumN (fun q => smallBody (5712+q)) 56=2217534018784537 := by decide +kernel
private theorem smallLayblock103 : sumN (fun q => smallBody (5768+q)) 56=2120439358757567 := by decide +kernel
private theorem smallLayblock104 : sumN (fun q => smallBody (5824+q)) 56=2025612483973163 := by decide +kernel
private theorem smallLayblock105 : sumN (fun q => smallBody (5880+q)) 56=1933070499038827 := by decide +kernel
private theorem smallLayblock106 : sumN (fun q => smallBody (5936+q)) 56=1842828133294246 := by decide +kernel
private theorem smallLayblock107 : sumN (fun q => smallBody (5992+q)) 56=1754897803706411 := by decide +kernel
private theorem smallLayblock108 : sumN (fun q => smallBody (6048+q)) 56=1669289675172821 := by decide +kernel
private theorem smallLayblock109 : sumN (fun q => smallBody (6104+q)) 56=1586011726777241 := by decide +kernel
private theorem smallLayblock110 : sumN (fun q => smallBody (6160+q)) 56=1505069769340133 := by decide +kernel
private theorem smallLayblock111 : sumN (fun q => smallBody (6216+q)) 56=1426467532422327 := by decide +kernel
private theorem smallLayblock112 : sumN (fun q => smallBody (6272+q)) 56=1350206675259559 := by decide +kernel
private theorem smallLayblock113 : sumN (fun q => smallBody (6328+q)) 56=1276286853395720 := by decide +kernel
private theorem smallLayblock114 : sumN (fun q => smallBody (6384+q)) 56=1204705715694395 := by decide +kernel
private theorem smallLayblock115 : sumN (fun q => smallBody (6440+q)) 56=1135458995585528 := by decide +kernel
private theorem smallLayblock116 : sumN (fun q => smallBody (6496+q)) 56=1068540460038788 := by decide +kernel
private theorem smallLayblock117 : sumN (fun q => smallBody (6552+q)) 56=1003942027381027 := by decide +kernel
private theorem smallLayblock118 : sumN (fun q => smallBody (6608+q)) 56=941653704806675 := by decide +kernel
private theorem smallLayblock119 : sumN (fun q => smallBody (6664+q)) 56=881663730362903 := by decide +kernel
private theorem smallLayblock120 : sumN (fun q => smallBody (6720+q)) 56=823958357415939 := by decide +kernel
private theorem smallLayblock121 : sumN (fun q => smallBody (6776+q)) 14=197239414377615 := by decide +kernel
theorem seedFeeSmall : LayerCard.cost (Bank.first).box 2476 28800 = 664651731904383235 := by
  change sumN smallBody 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,smallLayblock121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,smallLayblock120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,smallLayblock119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,smallLayblock118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,smallLayblock117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,smallLayblock116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,smallLayblock115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,smallLayblock114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,smallLayblock113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,smallLayblock112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,smallLayblock111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,smallLayblock110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,smallLayblock109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,smallLayblock108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,smallLayblock107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,smallLayblock106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,smallLayblock105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,smallLayblock104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,smallLayblock103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,smallLayblock102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,smallLayblock101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,smallLayblock100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,smallLayblock99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,smallLayblock98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,smallLayblock97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,smallLayblock96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,smallLayblock95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,smallLayblock94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,smallLayblock93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,smallLayblock92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,smallLayblock91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,smallLayblock90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,smallLayblock89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,smallLayblock88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,smallLayblock87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,smallLayblock86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,smallLayblock85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,smallLayblock84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,smallLayblock83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,smallLayblock82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,smallLayblock81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,smallLayblock80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,smallLayblock79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,smallLayblock78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,smallLayblock77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,smallLayblock76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,smallLayblock75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,smallLayblock74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,smallLayblock73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,smallLayblock72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,smallLayblock71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,smallLayblock70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,smallLayblock69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,smallLayblock68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,smallLayblock67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,smallLayblock66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,smallLayblock65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,smallLayblock64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,smallLayblock63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,smallLayblock62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,smallLayblock61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,smallLayblock60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,smallLayblock59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,smallLayblock58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,smallLayblock57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,smallLayblock56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,smallLayblock55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,smallLayblock54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,smallLayblock53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,smallLayblock52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,smallLayblock51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,smallLayblock50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,smallLayblock49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,smallLayblock48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,smallLayblock47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,smallLayblock46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,smallLayblock45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,smallLayblock44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,smallLayblock43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,smallLayblock42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,smallLayblock41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,smallLayblock40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,smallLayblock39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,smallLayblock38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,smallLayblock37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,smallLayblock36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,smallLayblock35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,smallLayblock34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,smallLayblock33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,smallLayblock32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,smallLayblock31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,smallLayblock30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,smallLayblock29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,smallLayblock28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,smallLayblock27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,smallLayblock26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,smallLayblock25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,smallLayblock24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,smallLayblock23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,smallLayblock22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,smallLayblock21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,smallLayblock20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,smallLayblock19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,smallLayblock18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,smallLayblock17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,smallLayblock16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,smallLayblock15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,smallLayblock14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,smallLayblock13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,smallLayblock12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,smallLayblock11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,smallLayblock10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,smallLayblock9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,smallLayblock8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,smallLayblock7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,smallLayblock6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,smallLayblock5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,smallLayblock4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,smallLayblock3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,smallLayblock2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,smallLayblock1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,smallLayblock0]
  rfl

end
end Koala6971.TrimBank
