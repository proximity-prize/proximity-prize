import ProximityPrize.SubmissionLower.Layer6971LayerPhysical
import ProximityPrize.SubmissionLower.Layer6971MomentLinear

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def seedBody6789 (q : ℕ) := LayerCard.charge (Bank.first).box (6789+2300-3050) q (LayerCard.center (Bank.first).box (6789+2300-3050) q)*(16801+(6789-q))
private theorem seedLay6789block0 : sumN (fun q => seedBody6789 (0+q)) 56=4358090239272 := by decide +kernel
private theorem seedLay6789block1 : sumN (fun q => seedBody6789 (56+q)) 56=29307063334248 := by decide +kernel
private theorem seedLay6789block2 : sumN (fun q => seedBody6789 (112+q)) 56=77963555255208 := by decide +kernel
private theorem seedLay6789block3 : sumN (fun q => seedBody6789 (168+q)) 56=149466654222312 := by decide +kernel
private theorem seedLay6789block4 : sumN (fun q => seedBody6789 (224+q)) 56=242962057237032 := by decide +kernel
private theorem seedLay6789block5 : sumN (fun q => seedBody6789 (280+q)) 56=357602070082152 := by decide +kernel
private theorem seedLay6789block6 : sumN (fun q => seedBody6789 (336+q)) 56=492545607321768 := by decide +kernel
private theorem seedLay6789block7 : sumN (fun q => seedBody6789 (392+q)) 56=646958192301288 := by decide +kernel
private theorem seedLay6789block8 : sumN (fun q => seedBody6789 (448+q)) 56=820011957147432 := by decide +kernel
private theorem seedLay6789block9 : sumN (fun q => seedBody6789 (504+q)) 56=1010885642768232 := by decide +kernel
private theorem seedLay6789block10 : sumN (fun q => seedBody6789 (560+q)) 56=1218764598853032 := by decide +kernel
private theorem seedLay6789block11 : sumN (fun q => seedBody6789 (616+q)) 56=1442840783872488 := by decide +kernel
private theorem seedLay6789block12 : sumN (fun q => seedBody6789 (672+q)) 56=1682312765078568 := by decide +kernel
private theorem seedLay6789block13 : sumN (fun q => seedBody6789 (728+q)) 56=1936385718504552 := by decide +kernel
private theorem seedLay6789block14 : sumN (fun q => seedBody6789 (784+q)) 56=2204271428965032 := by decide +kernel
private theorem seedLay6789block15 : sumN (fun q => seedBody6789 (840+q)) 56=2485188290055912 := by decide +kernel
private theorem seedLay6789block16 : sumN (fun q => seedBody6789 (896+q)) 56=2778361304154408 := by decide +kernel
private theorem seedLay6789block17 : sumN (fun q => seedBody6789 (952+q)) 56=3083022082419048 := by decide +kernel
private theorem seedLay6789block18 : sumN (fun q => seedBody6789 (1008+q)) 56=3398408844789672 := by decide +kernel
private theorem seedLay6789block19 : sumN (fun q => seedBody6789 (1064+q)) 56=3723766419987432 := by decide +kernel
private theorem seedLay6789block20 : sumN (fun q => seedBody6789 (1120+q)) 56=4057707482287872 := by decide +kernel
private theorem seedLay6789block21 : sumN (fun q => seedBody6789 (1176+q)) 56=4382190370069680 := by decide +kernel
private theorem seedLay6789block22 : sumN (fun q => seedBody6789 (1232+q)) 56=4678419252114608 := by decide +kernel
private theorem seedLay6789block23 : sumN (fun q => seedBody6789 (1288+q)) 56=4946266757411504 := by decide +kernel
private theorem seedLay6789block24 : sumN (fun q => seedBody6789 (1344+q)) 56=5186590847391408 := by decide +kernel
private theorem seedLay6789block25 : sumN (fun q => seedBody6789 (1400+q)) 56=5400242874704048 := by decide +kernel
private theorem seedLay6789block26 : sumN (fun q => seedBody6789 (1456+q)) 56=5588067583217840 := by decide +kernel
private theorem seedLay6789block27 : sumN (fun q => seedBody6789 (1512+q)) 56=5750903108019888 := by decide +kernel
private theorem seedLay6789block28 : sumN (fun q => seedBody6789 (1568+q)) 56=5889580975415984 := by decide +kernel
private theorem seedLay6789block29 : sumN (fun q => seedBody6789 (1624+q)) 56=6004926102930608 := by decide +kernel
private theorem seedLay6789block30 : sumN (fun q => seedBody6789 (1680+q)) 56=6097756799306928 := by decide +kernel
private theorem seedLay6789block31 : sumN (fun q => seedBody6789 (1736+q)) 56=6168884764506800 := by decide +kernel
private theorem seedLay6789block32 : sumN (fun q => seedBody6789 (1792+q)) 56=6219115089710768 := by decide +kernel
private theorem seedLay6789block33 : sumN (fun q => seedBody6789 (1848+q)) 56=6249246257318064 := by decide +kernel
private theorem seedLay6789block34 : sumN (fun q => seedBody6789 (1904+q)) 56=6260070140946608 := by decide +kernel
private theorem seedLay6789block35 : sumN (fun q => seedBody6789 (1960+q)) 56=6252372005433008 := by decide +kernel
private theorem seedLay6789block36 : sumN (fun q => seedBody6789 (2016+q)) 56=6226930506832560 := by decide +kernel
private theorem seedLay6789block37 : sumN (fun q => seedBody6789 (2072+q)) 56=6184517692419248 := by decide +kernel
private theorem seedLay6789block38 : sumN (fun q => seedBody6789 (2128+q)) 56=6125899000685744 := by decide +kernel
private theorem seedLay6789block39 : sumN (fun q => seedBody6789 (2184+q)) 56=6051833261343408 := by decide +kernel
private theorem seedLay6789block40 : sumN (fun q => seedBody6789 (2240+q)) 56=5963072695322288 := by decide +kernel
private theorem seedLay6789block41 : sumN (fun q => seedBody6789 (2296+q)) 56=5862100749049040 := by decide +kernel
private theorem seedLay6789block42 : sumN (fun q => seedBody6789 (2352+q)) 56=5758545382961616 := by decide +kernel
private theorem seedLay6789block43 : sumN (fun q => seedBody6789 (2408+q)) 56=5655453735685712 := by decide +kernel
private theorem seedLay6789block44 : sumN (fun q => seedBody6789 (2464+q)) 56=5552827400914640 := by decide +kernel
private theorem seedLay6789block45 : sumN (fun q => seedBody6789 (2520+q)) 56=5450666378648400 := by decide +kernel
private theorem seedLay6789block46 : sumN (fun q => seedBody6789 (2576+q)) 56=5348970668886992 := by decide +kernel
private theorem seedLay6789block47 : sumN (fun q => seedBody6789 (2632+q)) 56=5247740271630416 := by decide +kernel
private theorem seedLay6789block48 : sumN (fun q => seedBody6789 (2688+q)) 56=5146975186878672 := by decide +kernel
private theorem seedLay6789block49 : sumN (fun q => seedBody6789 (2744+q)) 56=5046675414631760 := by decide +kernel
private theorem seedLay6789block50 : sumN (fun q => seedBody6789 (2800+q)) 56=4946840954889680 := by decide +kernel
private theorem seedLay6789block51 : sumN (fun q => seedBody6789 (2856+q)) 56=4847471807652432 := by decide +kernel
private theorem seedLay6789block52 : sumN (fun q => seedBody6789 (2912+q)) 56=4748567972920016 := by decide +kernel
private theorem seedLay6789block53 : sumN (fun q => seedBody6789 (2968+q)) 56=4650129450692432 := by decide +kernel
private theorem seedLay6789block54 : sumN (fun q => seedBody6789 (3024+q)) 56=4552156240969680 := by decide +kernel
private theorem seedLay6789block55 : sumN (fun q => seedBody6789 (3080+q)) 56=4454648343751760 := by decide +kernel
private theorem seedLay6789block56 : sumN (fun q => seedBody6789 (3136+q)) 56=4357605759038672 := by decide +kernel
private theorem seedLay6789block57 : sumN (fun q => seedBody6789 (3192+q)) 56=4261028486830416 := by decide +kernel
private theorem seedLay6789block58 : sumN (fun q => seedBody6789 (3248+q)) 56=4164916527126992 := by decide +kernel
private theorem seedLay6789block59 : sumN (fun q => seedBody6789 (3304+q)) 56=4069269879928400 := by decide +kernel
private theorem seedLay6789block60 : sumN (fun q => seedBody6789 (3360+q)) 56=3974088545234640 := by decide +kernel
private theorem seedLay6789block61 : sumN (fun q => seedBody6789 (3416+q)) 56=3879372523045712 := by decide +kernel
private theorem seedLay6789block62 : sumN (fun q => seedBody6789 (3472+q)) 56=3785121813361616 := by decide +kernel
private theorem seedLay6789block63 : sumN (fun q => seedBody6789 (3528+q)) 56=3691336416182352 := by decide +kernel
private theorem seedLay6789block64 : sumN (fun q => seedBody6789 (3584+q)) 56=3598016331507920 := by decide +kernel
private theorem seedLay6789block65 : sumN (fun q => seedBody6789 (3640+q)) 56=3505161559338320 := by decide +kernel
private theorem seedLay6789block66 : sumN (fun q => seedBody6789 (3696+q)) 56=3412772115229120 := by decide +kernel
private theorem seedLay6789block67 : sumN (fun q => seedBody6789 (3752+q)) 56=3320857830376863 := by decide +kernel
private theorem seedLay6789block68 : sumN (fun q => seedBody6789 (3808+q)) 56=3229481040580579 := by decide +kernel
private theorem seedLay6789block69 : sumN (fun q => seedBody6789 (3864+q)) 56=3138728507326949 := by decide +kernel
private theorem seedLay6789block70 : sumN (fun q => seedBody6789 (3920+q)) 56=3048681560495771 := by decide +kernel
private theorem seedLay6789block71 : sumN (fun q => seedBody6789 (3976+q)) 56=2959415329117441 := by decide +kernel
private theorem seedLay6789block72 : sumN (fun q => seedBody6789 (4032+q)) 56=2870999427238885 := by decide +kernel
private theorem seedLay6789block73 : sumN (fun q => seedBody6789 (4088+q)) 56=2783498298171749 := by decide +kernel
private theorem seedLay6789block74 : sumN (fun q => seedBody6789 (4144+q)) 56=2696971739177302 := by decide +kernel
private theorem seedLay6789block75 : sumN (fun q => seedBody6789 (4200+q)) 56=2611475169558857 := by decide +kernel
private theorem seedLay6789block76 : sumN (fun q => seedBody6789 (4256+q)) 56=2527060018383998 := by decide +kernel
private theorem seedLay6789block77 : sumN (fun q => seedBody6789 (4312+q)) 56=2443773955247874 := by decide +kernel
private theorem seedLay6789block78 : sumN (fun q => seedBody6789 (4368+q)) 56=2361661151452389 := by decide +kernel
private theorem seedLay6789block79 : sumN (fun q => seedBody6789 (4424+q)) 56=2280762504518026 := by decide +kernel
private theorem seedLay6789block80 : sumN (fun q => seedBody6789 (4480+q)) 56=2201115826224367 := by decide +kernel
private theorem seedLay6789block81 : sumN (fun q => seedBody6789 (4536+q)) 56=2122756022665836 := by decide +kernel
private theorem seedLay6789block82 : sumN (fun q => seedBody6789 (4592+q)) 56=2045715250768712 := by decide +kernel
private theorem seedLay6789block83 : sumN (fun q => seedBody6789 (4648+q)) 56=1970023068704924 := by decide +kernel
private theorem seedLay6789block84 : sumN (fun q => seedBody6789 (4704+q)) 56=1895706554817589 := by decide +kernel
private theorem seedLay6789block85 : sumN (fun q => seedBody6789 (4760+q)) 56=1822790434242894 := by decide +kernel
private theorem seedLay6789block86 : sumN (fun q => seedBody6789 (4816+q)) 56=1751297197804776 := by decide +kernel
private theorem seedLay6789block87 : sumN (fun q => seedBody6789 (4872+q)) 56=1681247179582738 := by decide +kernel
private theorem seedLay6789block88 : sumN (fun q => seedBody6789 (4928+q)) 56=1612658666358198 := by decide +kernel
private theorem seedLay6789block89 : sumN (fun q => seedBody6789 (4984+q)) 56=1545547969550044 := by decide +kernel
private theorem seedLay6789block90 : sumN (fun q => seedBody6789 (5040+q)) 56=1479929535564171 := by decide +kernel
private theorem seedLay6789block91 : sumN (fun q => seedBody6789 (5096+q)) 56=1415815954721811 := by decide +kernel
private theorem seedLay6789block92 : sumN (fun q => seedBody6789 (5152+q)) 56=1353218091590262 := by decide +kernel
private theorem seedLay6789block93 : sumN (fun q => seedBody6789 (5208+q)) 56=1292145117566222 := by decide +kernel
private theorem seedLay6789block94 : sumN (fun q => seedBody6789 (5264+q)) 56=1232604564735770 := by decide +kernel
private theorem seedLay6789block95 : sumN (fun q => seedBody6789 (5320+q)) 56=1174602396987685 := by decide +kernel
private theorem seedLay6789block96 : sumN (fun q => seedBody6789 (5376+q)) 56=1118143044161481 := by decide +kernel
private theorem seedLay6789block97 : sumN (fun q => seedBody6789 (5432+q)) 56=1063229446557461 := by decide +kernel
private theorem seedLay6789block98 : sumN (fun q => seedBody6789 (5488+q)) 56=1009863124170186 := by decide +kernel
private theorem seedLay6789block99 : sumN (fun q => seedBody6789 (5544+q)) 56=958044186110324 := by decide +kernel
private theorem seedLay6789block100 : sumN (fun q => seedBody6789 (5600+q)) 56=907771378993061 := by decide +kernel
private theorem seedLay6789block101 : sumN (fun q => seedBody6789 (5656+q)) 56=859042136350582 := by decide +kernel
private theorem seedLay6789block102 : sumN (fun q => seedBody6789 (5712+q)) 56=811852586919104 := by decide +kernel
private theorem seedLay6789block103 : sumN (fun q => seedBody6789 (5768+q)) 56=766197597222031 := by decide +kernel
private theorem seedLay6789block104 : sumN (fun q => seedBody6789 (5824+q)) 56=722070811915779 := by decide +kernel
private theorem seedLay6789block105 : sumN (fun q => seedBody6789 (5880+q)) 56=679464660114703 := by decide +kernel
private theorem seedLay6789block106 : sumN (fun q => seedBody6789 (5936+q)) 56=638370391263620 := by decide +kernel
private theorem seedLay6789block107 : sumN (fun q => seedBody6789 (5992+q)) 56=598778067922979 := by decide +kernel
private theorem seedLay6789block108 : sumN (fun q => seedBody6789 (6048+q)) 56=560676685537891 := by decide +kernel
private theorem seedLay6789block109 : sumN (fun q => seedBody6789 (6104+q)) 56=524054036070509 := by decide +kernel
private theorem seedLay6789block110 : sumN (fun q => seedBody6789 (6160+q)) 56=488896860138594 := by decide +kernel
private theorem seedLay6789block111 : sumN (fun q => seedBody6789 (6216+q)) 56=455190781458298 := by decide +kernel
private theorem seedLay6789block112 : sumN (fun q => seedBody6789 (6272+q)) 56=422920384059997 := by decide +kernel
private theorem seedLay6789block113 : sumN (fun q => seedBody6789 (6328+q)) 56=392069160677801 := by decide +kernel
private theorem seedLay6789block114 : sumN (fun q => seedBody6789 (6384+q)) 56=362619581356002 := by decide +kernel
private theorem seedLay6789block115 : sumN (fun q => seedBody6789 (6440+q)) 56=334553055552047 := by decide +kernel
private theorem seedLay6789block116 : sumN (fun q => seedBody6789 (6496+q)) 56=307849979027131 := by decide +kernel
private theorem seedLay6789block117 : sumN (fun q => seedBody6789 (6552+q)) 56=282489711403178 := by decide +kernel
private theorem seedLay6789block118 : sumN (fun q => seedBody6789 (6608+q)) 56=258450595940909 := by decide +kernel
private theorem seedLay6789block119 : sumN (fun q => seedBody6789 (6664+q)) 56=235709965744056 := by decide +kernel
private theorem seedLay6789block120 : sumN (fun q => seedBody6789 (6720+q)) 56=214244118239949 := by decide +kernel
private theorem seedLay6789block121 : sumN (fun q => seedBody6789 (6776+q)) 14=50354045353664 := by decide +kernel
theorem seedFee6789 : LayerCard.cost (Bank.first).box 3050 16800 = 345331883366759379 := by
  change sumN seedBody6789 6790 = _
  rw [show (6790:ℕ)=6776+14 by decide,sumN_add,seedLay6789block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,seedLay6789block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,seedLay6789block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,seedLay6789block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,seedLay6789block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,seedLay6789block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,seedLay6789block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,seedLay6789block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,seedLay6789block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,seedLay6789block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,seedLay6789block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,seedLay6789block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,seedLay6789block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,seedLay6789block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,seedLay6789block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,seedLay6789block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,seedLay6789block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,seedLay6789block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,seedLay6789block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,seedLay6789block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,seedLay6789block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,seedLay6789block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,seedLay6789block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,seedLay6789block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,seedLay6789block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,seedLay6789block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,seedLay6789block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,seedLay6789block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,seedLay6789block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,seedLay6789block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,seedLay6789block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,seedLay6789block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,seedLay6789block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,seedLay6789block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,seedLay6789block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,seedLay6789block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,seedLay6789block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,seedLay6789block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,seedLay6789block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,seedLay6789block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,seedLay6789block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,seedLay6789block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,seedLay6789block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,seedLay6789block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,seedLay6789block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,seedLay6789block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,seedLay6789block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,seedLay6789block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,seedLay6789block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,seedLay6789block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,seedLay6789block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,seedLay6789block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,seedLay6789block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,seedLay6789block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,seedLay6789block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,seedLay6789block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,seedLay6789block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,seedLay6789block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,seedLay6789block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,seedLay6789block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,seedLay6789block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,seedLay6789block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,seedLay6789block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,seedLay6789block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,seedLay6789block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,seedLay6789block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,seedLay6789block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,seedLay6789block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,seedLay6789block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,seedLay6789block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,seedLay6789block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,seedLay6789block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,seedLay6789block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,seedLay6789block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,seedLay6789block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,seedLay6789block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,seedLay6789block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,seedLay6789block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,seedLay6789block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,seedLay6789block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,seedLay6789block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,seedLay6789block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,seedLay6789block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,seedLay6789block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,seedLay6789block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,seedLay6789block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,seedLay6789block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,seedLay6789block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,seedLay6789block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,seedLay6789block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,seedLay6789block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,seedLay6789block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,seedLay6789block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,seedLay6789block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,seedLay6789block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,seedLay6789block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,seedLay6789block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,seedLay6789block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,seedLay6789block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,seedLay6789block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,seedLay6789block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,seedLay6789block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,seedLay6789block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,seedLay6789block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,seedLay6789block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,seedLay6789block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,seedLay6789block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,seedLay6789block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,seedLay6789block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,seedLay6789block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,seedLay6789block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,seedLay6789block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,seedLay6789block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,seedLay6789block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,seedLay6789block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,seedLay6789block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,seedLay6789block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,seedLay6789block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,seedLay6789block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,seedLay6789block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,seedLay6789block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,seedLay6789block0]
  rfl

end
end Koala6971.TrimBank
