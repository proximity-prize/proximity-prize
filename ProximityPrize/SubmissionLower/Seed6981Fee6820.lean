import ProximityPrize.SubmissionLower.Layer6971LayerPhysical
import ProximityPrize.SubmissionLower.Layer6971MomentLinear

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def seedBody6820 (q : ℕ) := LayerCard.charge (Bank.second).box (6820+2300-2490) q (LayerCard.center (Bank.second).box (6820+2300-2490) q)*(28801+(6820-q))
private theorem seedLay6820block0 : sumN (fun q => seedBody6820 (0+q)) 56=7233454811772 := by decide +kernel
private theorem seedLay6820block1 : sumN (fun q => seedBody6820 (56+q)) 56=48712236589212 := by decide +kernel
private theorem seedLay6820block2 : sumN (fun q => seedBody6820 (112+q)) 56=129793109864124 := by decide +kernel
private theorem seedLay6820block3 : sumN (fun q => seedBody6820 (168+q)) 56=249242769831132 := by decide +kernel
private theorem seedLay6820block4 : sumN (fun q => seedBody6820 (224+q)) 56=405834520466172 := by decide +kernel
private theorem seedLay6820block5 : sumN (fun q => seedBody6820 (280+q)) 56=598348274526492 := by decide +kernel
private theorem seedLay6820block6 : sumN (fun q => seedBody6820 (336+q)) 56=825570553550652 := by decide +kernel
private theorem seedLay6820block7 : sumN (fun q => seedBody6820 (392+q)) 56=1086294487858524 := by decide +kernel
private theorem seedLay6820block8 : sumN (fun q => seedBody6820 (448+q)) 56=1379319816551292 := by decide +kernel
private theorem seedLay6820block9 : sumN (fun q => seedBody6820 (504+q)) 56=1703452887511452 := by decide +kernel
private theorem seedLay6820block10 : sumN (fun q => seedBody6820 (560+q)) 56=2057506657402812 := by decide +kernel
private theorem seedLay6820block11 : sumN (fun q => seedBody6820 (616+q)) 56=2440300691670492 := by decide +kernel
private theorem seedLay6820block12 : sumN (fun q => seedBody6820 (672+q)) 56=2850661164540924 := by decide +kernel
private theorem seedLay6820block13 : sumN (fun q => seedBody6820 (728+q)) 56=3287420859021852 := by decide +kernel
private theorem seedLay6820block14 : sumN (fun q => seedBody6820 (784+q)) 56=3749419166902332 := by decide +kernel
private theorem seedLay6820block15 : sumN (fun q => seedBody6820 (840+q)) 56=4235502088752732 := by decide +kernel
private theorem seedLay6820block16 : sumN (fun q => seedBody6820 (896+q)) 56=4744522233924732 := by decide +kernel
private theorem seedLay6820block17 : sumN (fun q => seedBody6820 (952+q)) 56=5275338820551324 := by decide +kernel
private theorem seedLay6820block18 : sumN (fun q => seedBody6820 (1008+q)) 56=5826817675546812 := by decide +kernel
private theorem seedLay6820block19 : sumN (fun q => seedBody6820 (1064+q)) 56=6397831234606812 := by decide +kernel
private theorem seedLay6820block20 : sumN (fun q => seedBody6820 (1120+q)) 56=6986157909184632 := by decide +kernel
private theorem seedLay6820block21 : sumN (fun q => seedBody6820 (1176+q)) 56=7560820144298988 := by decide +kernel
private theorem seedLay6820block22 : sumN (fun q => seedBody6820 (1232+q)) 56=8089290864527628 := by decide +kernel
private theorem seedLay6820block23 : sumN (fun q => seedBody6820 (1288+q)) 56=8571100546673196 := by decide +kernel
private theorem seedLay6820block24 : sumN (fun q => seedBody6820 (1344+q)) 56=9007479545192268 := by decide +kernel
private theorem seedLay6820block25 : sumN (fun q => seedBody6820 (1400+q)) 56=9399651605760108 := by decide +kernel
private theorem seedLay6820block26 : sumN (fun q => seedBody6820 (1456+q)) 56=9748833865270668 := by decide +kernel
private theorem seedLay6820block27 : sumN (fun q => seedBody6820 (1512+q)) 56=10056236851836588 := by decide +kernel
private theorem seedLay6820block28 : sumN (fun q => seedBody6820 (1568+q)) 56=10323064484789196 := by decide +kernel
private theorem seedLay6820block29 : sumN (fun q => seedBody6820 (1624+q)) 56=10550514074678508 := by decide +kernel
private theorem seedLay6820block30 : sumN (fun q => seedBody6820 (1680+q)) 56=10739776323273228 := by decide +kernel
private theorem seedLay6820block31 : sumN (fun q => seedBody6820 (1736+q)) 56=10892035323560748 := by decide +kernel
private theorem seedLay6820block32 : sumN (fun q => seedBody6820 (1792+q)) 56=11008468559747148 := by decide +kernel
private theorem seedLay6820block33 : sumN (fun q => seedBody6820 (1848+q)) 56=11090246907257196 := by decide +kernel
private theorem seedLay6820block34 : sumN (fun q => seedBody6820 (1904+q)) 56=11138534632734348 := by decide +kernel
private theorem seedLay6820block35 : sumN (fun q => seedBody6820 (1960+q)) 56=11154489394040748 := by decide +kernel
private theorem seedLay6820block36 : sumN (fun q => seedBody6820 (2016+q)) 56=11139262240257228 := by decide +kernel
private theorem seedLay6820block37 : sumN (fun q => seedBody6820 (2072+q)) 56=11093997611683308 := by decide +kernel
private theorem seedLay6820block38 : sumN (fun q => seedBody6820 (2128+q)) 56=11019833339837196 := by decide +kernel
private theorem seedLay6820block39 : sumN (fun q => seedBody6820 (2184+q)) 56=10917900647455788 := by decide +kernel
private theorem seedLay6820block40 : sumN (fun q => seedBody6820 (2240+q)) 56=10789324148494668 := by decide +kernel
private theorem seedLay6820block41 : sumN (fun q => seedBody6820 (2296+q)) 56=10638378226542778 := by decide +kernel
private theorem seedLay6820block42 : sumN (fun q => seedBody6820 (2352+q)) 56=10482385097343992 := by decide +kernel
private theorem seedLay6820block43 : sumN (fun q => seedBody6820 (2408+q)) 56=10326854392603896 := by decide +kernel
private theorem seedLay6820block44 : sumN (fun q => seedBody6820 (2464+q)) 56=10171789000368632 := by decide +kernel
private theorem seedLay6820block45 : sumN (fun q => seedBody6820 (2520+q)) 56=10017188920638200 := by decide +kernel
private theorem seedLay6820block46 : sumN (fun q => seedBody6820 (2576+q)) 56=9863054153412600 := by decide +kernel
private theorem seedLay6820block47 : sumN (fun q => seedBody6820 (2632+q)) 56=9709384698691832 := by decide +kernel
private theorem seedLay6820block48 : sumN (fun q => seedBody6820 (2688+q)) 56=9556180556475896 := by decide +kernel
private theorem seedLay6820block49 : sumN (fun q => seedBody6820 (2744+q)) 56=9403441726764792 := by decide +kernel
private theorem seedLay6820block50 : sumN (fun q => seedBody6820 (2800+q)) 56=9251168209558520 := by decide +kernel
private theorem seedLay6820block51 : sumN (fun q => seedBody6820 (2856+q)) 56=9099360004857080 := by decide +kernel
private theorem seedLay6820block52 : sumN (fun q => seedBody6820 (2912+q)) 56=8948017112660472 := by decide +kernel
private theorem seedLay6820block53 : sumN (fun q => seedBody6820 (2968+q)) 56=8797139532968696 := by decide +kernel
private theorem seedLay6820block54 : sumN (fun q => seedBody6820 (3024+q)) 56=8646727265781752 := by decide +kernel
private theorem seedLay6820block55 : sumN (fun q => seedBody6820 (3080+q)) 56=8496780311099640 := by decide +kernel
private theorem seedLay6820block56 : sumN (fun q => seedBody6820 (3136+q)) 56=8347298668922360 := by decide +kernel
private theorem seedLay6820block57 : sumN (fun q => seedBody6820 (3192+q)) 56=8198282339249912 := by decide +kernel
private theorem seedLay6820block58 : sumN (fun q => seedBody6820 (3248+q)) 56=8049731322082296 := by decide +kernel
private theorem seedLay6820block59 : sumN (fun q => seedBody6820 (3304+q)) 56=7901645617419512 := by decide +kernel
private theorem seedLay6820block60 : sumN (fun q => seedBody6820 (3360+q)) 56=7754025225261560 := by decide +kernel
private theorem seedLay6820block61 : sumN (fun q => seedBody6820 (3416+q)) 56=7606870145608440 := by decide +kernel
private theorem seedLay6820block62 : sumN (fun q => seedBody6820 (3472+q)) 56=7460180378460152 := by decide +kernel
private theorem seedLay6820block63 : sumN (fun q => seedBody6820 (3528+q)) 56=7313955923816696 := by decide +kernel
private theorem seedLay6820block64 : sumN (fun q => seedBody6820 (3584+q)) 56=7168196781678072 := by decide +kernel
private theorem seedLay6820block65 : sumN (fun q => seedBody6820 (3640+q)) 56=7022902952044280 := by decide +kernel
private theorem seedLay6820block66 : sumN (fun q => seedBody6820 (3696+q)) 56=6878074434915320 := by decide +kernel
private theorem seedLay6820block67 : sumN (fun q => seedBody6820 (3752+q)) 56=6733711230291192 := by decide +kernel
private theorem seedLay6820block68 : sumN (fun q => seedBody6820 (3808+q)) 56=6589813338171896 := by decide +kernel
private theorem seedLay6820block69 : sumN (fun q => seedBody6820 (3864+q)) 56=6446380758557432 := by decide +kernel
private theorem seedLay6820block70 : sumN (fun q => seedBody6820 (3920+q)) 56=6303413491447800 := by decide +kernel
private theorem seedLay6820block71 : sumN (fun q => seedBody6820 (3976+q)) 56=6160911536843000 := by decide +kernel
private theorem seedLay6820block72 : sumN (fun q => seedBody6820 (4032+q)) 56=6018874894743032 := by decide +kernel
private theorem seedLay6820block73 : sumN (fun q => seedBody6820 (4088+q)) 56=5877303565147896 := by decide +kernel
private theorem seedLay6820block74 : sumN (fun q => seedBody6820 (4144+q)) 56=5736197548057592 := by decide +kernel
private theorem seedLay6820block75 : sumN (fun q => seedBody6820 (4200+q)) 56=5595556843472120 := by decide +kernel
private theorem seedLay6820block76 : sumN (fun q => seedBody6820 (4256+q)) 56=5455381451391480 := by decide +kernel
private theorem seedLay6820block77 : sumN (fun q => seedBody6820 (4312+q)) 56=5315672874546116 := by decide +kernel
private theorem seedLay6820block78 : sumN (fun q => seedBody6820 (4368+q)) 56=5176477624537487 := by decide +kernel
private theorem seedLay6820block79 : sumN (fun q => seedBody6820 (4424+q)) 56=5037923458069664 := by decide +kernel
private theorem seedLay6820block80 : sumN (fun q => seedBody6820 (4480+q)) 56=4900145109873784 := by decide +kernel
private theorem seedLay6820block81 : sumN (fun q => seedBody6820 (4536+q)) 56=4763267841424894 := by decide +kernel
private theorem seedLay6820block82 : sumN (fun q => seedBody6820 (4592+q)) 56=4627408111875585 := by decide +kernel
private theorem seedLay6820block83 : sumN (fun q => seedBody6820 (4648+q)) 56=4492674368159894 := by decide +kernel
private theorem seedLay6820block84 : sumN (fun q => seedBody6820 (4704+q)) 56=4359167723912741 := by decide +kernel
private theorem seedLay6820block85 : sumN (fun q => seedBody6820 (4760+q)) 56=4226982540310629 := by decide +kernel
private theorem seedLay6820block86 : sumN (fun q => seedBody6820 (4816+q)) 56=4096206923153969 := by decide +kernel
private theorem seedLay6820block87 : sumN (fun q => seedBody6820 (4872+q)) 56=3966923200890917 := by decide +kernel
private theorem seedLay6820block88 : sumN (fun q => seedBody6820 (4928+q)) 56=3839208250966349 := by decide +kernel
private theorem seedLay6820block89 : sumN (fun q => seedBody6820 (4984+q)) 56=3713133924915540 := by decide +kernel
private theorem seedLay6820block90 : sumN (fun q => seedBody6820 (5040+q)) 56=3588767295748982 := by decide +kernel
private theorem seedLay6820block91 : sumN (fun q => seedBody6820 (5096+q)) 56=3466170959089843 := by decide +kernel
private theorem seedLay6820block92 : sumN (fun q => seedBody6820 (5152+q)) 56=3345403284472718 := by decide +kernel
private theorem seedLay6820block93 : sumN (fun q => seedBody6820 (5208+q)) 56=3226518643954549 := by decide +kernel
private theorem seedLay6820block94 : sumN (fun q => seedBody6820 (5264+q)) 56=3109567566789582 := by decide +kernel
private theorem seedLay6820block95 : sumN (fun q => seedBody6820 (5320+q)) 56=2994596993918822 := by decide +kernel
private theorem seedLay6820block96 : sumN (fun q => seedBody6820 (5376+q)) 56=2881650396345814 := by decide +kernel
private theorem seedLay6820block97 : sumN (fun q => seedBody6820 (5432+q)) 56=2770767928232170 := by decide +kernel
private theorem seedLay6820block98 : sumN (fun q => seedBody6820 (5488+q)) 56=2661986596577794 := by decide +kernel
private theorem seedLay6820block99 : sumN (fun q => seedBody6820 (5544+q)) 56=2555340345724698 := by decide +kernel
private theorem seedLay6820block100 : sumN (fun q => seedBody6820 (5600+q)) 56=2450860219178935 := by decide +kernel
private theorem seedLay6820block101 : sumN (fun q => seedBody6820 (5656+q)) 56=2348574422766484 := by decide +kernel
private theorem seedLay6820block102 : sumN (fun q => seedBody6820 (5712+q)) 56=2248508451311050 := by decide +kernel
private theorem seedLay6820block103 : sumN (fun q => seedBody6820 (5768+q)) 56=2150685165853933 := by decide +kernel
private theorem seedLay6820block104 : sumN (fun q => seedBody6820 (5824+q)) 56=2055124898487091 := by decide +kernel
private theorem seedLay6820block105 : sumN (fun q => seedBody6820 (5880+q)) 56=1961845494652506 := by decide +kernel
private theorem seedLay6820block106 : sumN (fun q => seedBody6820 (5936+q)) 56=1870862408118326 := by decide +kernel
private theorem seedLay6820block107 : sumN (fun q => seedBody6820 (5992+q)) 56=1782188767638889 := by decide +kernel
private theorem seedLay6820block108 : sumN (fun q => seedBody6820 (6048+q)) 56=1695835420150688 := by decide +kernel
private theorem seedLay6820block109 : sumN (fun q => seedBody6820 (6104+q)) 56=1611811019626496 := by decide +kernel
private theorem seedLay6820block110 : sumN (fun q => seedBody6820 (6160+q)) 56=1530122034873808 := by decide +kernel
private theorem seedLay6820block111 : sumN (fun q => seedBody6820 (6216+q)) 56=1450772823998495 := by decide +kernel
private theorem seedLay6820block112 : sumN (fun q => seedBody6820 (6272+q)) 56=1373765695406987 := by decide +kernel
private theorem seedLay6820block113 : sumN (fun q => seedBody6820 (6328+q)) 56=1299100891394036 := by decide +kernel
private theorem seedLay6820block114 : sumN (fun q => seedBody6820 (6384+q)) 56=1226776687171466 := by decide +kernel
private theorem seedLay6820block115 : sumN (fun q => seedBody6820 (6440+q)) 56=1156789393778089 := by decide +kernel
private theorem seedLay6820block116 : sumN (fun q => seedBody6820 (6496+q)) 56=1089133377729560 := by decide +kernel
private theorem seedLay6820block117 : sumN (fun q => seedBody6820 (6552+q)) 56=1023801117142911 := by decide +kernel
private theorem seedLay6820block118 : sumN (fun q => seedBody6820 (6608+q)) 56=960783175981055 := by decide +kernel
private theorem seedLay6820block119 : sumN (fun q => seedBody6820 (6664+q)) 56=900068374017339 := by decide +kernel
private theorem seedLay6820block120 : sumN (fun q => seedBody6820 (6720+q)) 56=841643531303213 := by decide +kernel
private theorem seedLay6820block121 : sumN (fun q => seedBody6820 (6776+q)) 45=635524399377526 := by decide +kernel
theorem seedFee6820 : LayerCard.cost (Bank.second).box 2490 28800 = 669383239115837274 := by
  change sumN seedBody6820 6821 = _
  rw [show (6821:ℕ)=6776+45 by decide,sumN_add,seedLay6820block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,seedLay6820block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,seedLay6820block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,seedLay6820block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,seedLay6820block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,seedLay6820block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,seedLay6820block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,seedLay6820block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,seedLay6820block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,seedLay6820block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,seedLay6820block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,seedLay6820block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,seedLay6820block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,seedLay6820block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,seedLay6820block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,seedLay6820block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,seedLay6820block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,seedLay6820block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,seedLay6820block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,seedLay6820block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,seedLay6820block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,seedLay6820block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,seedLay6820block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,seedLay6820block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,seedLay6820block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,seedLay6820block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,seedLay6820block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,seedLay6820block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,seedLay6820block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,seedLay6820block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,seedLay6820block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,seedLay6820block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,seedLay6820block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,seedLay6820block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,seedLay6820block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,seedLay6820block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,seedLay6820block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,seedLay6820block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,seedLay6820block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,seedLay6820block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,seedLay6820block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,seedLay6820block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,seedLay6820block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,seedLay6820block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,seedLay6820block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,seedLay6820block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,seedLay6820block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,seedLay6820block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,seedLay6820block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,seedLay6820block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,seedLay6820block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,seedLay6820block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,seedLay6820block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,seedLay6820block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,seedLay6820block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,seedLay6820block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,seedLay6820block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,seedLay6820block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,seedLay6820block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,seedLay6820block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,seedLay6820block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,seedLay6820block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,seedLay6820block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,seedLay6820block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,seedLay6820block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,seedLay6820block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,seedLay6820block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,seedLay6820block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,seedLay6820block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,seedLay6820block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,seedLay6820block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,seedLay6820block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,seedLay6820block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,seedLay6820block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,seedLay6820block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,seedLay6820block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,seedLay6820block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,seedLay6820block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,seedLay6820block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,seedLay6820block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,seedLay6820block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,seedLay6820block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,seedLay6820block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,seedLay6820block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,seedLay6820block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,seedLay6820block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,seedLay6820block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,seedLay6820block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,seedLay6820block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,seedLay6820block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,seedLay6820block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,seedLay6820block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,seedLay6820block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,seedLay6820block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,seedLay6820block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,seedLay6820block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,seedLay6820block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,seedLay6820block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,seedLay6820block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,seedLay6820block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,seedLay6820block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,seedLay6820block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,seedLay6820block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,seedLay6820block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,seedLay6820block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,seedLay6820block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,seedLay6820block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,seedLay6820block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,seedLay6820block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,seedLay6820block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,seedLay6820block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,seedLay6820block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,seedLay6820block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,seedLay6820block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,seedLay6820block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,seedLay6820block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,seedLay6820block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,seedLay6820block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,seedLay6820block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,seedLay6820block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,seedLay6820block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,seedLay6820block0]
  rfl

end
end Koala6971.TrimBank
