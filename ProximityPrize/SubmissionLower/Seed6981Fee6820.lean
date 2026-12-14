import ProximityPrize.SubmissionLower.Layer6971LayerPhysical
import ProximityPrize.SubmissionLower.Layer6971MomentLinear

set_option Elab.async false
namespace Koala6971.TrimBank
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def seedBody6820 (q : ℕ) := LayerCard.charge (Bank.second).box (6820+2300-2470) q (LayerCard.center (Bank.second).box (6820+2300-2470) q)*(29401+(6820-q))
private theorem seedLay6820block0 : sumN (fun q => seedBody6820 (0+q)) 56=7377763541092 := by decide +kernel
private theorem seedLay6820block1 : sumN (fun q => seedBody6820 (56+q)) 56=49686279033412 := by decide +kernel
private theorem seedLay6820block2 : sumN (fun q => seedBody6820 (112+q)) 56=132395104647204 := by decide +kernel
private theorem seedLay6820block3 : sumN (fun q => seedBody6820 (168+q)) 56=254252643414532 := by decide +kernel
private theorem seedLay6820block4 : sumN (fun q => seedBody6820 (224+q)) 56=414013907148772 := by decide +kernel
private theorem seedLay6820block5 : sumN (fun q => seedBody6820 (280+q)) 56=610440516444612 := by decide +kernel
private theorem seedLay6820block6 : sumN (fun q => seedBody6820 (336+q)) 56=842300700678052 := by decide +kernel
private theorem seedLay6820block7 : sumN (fun q => seedBody6820 (392+q)) 56=1108369298006404 := by decide +kernel
private theorem seedLay6820block8 : sumN (fun q => seedBody6820 (448+q)) 56=1407427755368292 := by decide +kernel
private theorem seedLay6820block9 : sumN (fun q => seedBody6820 (504+q)) 56=1738264128483652 := by decide +kernel
private theorem seedLay6820block10 : sumN (fun q => seedBody6820 (560+q)) 56=2099673081853732 := by decide +kernel
private theorem seedLay6820block11 : sumN (fun q => seedBody6820 (616+q)) 56=2490455888761092 := by decide +kernel
private theorem seedLay6820block12 : sumN (fun q => seedBody6820 (672+q)) 56=2909420431269604 := by decide +kernel
private theorem seedLay6820block13 : sumN (fun q => seedBody6820 (728+q)) 56=3355381200224452 := by decide +kernel
private theorem seedLay6820block14 : sumN (fun q => seedBody6820 (784+q)) 56=3827159295252132 := by decide +kernel
private theorem seedLay6820block15 : sumN (fun q => seedBody6820 (840+q)) 56=4323582424760452 := by decide +kernel
private theorem seedLay6820block16 : sumN (fun q => seedBody6820 (896+q)) 56=4843484905938532 := by decide +kernel
private theorem seedLay6820block17 : sumN (fun q => seedBody6820 (952+q)) 56=5385707664756804 := by decide +kernel
private theorem seedLay6820block18 : sumN (fun q => seedBody6820 (1008+q)) 56=5949098235967012 := by decide +kernel
private theorem seedLay6820block19 : sumN (fun q => seedBody6820 (1064+q)) 56=6532510763102212 := by decide +kernel
private theorem seedLay6820block20 : sumN (fun q => seedBody6820 (1120+q)) 56=7133682096259152 := by decide +kernel
private theorem seedLay6820block21 : sumN (fun q => seedBody6820 (1176+q)) 56=7720983311150788 := by decide +kernel
private theorem seedLay6820block22 : sumN (fun q => seedBody6820 (1232+q)) 56=8261195336507428 := by decide +kernel
private theorem seedLay6820block23 : sumN (fun q => seedBody6820 (1288+q)) 56=8753830948211076 := by decide +kernel
private theorem seedLay6820block24 : sumN (fun q => seedBody6820 (1344+q)) 56=9200138792880868 := by decide +kernel
private theorem seedLay6820block25 : sumN (fun q => seedBody6820 (1400+q)) 56=9601360908354628 := by decide +kernel
private theorem seedLay6820block26 : sumN (fun q => seedBody6820 (1456+q)) 56=9958732723688868 := by decide +kernel
private theorem seedLay6820block27 : sumN (fun q => seedBody6820 (1512+q)) 56=10273483059158788 := by decide +kernel
private theorem seedLay6820block28 : sumN (fun q => seedBody6820 (1568+q)) 56=10546834126258276 := by decide +kernel
private theorem seedLay6820block29 : sumN (fun q => seedBody6820 (1624+q)) 56=10780001527699908 := by decide +kernel
private theorem seedLay6820block30 : sumN (fun q => seedBody6820 (1680+q)) 56=10974194257414948 := by decide +kernel
private theorem seedLay6820block31 : sumN (fun q => seedBody6820 (1736+q)) 56=11130614700553348 := by decide +kernel
private theorem seedLay6820block32 : sumN (fun q => seedBody6820 (1792+q)) 56=11250458633483748 := by decide +kernel
private theorem seedLay6820block33 : sumN (fun q => seedBody6820 (1848+q)) 56=11334915223793476 := by decide +kernel
private theorem seedLay6820block34 : sumN (fun q => seedBody6820 (1904+q)) 56=11385167030288548 := by decide +kernel
private theorem seedLay6820block35 : sumN (fun q => seedBody6820 (1960+q)) 56=11402390002993668 := by decide +kernel
private theorem seedLay6820block36 : sumN (fun q => seedBody6820 (2016+q)) 56=11387753483152228 := by decide +kernel
private theorem seedLay6820block37 : sumN (fun q => seedBody6820 (2072+q)) 56=11342420203226308 := by decide +kernel
private theorem seedLay6820block38 : sumN (fun q => seedBody6820 (2128+q)) 56=11267546286896676 := by decide +kernel
private theorem seedLay6820block39 : sumN (fun q => seedBody6820 (2184+q)) 56=11164281249062788 := by decide +kernel
private theorem seedLay6820block40 : sumN (fun q => seedBody6820 (2240+q)) 56=11033767995842788 := by decide +kernel
private theorem seedLay6820block41 : sumN (fun q => seedBody6820 (2296+q)) 56=10880371080917678 := by decide +kernel
private theorem seedLay6820block42 : sumN (fun q => seedBody6820 (2352+q)) 56=10721802180207272 := by decide +kernel
private theorem seedLay6820block43 : sumN (fun q => seedBody6820 (2408+q)) 56=10563695638386856 := by decide +kernel
private theorem seedLay6820block44 : sumN (fun q => seedBody6820 (2464+q)) 56=10406054409071272 := by decide +kernel
private theorem seedLay6820block45 : sumN (fun q => seedBody6820 (2520+q)) 56=10248878492260520 := by decide +kernel
private theorem seedLay6820block46 : sumN (fun q => seedBody6820 (2576+q)) 56=10092167887954600 := by decide +kernel
private theorem seedLay6820block47 : sumN (fun q => seedBody6820 (2632+q)) 56=9935922596153512 := by decide +kernel
private theorem seedLay6820block48 : sumN (fun q => seedBody6820 (2688+q)) 56=9780142616857256 := by decide +kernel
private theorem seedLay6820block49 : sumN (fun q => seedBody6820 (2744+q)) 56=9624827950065832 := by decide +kernel
private theorem seedLay6820block50 : sumN (fun q => seedBody6820 (2800+q)) 56=9469978595779240 := by decide +kernel
private theorem seedLay6820block51 : sumN (fun q => seedBody6820 (2856+q)) 56=9315594553997480 := by decide +kernel
private theorem seedLay6820block52 : sumN (fun q => seedBody6820 (2912+q)) 56=9161675824720552 := by decide +kernel
private theorem seedLay6820block53 : sumN (fun q => seedBody6820 (2968+q)) 56=9008222407948456 := by decide +kernel
private theorem seedLay6820block54 : sumN (fun q => seedBody6820 (3024+q)) 56=8855234303681192 := by decide +kernel
private theorem seedLay6820block55 : sumN (fun q => seedBody6820 (3080+q)) 56=8702711511918760 := by decide +kernel
private theorem seedLay6820block56 : sumN (fun q => seedBody6820 (3136+q)) 56=8550654032661160 := by decide +kernel
private theorem seedLay6820block57 : sumN (fun q => seedBody6820 (3192+q)) 56=8399061865908392 := by decide +kernel
private theorem seedLay6820block58 : sumN (fun q => seedBody6820 (3248+q)) 56=8247935011660456 := by decide +kernel
private theorem seedLay6820block59 : sumN (fun q => seedBody6820 (3304+q)) 56=8097273469917352 := by decide +kernel
private theorem seedLay6820block60 : sumN (fun q => seedBody6820 (3360+q)) 56=7947077240679080 := by decide +kernel
private theorem seedLay6820block61 : sumN (fun q => seedBody6820 (3416+q)) 56=7797346323945640 := by decide +kernel
private theorem seedLay6820block62 : sumN (fun q => seedBody6820 (3472+q)) 56=7648080719717032 := by decide +kernel
private theorem seedLay6820block63 : sumN (fun q => seedBody6820 (3528+q)) 56=7499280427993256 := by decide +kernel
private theorem seedLay6820block64 : sumN (fun q => seedBody6820 (3584+q)) 56=7350945448774312 := by decide +kernel
private theorem seedLay6820block65 : sumN (fun q => seedBody6820 (3640+q)) 56=7203075782060200 := by decide +kernel
private theorem seedLay6820block66 : sumN (fun q => seedBody6820 (3696+q)) 56=7055671427850920 := by decide +kernel
private theorem seedLay6820block67 : sumN (fun q => seedBody6820 (3752+q)) 56=6908732386146472 := by decide +kernel
private theorem seedLay6820block68 : sumN (fun q => seedBody6820 (3808+q)) 56=6762258656946856 := by decide +kernel
private theorem seedLay6820block69 : sumN (fun q => seedBody6820 (3864+q)) 56=6616250240252072 := by decide +kernel
private theorem seedLay6820block70 : sumN (fun q => seedBody6820 (3920+q)) 56=6470707136062120 := by decide +kernel
private theorem seedLay6820block71 : sumN (fun q => seedBody6820 (3976+q)) 56=6325629344377000 := by decide +kernel
private theorem seedLay6820block72 : sumN (fun q => seedBody6820 (4032+q)) 56=6181016865196712 := by decide +kernel
private theorem seedLay6820block73 : sumN (fun q => seedBody6820 (4088+q)) 56=6036869698521256 := by decide +kernel
private theorem seedLay6820block74 : sumN (fun q => seedBody6820 (4144+q)) 56=5893187844350632 := by decide +kernel
private theorem seedLay6820block75 : sumN (fun q => seedBody6820 (4200+q)) 56=5749971302684840 := by decide +kernel
private theorem seedLay6820block76 : sumN (fun q => seedBody6820 (4256+q)) 56=5607220073523880 := by decide +kernel
private theorem seedLay6820block77 : sumN (fun q => seedBody6820 (4312+q)) 56=5464934242404574 := by decide +kernel
private theorem seedLay6820block78 : sumN (fun q => seedBody6820 (4368+q)) 56=5323134397903987 := by decide +kernel
private theorem seedLay6820block79 : sumN (fun q => seedBody6820 (4424+q)) 56=5181928353934280 := by decide +kernel
private theorem seedLay6820block80 : sumN (fun q => seedBody6820 (4480+q)) 56=5041456065980231 := by decide +kernel
private theorem seedLay6820block81 : sumN (fun q => seedBody6820 (4536+q)) 56=4901848503683321 := by decide +kernel
private theorem seedLay6820block82 : sumN (fun q => seedBody6820 (4592+q)) 56=4763227485450005 := by decide +kernel
private theorem seedLay6820block83 : sumN (fun q => seedBody6820 (4648+q)) 56=4625706332317023 := by decide +kernel
private theorem seedLay6820block84 : sumN (fun q => seedBody6820 (4704+q)) 56=4489390743618843 := by decide +kernel
private theorem seedLay6820block85 : sumN (fun q => seedBody6820 (4760+q)) 56=4354379313953460 := by decide +kernel
private theorem seedLay6820block86 : sumN (fun q => seedBody6820 (4816+q)) 56=4220764115736419 := by decide +kernel
private theorem seedLay6820block87 : sumN (fun q => seedBody6820 (4872+q)) 56=4088631172799619 := by decide +kernel
private theorem seedLay6820block88 : sumN (fun q => seedBody6820 (4928+q)) 56=3958060874174215 := by decide +kernel
private theorem seedLay6820block89 : sumN (fun q => seedBody6820 (4984+q)) 56=3829128330384216 := by decide +kernel
private theorem seedLay6820block90 : sumN (fun q => seedBody6820 (5040+q)) 56=3701903706115651 := by decide +kernel
private theorem seedLay6820block91 : sumN (fun q => seedBody6820 (5096+q)) 56=3576452530282042 := by decide +kernel
private theorem seedLay6820block92 : sumN (fun q => seedBody6820 (5152+q)) 56=3452835928188199 := by decide +kernel
private theorem seedLay6820block93 : sumN (fun q => seedBody6820 (5208+q)) 56=3331110875776296 := by decide +kernel
private theorem seedLay6820block94 : sumN (fun q => seedBody6820 (5264+q)) 56=3211330406998150 := by decide +kernel
private theorem seedLay6820block95 : sumN (fun q => seedBody6820 (5320+q)) 56=3093543795517517 := by decide +kernel
private theorem seedLay6820block96 : sumN (fun q => seedBody6820 (5376+q)) 56=2977796770086296 := by decide +kernel
private theorem seedLay6820block97 : sumN (fun q => seedBody6820 (5432+q)) 56=2864131605107804 := by decide +kernel
private theorem seedLay6820block98 : sumN (fun q => seedBody6820 (5488+q)) 56=2752587330817238 := by decide +kernel
private theorem seedLay6820block99 : sumN (fun q => seedBody6820 (5544+q)) 56=2643199842842707 := by decide +kernel
private theorem seedLay6820block100 : sumN (fun q => seedBody6820 (5600+q)) 56=2536001978809869 := by decide +kernel
private theorem seedLay6820block101 : sumN (fun q => seedBody6820 (5656+q)) 56=2431023754333601 := by decide +kernel
private theorem seedLay6820block102 : sumN (fun q => seedBody6820 (5712+q)) 56=2328292288444609 := by decide +kernel
private theorem seedLay6820block103 : sumN (fun q => seedBody6820 (5768+q)) 56=2227832062464181 := by decide +kernel
private theorem seedLay6820block104 : sumN (fun q => seedBody6820 (5824+q)) 56=2129664906585993 := by decide +kernel
private theorem seedLay6820block105 : sumN (fun q => seedBody6820 (5880+q)) 56=2033810121767637 := by decide +kernel
private theorem seedLay6820block106 : sumN (fun q => seedBody6820 (5936+q)) 56=1940284549951082 := by decide +kernel
private theorem seedLay6820block107 : sumN (fun q => seedBody6820 (5992+q)) 56=1849102628535288 := by decide +kernel
private theorem seedLay6820block108 : sumN (fun q => seedBody6820 (6048+q)) 56=1760276452374273 := by decide +kernel
private theorem seedLay6820block109 : sumN (fun q => seedBody6820 (6104+q)) 56=1673815867047591 := by decide +kernel
private theorem seedLay6820block110 : sumN (fun q => seedBody6820 (6160+q)) 56=1589728485884740 := by decide +kernel
private theorem seedLay6820block111 : sumN (fun q => seedBody6820 (6216+q)) 56=1508019741007200 := by decide +kernel
private theorem seedLay6820block112 : sumN (fun q => seedBody6820 (6272+q)) 56=1428692956203012 := by decide +kernel
private theorem seedLay6820block113 : sumN (fun q => seedBody6820 (6328+q)) 56=1351749362029889 := by decide +kernel
private theorem seedLay6820block114 : sumN (fun q => seedBody6820 (6384+q)) 56=1277188146887618 := by decide +kernel
private theorem seedLay6820block115 : sumN (fun q => seedBody6820 (6440+q)) 56=1205006489419524 := by decide +kernel
private theorem seedLay6820block116 : sumN (fun q => seedBody6820 (6496+q)) 56=1135199597490565 := by decide +kernel
private theorem seedLay6820block117 : sumN (fun q => seedBody6820 (6552+q)) 56=1067760716026251 := by decide +kernel
private theorem seedLay6820block118 : sumN (fun q => seedBody6820 (6608+q)) 56=1002681133622805 := by decide +kernel
private theorem seedLay6820block119 : sumN (fun q => seedBody6820 (6664+q)) 56=939950373921119 := by decide +kernel
private theorem seedLay6820block120 : sumN (fun q => seedBody6820 (6720+q)) 56=879555891007924 := by decide +kernel
private theorem seedLay6820block121 : sumN (fun q => seedBody6820 (6776+q)) 45=664594154373389 := by decide +kernel
theorem seedFee6820 : LayerCard.cost (Bank.second).box 2470 29400 = 686107993616940723 := by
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
