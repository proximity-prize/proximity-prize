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
private def body6820 (q : ℕ) := LayerCard.charge (Bank.second).box (6820+2300-2460) q (LayerCard.center (Bank.second).box (6820+2300-2460) q)*(29701+(6820-q))
private theorem lay6820block0 : sumN (fun q => body6820 (0+q)) 56=7450195609752 := by decide +kernel
private theorem lay6820block1 : sumN (fun q => body6820 (56+q)) 56=50175186727512 := by decide +kernel
private theorem lay6820block2 : sumN (fun q => body6820 (112+q)) 56=133701177822744 := by decide +kernel
private theorem lay6820block3 : sumN (fun q => body6820 (168+q)) 56=256767425846232 := by decide +kernel
private theorem lay6820block4 : sumN (fun q => body6820 (224+q)) 56=418119796530072 := by decide +kernel
private theorem lay6820block5 : sumN (fun q => body6820 (280+q)) 56=616510764387672 := by decide +kernel
private theorem lay6820block6 : sumN (fun q => body6820 (336+q)) 56=850699412713752 := by decide +kernel
private theorem lay6820block7 : sumN (fun q => body6820 (392+q)) 56=1119451433584344 := by decide +kernel
private theorem lay6820block8 : sumN (fun q => body6820 (448+q)) 56=1421539127856792 := by decide +kernel
private theorem lay6820block9 : sumN (fun q => body6820 (504+q)) 56=1755741405169752 := by decide +kernel
private theorem lay6820block10 : sumN (fun q => body6820 (560+q)) 56=2120843783943192 := by decide +kernel
private theorem lay6820block11 : sumN (fun q => body6820 (616+q)) 56=2515638391378392 := by decide +kernel
private theorem lay6820block12 : sumN (fun q => body6820 (672+q)) 56=2938923963457944 := by decide +kernel
private theorem lay6820block13 : sumN (fun q => body6820 (728+q)) 56=3389505844945752 := by decide +kernel
private theorem lay6820block14 : sumN (fun q => body6820 (784+q)) 56=3866195989387032 := by decide +kernel
private theorem lay6820block15 : sumN (fun q => body6820 (840+q)) 56=4367812959108312 := by decide +kernel
private theorem lay6820block16 : sumN (fun q => body6820 (896+q)) 56=4893181925217432 := by decide +kernel
private theorem lay6820block17 : sumN (fun q => body6820 (952+q)) 56=5441134667603544 := by decide +kernel
private theorem lay6820block18 : sumN (fun q => body6820 (1008+q)) 56=6010509574937112 := by decide +kernel
private theorem lay6820block19 : sumN (fun q => body6820 (1064+q)) 56=6600151644669912 := by decide +kernel
private theorem lay6820block20 : sumN (fun q => body6820 (1120+q)) 56=7207776893570412 := by decide +kernel
private theorem lay6820block21 : sumN (fun q => body6820 (1176+q)) 56=7801429269440688 := by decide +kernel
private theorem lay6820block22 : sumN (fun q => body6820 (1232+q)) 56=8347542118817328 := by decide +kernel
private theorem lay6820block23 : sumN (fun q => body6820 (1288+q)) 56=8845619286212016 := by decide +kernel
private theorem lay6820block24 : sumN (fun q => body6820 (1344+q)) 56=9296918564325168 := by decide +kernel
private theorem lay6820block25 : sumN (fun q => body6820 (1400+q)) 56=9702691137075888 := by decide +kernel
private theorem lay6820block26 : sumN (fun q => body6820 (1456+q)) 56=10064181579601968 := by decide +kernel
private theorem lay6820block27 : sumN (fun q => body6820 (1512+q)) 56=10382627858259888 := by decide +kernel
private theorem lay6820block28 : sumN (fun q => body6820 (1568+q)) 56=10659261330624816 := by decide +kernel
private theorem lay6820block29 : sumN (fun q => body6820 (1624+q)) 56=10895306745490608 := by decide +kernel
private theorem lay6820block30 : sumN (fun q => body6820 (1680+q)) 56=11091982242869808 := by decide +kernel
private theorem lay6820block31 : sumN (fun q => body6820 (1736+q)) 56=11250499353993648 := by decide +kernel
private theorem lay6820block32 : sumN (fun q => body6820 (1792+q)) 56=11372063001312048 := by decide +kernel
private theorem lay6820block33 : sumN (fun q => body6820 (1848+q)) 56=11457871498493616 := by decide +kernel
private theorem lay6820block34 : sumN (fun q => body6820 (1904+q)) 56=11509116550425648 := by decide +kernel
private theorem lay6820block35 : sumN (fun q => body6820 (1960+q)) 56=11526983253214128 := by decide +kernel
private theorem lay6820block36 : sumN (fun q => body6820 (2016+q)) 56=11512650094183728 := by decide +kernel
private theorem lay6820block37 : sumN (fun q => body6820 (2072+q)) 56=11467288951877808 := by decide +kernel
private theorem lay6820block38 : sumN (fun q => body6820 (2128+q)) 56=11392065096058416 := by decide +kernel
private theorem lay6820block39 : sumN (fun q => body6820 (2184+q)) 56=11288137187706288 := by decide +kernel
private theorem lay6820block40 : sumN (fun q => body6820 (2240+q)) 56=11156657279020848 := by decide +kernel
private theorem lay6820block41 : sumN (fun q => body6820 (2296+q)) 56=11002035207629128 := by decide +kernel
private theorem lay6820block42 : sumN (fun q => body6820 (2352+q)) 56=10842178421342912 := by decide +kernel
private theorem lay6820block43 : sumN (fun q => body6820 (2408+q)) 56=10682783960982336 := by decide +kernel
private theorem lay6820block44 : sumN (fun q => body6820 (2464+q)) 56=10523854813126592 := by decide +kernel
private theorem lay6820block45 : sumN (fun q => body6820 (2520+q)) 56=10365390977775680 := by decide +kernel
private theorem lay6820block46 : sumN (fun q => body6820 (2576+q)) 56=10207392454929600 := by decide +kernel
private theorem lay6820block47 : sumN (fun q => body6820 (2632+q)) 56=10049859244588352 := by decide +kernel
private theorem lay6820block48 : sumN (fun q => body6820 (2688+q)) 56=9892791346751936 := by decide +kernel
private theorem lay6820block49 : sumN (fun q => body6820 (2744+q)) 56=9736188761420352 := by decide +kernel
private theorem lay6820block50 : sumN (fun q => body6820 (2800+q)) 56=9580051488593600 := by decide +kernel
private theorem lay6820block51 : sumN (fun q => body6820 (2856+q)) 56=9424379528271680 := by decide +kernel
private theorem lay6820block52 : sumN (fun q => body6820 (2912+q)) 56=9269172880454592 := by decide +kernel
private theorem lay6820block53 : sumN (fun q => body6820 (2968+q)) 56=9114431545142336 := by decide +kernel
private theorem lay6820block54 : sumN (fun q => body6820 (3024+q)) 56=8960155522334912 := by decide +kernel
private theorem lay6820block55 : sumN (fun q => body6820 (3080+q)) 56=8806344812032320 := by decide +kernel
private theorem lay6820block56 : sumN (fun q => body6820 (3136+q)) 56=8652999414234560 := by decide +kernel
private theorem lay6820block57 : sumN (fun q => body6820 (3192+q)) 56=8500119328941632 := by decide +kernel
private theorem lay6820block58 : sumN (fun q => body6820 (3248+q)) 56=8347704556153536 := by decide +kernel
private theorem lay6820block59 : sumN (fun q => body6820 (3304+q)) 56=8195755095870272 := by decide +kernel
private theorem lay6820block60 : sumN (fun q => body6820 (3360+q)) 56=8044270948091840 := by decide +kernel
private theorem lay6820block61 : sumN (fun q => body6820 (3416+q)) 56=7893252112818240 := by decide +kernel
private theorem lay6820block62 : sumN (fun q => body6820 (3472+q)) 56=7742698590049472 := by decide +kernel
private theorem lay6820block63 : sumN (fun q => body6820 (3528+q)) 56=7592610379785536 := by decide +kernel
private theorem lay6820block64 : sumN (fun q => body6820 (3584+q)) 56=7442987482026432 := by decide +kernel
private theorem lay6820block65 : sumN (fun q => body6820 (3640+q)) 56=7293829896772160 := by decide +kernel
private theorem lay6820block66 : sumN (fun q => body6820 (3696+q)) 56=7145137624022720 := by decide +kernel
private theorem lay6820block67 : sumN (fun q => body6820 (3752+q)) 56=6996910663778112 := by decide +kernel
private theorem lay6820block68 : sumN (fun q => body6820 (3808+q)) 56=6849149016038336 := by decide +kernel
private theorem lay6820block69 : sumN (fun q => body6820 (3864+q)) 56=6701852680803392 := by decide +kernel
private theorem lay6820block70 : sumN (fun q => body6820 (3920+q)) 56=6555021658073280 := by decide +kernel
private theorem lay6820block71 : sumN (fun q => body6820 (3976+q)) 56=6408655947848000 := by decide +kernel
private theorem lay6820block72 : sumN (fun q => body6820 (4032+q)) 56=6262755550127552 := by decide +kernel
private theorem lay6820block73 : sumN (fun q => body6820 (4088+q)) 56=6117320464911936 := by decide +kernel
private theorem lay6820block74 : sumN (fun q => body6820 (4144+q)) 56=5972350692201152 := by decide +kernel
private theorem lay6820block75 : sumN (fun q => body6820 (4200+q)) 56=5827846231995200 := by decide +kernel
private theorem lay6820block76 : sumN (fun q => body6820 (4256+q)) 56=5683807084294080 := by decide +kernel
private theorem lay6820block77 : sumN (fun q => body6820 (4312+q)) 56=5540233253277978 := by decide +kernel
private theorem lay6820block78 : sumN (fun q => body6820 (4368+q)) 56=5397136652431734 := by decide +kernel
private theorem lay6820block79 : sumN (fun q => body6820 (4424+q)) 56=5254610386988038 := by decide +kernel
private theorem lay6820block80 : sumN (fun q => body6820 (4480+q)) 56=5112795624164606 := by decide +kernel
private theorem lay6820block81 : sumN (fun q => body6820 (4536+q)) 56=4971826386447863 := by decide +kernel
private theorem lay6820block82 : sumN (fun q => body6820 (4592+q)) 56=4831827198457292 := by decide +kernel
private theorem lay6820block83 : sumN (fun q => body6820 (4648+q)) 56=4692913900510884 := by decide +kernel
private theorem lay6820block84 : sumN (fun q => body6820 (4704+q)) 56=4555194552557333 := by decide +kernel
private theorem lay6820block85 : sumN (fun q => body6820 (4760+q)) 56=4418769894482433 := by decide +kernel
private theorem lay6820block86 : sumN (fun q => body6820 (4816+q)) 56=4283734060350006 := by decide +kernel
private theorem lay6820block87 : sumN (fun q => body6820 (4872+q)) 56=4150174962901723 := by decide +kernel
private theorem lay6820block88 : sumN (fun q => body6820 (4928+q)) 56=4018174772455527 := by decide +kernel
private theorem lay6820block89 : sumN (fun q => body6820 (4984+q)) 56=3887810273955056 := by decide +kernel
private theorem lay6820block90 : sumN (fun q => body6820 (5040+q)) 56=3759153228709799 := by decide +kernel
private theorem lay6820block91 : sumN (fun q => body6820 (5096+q)) 56=3632270637935596 := by decide +kernel
private theorem lay6820block92 : sumN (fun q => body6820 (5152+q)) 56=3507225044594325 := by decide +kernel
private theorem lay6820block93 : sumN (fun q => body6820 (5208+q)) 56=3384074769569853 := by decide +kernel
private theorem lay6820block94 : sumN (fun q => body6820 (5264+q)) 56=3262874102834616 := by decide +kernel
private theorem lay6820block95 : sumN (fun q => body6820 (5320+q)) 56=3143673531419332 := by decide +kernel
private theorem lay6820block96 : sumN (fun q => body6820 (5376+q)) 56=3026519909914913 := by decide +kernel
private theorem lay6820block97 : sumN (fun q => body6820 (5432+q)) 56=2911456616254008 := by decide +kernel
private theorem lay6820block98 : sumN (fun q => body6820 (5488+q)) 56=2798523707720380 := by decide +kernel
private theorem lay6820block99 : sumN (fun q => body6820 (5544+q)) 56=2687758058270343 := by decide +kernel
private theorem lay6820block100 : sumN (fun q => body6820 (5600+q)) 56=2579193460903194 := by decide +kernel
private theorem lay6820block101 : sumN (fun q => body6820 (5656+q)) 56=2472860803326846 := by decide +kernel
private theorem lay6820block102 : sumN (fun q => body6820 (5712+q)) 56=2368788074350646 := by decide +kernel
private theorem lay6820block103 : sumN (fun q => body6820 (5768+q)) 56=2267000556237953 := by decide +kernel
private theorem lay6820block104 : sumN (fun q => body6820 (5824+q)) 56=2167520863952524 := by decide +kernel
private theorem lay6820block105 : sumN (fun q => body6820 (5880+q)) 56=2070369031253530 := by decide +kernel
private theorem lay6820block106 : sumN (fun q => body6820 (5936+q)) 56=1975562605549015 := by decide +kernel
private theorem lay6820block107 : sumN (fun q => body6820 (5992+q)) 56=1883116694692783 := by decide +kernel
private theorem lay6820block108 : sumN (fun q => body6820 (6048+q)) 56=1793044033063524 := by decide +kernel
private theorem lay6820block109 : sumN (fun q => body6820 (6104+q)) 56=1705355083747979 := by decide +kernel
private theorem lay6820block110 : sumN (fun q => body6820 (6160+q)) 56=1620058028736958 := by decide +kernel
private theorem lay6820block111 : sumN (fun q => body6820 (6216+q)) 56=1537158854914757 := by decide +kernel
private theorem lay6820block112 : sumN (fun q => body6820 (6272+q)) 56=1456661418510203 := by decide +kernel
private theorem lay6820block113 : sumN (fun q => body6820 (6328+q)) 56=1378567438464098 := by decide +kernel
private theorem lay6820block114 : sumN (fun q => body6820 (6384+q)) 56=1302876585897404 := by decide +kernel
private theorem lay6820block115 : sumN (fun q => body6820 (6440+q)) 56=1229586481398025 := by decide +kernel
private theorem lay6820block116 : sumN (fun q => body6820 (6496+q)) 56=1158692741634888 := by decide +kernel
private theorem lay6820block117 : sumN (fun q => body6820 (6552+q)) 56=1090189048899534 := by decide +kernel
private theorem lay6820block118 : sumN (fun q => body6820 (6608+q)) 56=1024067042071423 := by decide +kernel
private theorem lay6820block119 : sumN (fun q => body6820 (6664+q)) 56=960316587392427 := by decide +kernel
private theorem lay6820block120 : sumN (fun q => body6820 (6720+q)) 56=898925516572333 := by decide +kernel
private theorem lay6820block121 : sumN (fun q => body6820 (6776+q)) 45=679452678305411 := by decide +kernel
theorem layerFee6820 : LayerCard.cost (Bank.second).box 2460 29700 = 694534865503764873 := by
  change sumN body6820 6821 = _
  rw [show (6821:ℕ)=6776+45 by decide,sumN_add,lay6820block121]
  rw [show (6776:ℕ)=6720+56 by decide,sumN_add,lay6820block120]
  rw [show (6720:ℕ)=6664+56 by decide,sumN_add,lay6820block119]
  rw [show (6664:ℕ)=6608+56 by decide,sumN_add,lay6820block118]
  rw [show (6608:ℕ)=6552+56 by decide,sumN_add,lay6820block117]
  rw [show (6552:ℕ)=6496+56 by decide,sumN_add,lay6820block116]
  rw [show (6496:ℕ)=6440+56 by decide,sumN_add,lay6820block115]
  rw [show (6440:ℕ)=6384+56 by decide,sumN_add,lay6820block114]
  rw [show (6384:ℕ)=6328+56 by decide,sumN_add,lay6820block113]
  rw [show (6328:ℕ)=6272+56 by decide,sumN_add,lay6820block112]
  rw [show (6272:ℕ)=6216+56 by decide,sumN_add,lay6820block111]
  rw [show (6216:ℕ)=6160+56 by decide,sumN_add,lay6820block110]
  rw [show (6160:ℕ)=6104+56 by decide,sumN_add,lay6820block109]
  rw [show (6104:ℕ)=6048+56 by decide,sumN_add,lay6820block108]
  rw [show (6048:ℕ)=5992+56 by decide,sumN_add,lay6820block107]
  rw [show (5992:ℕ)=5936+56 by decide,sumN_add,lay6820block106]
  rw [show (5936:ℕ)=5880+56 by decide,sumN_add,lay6820block105]
  rw [show (5880:ℕ)=5824+56 by decide,sumN_add,lay6820block104]
  rw [show (5824:ℕ)=5768+56 by decide,sumN_add,lay6820block103]
  rw [show (5768:ℕ)=5712+56 by decide,sumN_add,lay6820block102]
  rw [show (5712:ℕ)=5656+56 by decide,sumN_add,lay6820block101]
  rw [show (5656:ℕ)=5600+56 by decide,sumN_add,lay6820block100]
  rw [show (5600:ℕ)=5544+56 by decide,sumN_add,lay6820block99]
  rw [show (5544:ℕ)=5488+56 by decide,sumN_add,lay6820block98]
  rw [show (5488:ℕ)=5432+56 by decide,sumN_add,lay6820block97]
  rw [show (5432:ℕ)=5376+56 by decide,sumN_add,lay6820block96]
  rw [show (5376:ℕ)=5320+56 by decide,sumN_add,lay6820block95]
  rw [show (5320:ℕ)=5264+56 by decide,sumN_add,lay6820block94]
  rw [show (5264:ℕ)=5208+56 by decide,sumN_add,lay6820block93]
  rw [show (5208:ℕ)=5152+56 by decide,sumN_add,lay6820block92]
  rw [show (5152:ℕ)=5096+56 by decide,sumN_add,lay6820block91]
  rw [show (5096:ℕ)=5040+56 by decide,sumN_add,lay6820block90]
  rw [show (5040:ℕ)=4984+56 by decide,sumN_add,lay6820block89]
  rw [show (4984:ℕ)=4928+56 by decide,sumN_add,lay6820block88]
  rw [show (4928:ℕ)=4872+56 by decide,sumN_add,lay6820block87]
  rw [show (4872:ℕ)=4816+56 by decide,sumN_add,lay6820block86]
  rw [show (4816:ℕ)=4760+56 by decide,sumN_add,lay6820block85]
  rw [show (4760:ℕ)=4704+56 by decide,sumN_add,lay6820block84]
  rw [show (4704:ℕ)=4648+56 by decide,sumN_add,lay6820block83]
  rw [show (4648:ℕ)=4592+56 by decide,sumN_add,lay6820block82]
  rw [show (4592:ℕ)=4536+56 by decide,sumN_add,lay6820block81]
  rw [show (4536:ℕ)=4480+56 by decide,sumN_add,lay6820block80]
  rw [show (4480:ℕ)=4424+56 by decide,sumN_add,lay6820block79]
  rw [show (4424:ℕ)=4368+56 by decide,sumN_add,lay6820block78]
  rw [show (4368:ℕ)=4312+56 by decide,sumN_add,lay6820block77]
  rw [show (4312:ℕ)=4256+56 by decide,sumN_add,lay6820block76]
  rw [show (4256:ℕ)=4200+56 by decide,sumN_add,lay6820block75]
  rw [show (4200:ℕ)=4144+56 by decide,sumN_add,lay6820block74]
  rw [show (4144:ℕ)=4088+56 by decide,sumN_add,lay6820block73]
  rw [show (4088:ℕ)=4032+56 by decide,sumN_add,lay6820block72]
  rw [show (4032:ℕ)=3976+56 by decide,sumN_add,lay6820block71]
  rw [show (3976:ℕ)=3920+56 by decide,sumN_add,lay6820block70]
  rw [show (3920:ℕ)=3864+56 by decide,sumN_add,lay6820block69]
  rw [show (3864:ℕ)=3808+56 by decide,sumN_add,lay6820block68]
  rw [show (3808:ℕ)=3752+56 by decide,sumN_add,lay6820block67]
  rw [show (3752:ℕ)=3696+56 by decide,sumN_add,lay6820block66]
  rw [show (3696:ℕ)=3640+56 by decide,sumN_add,lay6820block65]
  rw [show (3640:ℕ)=3584+56 by decide,sumN_add,lay6820block64]
  rw [show (3584:ℕ)=3528+56 by decide,sumN_add,lay6820block63]
  rw [show (3528:ℕ)=3472+56 by decide,sumN_add,lay6820block62]
  rw [show (3472:ℕ)=3416+56 by decide,sumN_add,lay6820block61]
  rw [show (3416:ℕ)=3360+56 by decide,sumN_add,lay6820block60]
  rw [show (3360:ℕ)=3304+56 by decide,sumN_add,lay6820block59]
  rw [show (3304:ℕ)=3248+56 by decide,sumN_add,lay6820block58]
  rw [show (3248:ℕ)=3192+56 by decide,sumN_add,lay6820block57]
  rw [show (3192:ℕ)=3136+56 by decide,sumN_add,lay6820block56]
  rw [show (3136:ℕ)=3080+56 by decide,sumN_add,lay6820block55]
  rw [show (3080:ℕ)=3024+56 by decide,sumN_add,lay6820block54]
  rw [show (3024:ℕ)=2968+56 by decide,sumN_add,lay6820block53]
  rw [show (2968:ℕ)=2912+56 by decide,sumN_add,lay6820block52]
  rw [show (2912:ℕ)=2856+56 by decide,sumN_add,lay6820block51]
  rw [show (2856:ℕ)=2800+56 by decide,sumN_add,lay6820block50]
  rw [show (2800:ℕ)=2744+56 by decide,sumN_add,lay6820block49]
  rw [show (2744:ℕ)=2688+56 by decide,sumN_add,lay6820block48]
  rw [show (2688:ℕ)=2632+56 by decide,sumN_add,lay6820block47]
  rw [show (2632:ℕ)=2576+56 by decide,sumN_add,lay6820block46]
  rw [show (2576:ℕ)=2520+56 by decide,sumN_add,lay6820block45]
  rw [show (2520:ℕ)=2464+56 by decide,sumN_add,lay6820block44]
  rw [show (2464:ℕ)=2408+56 by decide,sumN_add,lay6820block43]
  rw [show (2408:ℕ)=2352+56 by decide,sumN_add,lay6820block42]
  rw [show (2352:ℕ)=2296+56 by decide,sumN_add,lay6820block41]
  rw [show (2296:ℕ)=2240+56 by decide,sumN_add,lay6820block40]
  rw [show (2240:ℕ)=2184+56 by decide,sumN_add,lay6820block39]
  rw [show (2184:ℕ)=2128+56 by decide,sumN_add,lay6820block38]
  rw [show (2128:ℕ)=2072+56 by decide,sumN_add,lay6820block37]
  rw [show (2072:ℕ)=2016+56 by decide,sumN_add,lay6820block36]
  rw [show (2016:ℕ)=1960+56 by decide,sumN_add,lay6820block35]
  rw [show (1960:ℕ)=1904+56 by decide,sumN_add,lay6820block34]
  rw [show (1904:ℕ)=1848+56 by decide,sumN_add,lay6820block33]
  rw [show (1848:ℕ)=1792+56 by decide,sumN_add,lay6820block32]
  rw [show (1792:ℕ)=1736+56 by decide,sumN_add,lay6820block31]
  rw [show (1736:ℕ)=1680+56 by decide,sumN_add,lay6820block30]
  rw [show (1680:ℕ)=1624+56 by decide,sumN_add,lay6820block29]
  rw [show (1624:ℕ)=1568+56 by decide,sumN_add,lay6820block28]
  rw [show (1568:ℕ)=1512+56 by decide,sumN_add,lay6820block27]
  rw [show (1512:ℕ)=1456+56 by decide,sumN_add,lay6820block26]
  rw [show (1456:ℕ)=1400+56 by decide,sumN_add,lay6820block25]
  rw [show (1400:ℕ)=1344+56 by decide,sumN_add,lay6820block24]
  rw [show (1344:ℕ)=1288+56 by decide,sumN_add,lay6820block23]
  rw [show (1288:ℕ)=1232+56 by decide,sumN_add,lay6820block22]
  rw [show (1232:ℕ)=1176+56 by decide,sumN_add,lay6820block21]
  rw [show (1176:ℕ)=1120+56 by decide,sumN_add,lay6820block20]
  rw [show (1120:ℕ)=1064+56 by decide,sumN_add,lay6820block19]
  rw [show (1064:ℕ)=1008+56 by decide,sumN_add,lay6820block18]
  rw [show (1008:ℕ)=952+56 by decide,sumN_add,lay6820block17]
  rw [show (952:ℕ)=896+56 by decide,sumN_add,lay6820block16]
  rw [show (896:ℕ)=840+56 by decide,sumN_add,lay6820block15]
  rw [show (840:ℕ)=784+56 by decide,sumN_add,lay6820block14]
  rw [show (784:ℕ)=728+56 by decide,sumN_add,lay6820block13]
  rw [show (728:ℕ)=672+56 by decide,sumN_add,lay6820block12]
  rw [show (672:ℕ)=616+56 by decide,sumN_add,lay6820block11]
  rw [show (616:ℕ)=560+56 by decide,sumN_add,lay6820block10]
  rw [show (560:ℕ)=504+56 by decide,sumN_add,lay6820block9]
  rw [show (504:ℕ)=448+56 by decide,sumN_add,lay6820block8]
  rw [show (448:ℕ)=392+56 by decide,sumN_add,lay6820block7]
  rw [show (392:ℕ)=336+56 by decide,sumN_add,lay6820block6]
  rw [show (336:ℕ)=280+56 by decide,sumN_add,lay6820block5]
  rw [show (280:ℕ)=224+56 by decide,sumN_add,lay6820block4]
  rw [show (224:ℕ)=168+56 by decide,sumN_add,lay6820block3]
  rw [show (168:ℕ)=112+56 by decide,sumN_add,lay6820block2]
  rw [show (112:ℕ)=56+56 by decide,sumN_add,lay6820block1]
  rw [show (56:ℕ)=0+56 by decide,sumN_add,lay6820block0]
  rfl
end
end Koala6971.TrimBank
end
