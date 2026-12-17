import ProximityPrize.SubmissionLower.TrimBankCore

/-!
Adapted from `gunjoh001`'s Apache-2.0 submission `c11d6c77-7fbc-45c1-8195-5d4181863d49`
(commit `bddd19ea54ab6e7bc3d43ce37fd911525cefce78`, GPT-6) for 69.93 (`A = 179,506`,
`H = 34,203`, `h ≤ 2411`, `g = 48437`).
-/

-- Layer6971LayerBanks
set_option autoImplicit false
section
set_option Elab.async false
namespace Koala6993.TrimBank
open Koala6971
open K1 K1_13 K1_13_4 K1_13_4_2 K1_13_4_2_1
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
private def body6820 (q : ℕ) := LayerCard.debitRow (Bank.second).box 9120 15205 0 q
private theorem lay6820block0 : sumN (fun q => body6820 (0+q)) 56=6147193252886 := by decide +kernel
private theorem lay6820block1 : sumN (fun q => body6820 (56+q)) 56=41355597243142 := by decide +kernel
private theorem lay6820block2 : sumN (fun q => body6820 (112+q)) 56=110071309552246 := by decide +kernel
private theorem lay6820block3 : sumN (fun q => body6820 (168+q)) 56=211141363372646 := by decide +kernel
private theorem lay6820block4 : sumN (fun q => body6820 (224+q)) 56=343429864581846 := by decide +kernel
private theorem lay6820block5 : sumN (fun q => body6820 (280+q)) 56=505817991742406 := by decide +kernel
private theorem lay6820block6 : sumN (fun q => body6820 (336+q)) 56=697203996101942 := by decide +kernel
private theorem lay6820block7 : sumN (fun q => body6820 (392+q)) 56=916503201593126 := by decide +kernel
private theorem lay6820block8 : sumN (fun q => body6820 (448+q)) 56=1162648004833686 := by decide +kernel
private theorem lay6820block9 : sumN (fun q => body6820 (504+q)) 56=1434587875126406 := by decide +kernel
private theorem lay6820block10 : sumN (fun q => body6820 (560+q)) 56=1731289354459126 := by decide +kernel
private theorem lay6820block11 : sumN (fun q => body6820 (616+q)) 56=2051224358906884 := by decide +kernel
private theorem lay6820block12 : sumN (fun q => body6820 (672+q)) 56=2393167551403335 := by decide +kernel
private theorem lay6820block13 : sumN (fun q => body6820 (728+q)) 56=2756569290288863 := by decide +kernel
private theorem lay6820block14 : sumN (fun q => body6820 (784+q)) 56=3140460491904183 := by decide +kernel
private theorem lay6820block15 : sumN (fun q => body6820 (840+q)) 56=3543894836788943 := by decide +kernel
private theorem lay6820block16 : sumN (fun q => body6820 (896+q)) 56=3965948860851495 := by decide +kernel
private theorem lay6820block17 : sumN (fun q => body6820 (952+q)) 56=4405721955368895 := by decide +kernel
private theorem lay6820block18 : sumN (fun q => body6820 (1008+q)) 56=4862336366986903 := by decide +kernel
private theorem lay6820block19 : sumN (fun q => body6820 (1064+q)) 56=5334937197719983 := by decide +kernel
private theorem lay6820block20 : sumN (fun q => body6820 (1120+q)) 56=5821794993288753 := by decide +kernel
private theorem lay6820block21 : sumN (fun q => body6820 (1176+q)) 56=6297741237117729 := by decide +kernel
private theorem lay6820block22 : sumN (fun q => body6820 (1232+q)) 56=6736308849405289 := by decide +kernel
private theorem lay6820block23 : sumN (fun q => body6820 (1288+q)) 56=7138031926093660 := by decide +kernel
private theorem lay6820block24 : sumN (fun q => body6820 (1344+q)) 56=7502167352315713 := by decide +kernel
private theorem lay6820block25 : sumN (fun q => body6820 (1400+q)) 56=7830256408626953 := by decide +kernel
private theorem lay6820block26 : sumN (fun q => body6820 (1456+q)) 56=8123593593181969 := by decide +kernel
private theorem lay6820block27 : sumN (fun q => body6820 (1512+q)) 56=8383158918424409 := by decide +kernel
private theorem lay6820block28 : sumN (fun q => body6820 (1568+q)) 56=8609916700942305 := by decide +kernel
private theorem lay6820block29 : sumN (fun q => body6820 (1624+q)) 56=8804815561468073 := by decide +kernel
private theorem lay6820block30 : sumN (fun q => body6820 (1680+q)) 56=8968788424878513 := by decide +kernel
private theorem lay6820block31 : sumN (fun q => body6820 (1736+q)) 56=9102752520194809 := by decide +kernel
private theorem lay6820block32 : sumN (fun q => body6820 (1792+q)) 56=9207620300334204 := by decide +kernel
private theorem lay6820block33 : sumN (fun q => body6820 (1848+q)) 56=9284172968671825 := by decide +kernel
private theorem lay6820block34 : sumN (fun q => body6820 (1904+q)) 56=9333184229988633 := by decide +kernel
private theorem lay6820block35 : sumN (fun q => body6820 (1960+q)) 56=9355718367293473 := by decide +kernel
private theorem lay6820block36 : sumN (fun q => body6820 (2016+q)) 56=9352621014476649 := by decide +kernel
private theorem lay6820block37 : sumN (fun q => body6820 (2072+q)) 56=9324722109572849 := by decide +kernel
private theorem lay6820block38 : sumN (fun q => body6820 (2128+q)) 56=9272835894761145 := by decide +kernel
private theorem lay6820block39 : sumN (fun q => body6820 (2184+q)) 56=9197760916364993 := by decide +kernel
private theorem lay6820block40 : sumN (fun q => body6820 (2240+q)) 56=9100280024852233 := by decide +kernel
private theorem lay6820block41 : sumN (fun q => body6820 (2296+q)) 56=8983922118413969 := by decide +kernel
private theorem lay6820block42 : sumN (fun q => body6820 (2352+q)) 56=8863689306383737 := by decide +kernel
private theorem lay6820block43 : sumN (fun q => body6820 (2408+q)) 56=8744380040509953 := by decide +kernel
private theorem lay6820block44 : sumN (fun q => body6820 (2464+q)) 56=8625998282088649 := by decide +kernel
private theorem lay6820block45 : sumN (fun q => body6820 (2520+q)) 56=8508545196507601 := by decide +kernel
private theorem lay6820block46 : sumN (fun q => body6820 (2576+q)) 56=8392021673788697 := by decide +kernel
private theorem lay6820block47 : sumN (fun q => body6820 (2632+q)) 56=8276428328587937 := by decide +kernel
private theorem lay6820block48 : sumN (fun q => body6820 (2688+q)) 56=8161765500806323 := by decide +kernel
private theorem lay6820block49 : sumN (fun q => body6820 (2744+q)) 56=8048033291528916 := by decide +kernel
private theorem lay6820block50 : sumN (fun q => body6820 (2800+q)) 56=7935231707259668 := by decide +kernel
private theorem lay6820block51 : sumN (fun q => body6820 (2856+q)) 56=7823360748000084 := by decide +kernel
private theorem lay6820block52 : sumN (fun q => body6820 (2912+q)) 56=7712420413750164 := by decide +kernel
private theorem lay6820block53 : sumN (fun q => body6820 (2968+q)) 56=7602410704509908 := by decide +kernel
private theorem lay6820block54 : sumN (fun q => body6820 (3024+q)) 56=7493331620279316 := by decide +kernel
private theorem lay6820block55 : sumN (fun q => body6820 (3080+q)) 56=7385183161058388 := by decide +kernel
private theorem lay6820block56 : sumN (fun q => body6820 (3136+q)) 56=7277965326847124 := by decide +kernel
private theorem lay6820block57 : sumN (fun q => body6820 (3192+q)) 56=7171678117645524 := by decide +kernel
private theorem lay6820block58 : sumN (fun q => body6820 (3248+q)) 56=7066321533453588 := by decide +kernel
private theorem lay6820block59 : sumN (fun q => body6820 (3304+q)) 56=6961895574271316 := by decide +kernel
private theorem lay6820block60 : sumN (fun q => body6820 (3360+q)) 56=6858400240098708 := by decide +kernel
private theorem lay6820block61 : sumN (fun q => body6820 (3416+q)) 56=6755835530935764 := by decide +kernel
private theorem lay6820block62 : sumN (fun q => body6820 (3472+q)) 56=6654201446782484 := by decide +kernel
private theorem lay6820block63 : sumN (fun q => body6820 (3528+q)) 56=6553497987638868 := by decide +kernel
private theorem lay6820block64 : sumN (fun q => body6820 (3584+q)) 56=6453725153504916 := by decide +kernel
private theorem lay6820block65 : sumN (fun q => body6820 (3640+q)) 56=6354882944380628 := by decide +kernel
private theorem lay6820block66 : sumN (fun q => body6820 (3696+q)) 56=6256971360266004 := by decide +kernel
private theorem lay6820block67 : sumN (fun q => body6820 (3752+q)) 56=6159990401161044 := by decide +kernel
private theorem lay6820block68 : sumN (fun q => body6820 (3808+q)) 56=6063940067065748 := by decide +kernel
private theorem lay6820block69 : sumN (fun q => body6820 (3864+q)) 56=5968820357980116 := by decide +kernel
private theorem lay6820block70 : sumN (fun q => body6820 (3920+q)) 56=5874631273904148 := by decide +kernel
private theorem lay6820block71 : sumN (fun q => body6820 (3976+q)) 56=5781372814837844 := by decide +kernel
private theorem lay6820block72 : sumN (fun q => body6820 (4032+q)) 56=5689044980781204 := by decide +kernel
private theorem lay6820block73 : sumN (fun q => body6820 (4088+q)) 56=5597647771734228 := by decide +kernel
private theorem lay6820block74 : sumN (fun q => body6820 (4144+q)) 56=5507181187696916 := by decide +kernel
private theorem lay6820block75 : sumN (fun q => body6820 (4200+q)) 56=5417645228669268 := by decide +kernel
private theorem lay6820block76 : sumN (fun q => body6820 (4256+q)) 56=5329039894651284 := by decide +kernel
private theorem lay6820block77 : sumN (fun q => body6820 (4312+q)) 56=5241365185642964 := by decide +kernel
private theorem lay6820block78 : sumN (fun q => body6820 (4368+q)) 56=5154621101644308 := by decide +kernel
private theorem lay6820block79 : sumN (fun q => body6820 (4424+q)) 56=5068807642655316 := by decide +kernel
private theorem lay6820block80 : sumN (fun q => body6820 (4480+q)) 56=4983924808675988 := by decide +kernel
private theorem lay6820block81 : sumN (fun q => body6820 (4536+q)) 56=4899972599706324 := by decide +kernel
private theorem lay6820block82 : sumN (fun q => body6820 (4592+q)) 56=4816951015746324 := by decide +kernel
private theorem lay6820block83 : sumN (fun q => body6820 (4648+q)) 56=4734860056795988 := by decide +kernel
private theorem lay6820block84 : sumN (fun q => body6820 (4704+q)) 56=4653699722855316 := by decide +kernel
private theorem lay6820block85 : sumN (fun q => body6820 (4760+q)) 56=4573470013924308 := by decide +kernel
private theorem lay6820block86 : sumN (fun q => body6820 (4816+q)) 56=4494170930002964 := by decide +kernel
private theorem lay6820block87 : sumN (fun q => body6820 (4872+q)) 56=4415802471091284 := by decide +kernel
private theorem lay6820block88 : sumN (fun q => body6820 (4928+q)) 56=4338364637189268 := by decide +kernel
private theorem lay6820block89 : sumN (fun q => body6820 (4984+q)) 56=4261857428296916 := by decide +kernel
private theorem lay6820block90 : sumN (fun q => body6820 (5040+q)) 56=4186280844414228 := by decide +kernel
private theorem lay6820block91 : sumN (fun q => body6820 (5096+q)) 56=4111634885541204 := by decide +kernel
private theorem lay6820block92 : sumN (fun q => body6820 (5152+q)) 56=4037919551677844 := by decide +kernel
private theorem lay6820block93 : sumN (fun q => body6820 (5208+q)) 56=3965134842824148 := by decide +kernel
private theorem lay6820block94 : sumN (fun q => body6820 (5264+q)) 56=3893280758980116 := by decide +kernel
private theorem lay6820block95 : sumN (fun q => body6820 (5320+q)) 56=3822357300145748 := by decide +kernel
private theorem lay6820block96 : sumN (fun q => body6820 (5376+q)) 56=3752364466321044 := by decide +kernel
private theorem lay6820block97 : sumN (fun q => body6820 (5432+q)) 56=3683302257506004 := by decide +kernel
private theorem lay6820block98 : sumN (fun q => body6820 (5488+q)) 56=3615170673700628 := by decide +kernel
private theorem lay6820block99 : sumN (fun q => body6820 (5544+q)) 56=3547969714904916 := by decide +kernel
private theorem lay6820block100 : sumN (fun q => body6820 (5600+q)) 56=3481699381118868 := by decide +kernel
private theorem lay6820block101 : sumN (fun q => body6820 (5656+q)) 56=3416359672342484 := by decide +kernel
private theorem lay6820block102 : sumN (fun q => body6820 (5712+q)) 56=3351950588575764 := by decide +kernel
private theorem lay6820block103 : sumN (fun q => body6820 (5768+q)) 56=3288472129818708 := by decide +kernel
private theorem lay6820block104 : sumN (fun q => body6820 (5824+q)) 56=3225924296071316 := by decide +kernel
private theorem lay6820block105 : sumN (fun q => body6820 (5880+q)) 56=3164307087333588 := by decide +kernel
private theorem lay6820block106 : sumN (fun q => body6820 (5936+q)) 56=3103620503605524 := by decide +kernel
private theorem lay6820block107 : sumN (fun q => body6820 (5992+q)) 56=3043864544887124 := by decide +kernel
private theorem lay6820block108 : sumN (fun q => body6820 (6048+q)) 56=2985039211178388 := by decide +kernel
private theorem lay6820block109 : sumN (fun q => body6820 (6104+q)) 56=2927144502479316 := by decide +kernel
private theorem lay6820block110 : sumN (fun q => body6820 (6160+q)) 56=2870180418789908 := by decide +kernel
private theorem lay6820block111 : sumN (fun q => body6820 (6216+q)) 56=2814146960110164 := by decide +kernel
private theorem lay6820block112 : sumN (fun q => body6820 (6272+q)) 56=2759044126440084 := by decide +kernel
private theorem lay6820block113 : sumN (fun q => body6820 (6328+q)) 56=2704871917779668 := by decide +kernel
private theorem lay6820block114 : sumN (fun q => body6820 (6384+q)) 56=2651630334128916 := by decide +kernel
private theorem lay6820block115 : sumN (fun q => body6820 (6440+q)) 56=2599319375487828 := by decide +kernel
private theorem lay6820block116 : sumN (fun q => body6820 (6496+q)) 56=2547939041856404 := by decide +kernel
private theorem lay6820block117 : sumN (fun q => body6820 (6552+q)) 56=2497489333234644 := by decide +kernel
private theorem lay6820block118 : sumN (fun q => body6820 (6608+q)) 56=2447970249622548 := by decide +kernel
private theorem lay6820block119 : sumN (fun q => body6820 (6664+q)) 56=2399381791020116 := by decide +kernel
private theorem lay6820block120 : sumN (fun q => body6820 (6720+q)) 56=2351723957427348 := by decide +kernel
private theorem lay6820block121 : sumN (fun q => body6820 (6776+q)) 45=1855873188519090 := by decide +kernel
theorem layerFee6820 : LayerCard.cost (Bank.second).box 0 15205 0 = 633415345784184101 := by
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
end Koala6993.TrimBank
end
