import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Leaves
open _root_.Research6969.PhysicalWindow (Cover)
open _root_.Research6966.Leaf86 (Positive positive)
open Koala6978.Band78.RectPowerS2 (entryOfBank)

private theorem lbank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev lbank_34_1 : P1_7.Bank := ⟨⟨2895, 4019, 900, 491000⟩, 746214748323840, 7353474279522⟩
theorem lbank_34_1_ok : P3_7_1.BankOK lbank_34_1 :=
  lbank_ok 2895 4019 900 491000 746214748323840 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_1 : Cover (Positive (entryOfBank lbank_34_1 34 1 14 143 128511 468249 22751)) 2559 2414 [2559] := ⟨by decide, by decide, positive [22, 30, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_2 : P1_7.Bank := ⟨⟨2698, 3742, 856, 490000⟩, 613448394997760, 5619179720065⟩
theorem lbank_34_2_ok : P3_7_1.BankOK lbank_34_2 :=
  lbank_ok 2698 3742 856 490000 613448394997760 5619179720065 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_2 : Cover (Positive (entryOfBank lbank_34_2 34 2 13 181 257023 469085 20915)) 2559 2414 [2559] := ⟨by decide, by decide, positive [24, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_3 : P1_7.Bank := ⟨⟨2305, 3215, 717, 490000⟩, 376966739394560, 3003179990151⟩
theorem lbank_34_3_ok : P3_7_1.BankOK lbank_34_3 :=
  lbank_ok 2305 3215 717 490000 376966739394560 3003179990151 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_3 : Cover (Positive (entryOfBank lbank_34_3 34 3 12 243 385535 468857 21143)) 2559 2414 [2559] := ⟨by decide, by decide, positive [25, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_4 : P1_7.Bank := ⟨⟨2875, 3991, 896, 490000⟩, 732236922486784, 7164886072615⟩
theorem lbank_34_4_ok : P3_7_1.BankOK lbank_34_4 :=
  lbank_ok 2875 3991 896 490000 732236922486784 7164886072615 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_4 : Cover (Positive (entryOfBank lbank_34_4 34 4 11 309 514047 463926 26074)) 2559 2414 [2559] := ⟨by decide, by decide, positive [27, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_5 : P1_7.Bank := ⟨⟨2933, 4073, 900, 490000⟩, 768334341341184, 7676461466367⟩
theorem lbank_34_5_ok : P3_7_1.BankOK lbank_34_5 :=
  lbank_ok 2933 4073 900 490000 768334341341184 7676461466367 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_5 : Cover (Positive (entryOfBank lbank_34_5 34 5 10 411 642559 450247 39753)) 2559 2414 [2559] := ⟨by decide, by decide, positive [29, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_6 : P1_7.Bank := ⟨⟨2882, 4007, 881, 490000⟩, 726869413724160, 7163179579726⟩
theorem lbank_34_6_ok : P3_7_1.BankOK lbank_34_6 :=
  lbank_ok 2882 4007 881 490000 726869413724160 7163179579726 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_6 : Cover (Positive (entryOfBank lbank_34_6 34 6 9 635 771071 443043 46957)) 2559 2414 [2559] := ⟨by decide, by decide, positive [31, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_7 : P1_7.Bank := ⟨⟨2887, 4010, 885, 490000⟩, 732210648317952, 7205817141469⟩
theorem lbank_34_7_ok : P3_7_1.BankOK lbank_34_7 :=
  lbank_ok 2887 4010 885 490000 732210648317952 7205817141469 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_7 : Cover (Positive (entryOfBank lbank_34_7 34 7 8 1053 899583 428301 61699)) 2559 2414 [2559] := ⟨by decide, by decide, positive [33, 34] (by decide +kernel), rfl⟩

abbrev lbank_38_1 : P1_7.Bank := ⟨⟨2800, 3906, 876, 400000⟩, 678421496070144, 6568680482696⟩
theorem lbank_38_1_ok : P3_7_1.BankOK lbank_38_1 :=
  lbank_ok 2800 3906 876 400000 678421496070144 6568680482696 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_1 : Cover (Positive (entryOfBank lbank_38_1 38 1 15 113 128511 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [27, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_2 : P1_7.Bank := ⟨⟨2590, 3613, 805, 400000⟩, 534350154956800, 4785054805915⟩
theorem lbank_38_2_ok : P3_7_1.BankOK lbank_38_2 :=
  lbank_ok 2590 3613 805 400000 534350154956800 4785054805915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_2 : Cover (Positive (entryOfBank lbank_38_2 38 2 14 131 257023 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [27, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_3 : P1_7.Bank := ⟨⟨2751, 3819, 840, 490000⟩, 631692050038784, 5912980025295⟩
theorem lbank_38_3_ok : P3_7_1.BankOK lbank_38_3 :=
  lbank_ok 2751 3819 840 490000 631692050038784 5912980025295 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_3 : Cover (Positive (entryOfBank lbank_38_3 38 3 13 157 385535 468615 21385)) 2559 2414 [2559] := ⟨by decide, by decide, positive [30, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_4 : P1_7.Bank := ⟨⟨2368, 3280, 723, 490000⟩, 402972137226240, 3223937882217⟩
theorem lbank_38_4_ok : P3_7_1.BankOK lbank_38_4 :=
  lbank_ok 2368 3280 723 490000 402972137226240 3223937882217 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_4 : Cover (Positive (entryOfBank lbank_38_4 38 4 12 195 514047 471524 18476)) 2559 2414 [2559] := ⟨by decide, by decide, positive [31, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_5 : P1_7.Bank := ⟨⟨2697, 3747, 842, 490000⟩, 605345827520512, 5571703733461⟩
theorem lbank_38_5_ok : P3_7_1.BankOK lbank_38_5 :=
  lbank_ok 2697 3747 842 490000 605345827520512 5571703733461 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_5 : Cover (Positive (entryOfBank lbank_38_5 38 5 11 235 642559 462725 27275)) 2559 2414 [2559] := ⟨by decide, by decide, positive [34, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_6 : P1_7.Bank := ⟨⟨2851, 3962, 876, 490000⟩, 706420592345088, 6876851898136⟩
theorem lbank_38_6_ok : P3_7_1.BankOK lbank_38_6 :=
  lbank_ok 2851 3962 876 490000 706420592345088 6876851898136 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_6 : Cover (Positive (entryOfBank lbank_38_6 38 6 10 279 771071 457803 32197)) 2559 2414 [2559] := ⟨by decide, by decide, positive [35, 38] (by decide +kernel), rfl⟩

abbrev lbank_45_1 : P1_7.Bank := ⟨⟨2870, 4004, 897, 400000⟩, 730001877237760, 7246615439504⟩
theorem lbank_45_1_ok : P3_7_1.BankOK lbank_45_1 :=
  lbank_ok 2870 4004 897 400000 730001877237760 7246615439504 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_1 : Cover (Positive (entryOfBank lbank_45_1 45 1 16 87 128511 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [37, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_2 : P1_7.Bank := ⟨⟨2740, 3823, 854, 400000⟩, 633946558955520, 6009687859362⟩
theorem lbank_45_2_ok : P3_7_1.BankOK lbank_45_2 :=
  lbank_ok 2740 3823 854 400000 633946558955520 6009687859362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_2 : Cover (Positive (entryOfBank lbank_45_2 45 2 15 93 257023 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [37, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_3 : P1_7.Bank := ⟨⟨2780, 3879, 866, 400000⟩, 661831384039424, 6366515074582⟩
theorem lbank_45_3_ok : P3_7_1.BankOK lbank_45_3 :=
  lbank_ok 2780 3879 866 400000 661831384039424 6366515074582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_3 : Cover (Positive (entryOfBank lbank_45_3 45 3 14 99 385535 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [37, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_4 : P1_7.Bank := ⟨⟨2570, 3585, 795, 400000⟩, 520199111966720, 4621535769631⟩
theorem lbank_45_4_ok : P3_7_1.BankOK lbank_45_4 :=
  lbank_ok 2570 3585 795 400000 520199111966720 4621535769631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4 : Cover (Positive (entryOfBank lbank_45_4 45 4 13 109 514047 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [39, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_5 : P1_7.Bank := ⟨⟨2655, 3664, 824, 490000⟩, 574938205388800, 5097571763393⟩
theorem lbank_45_5_ok : P3_7_1.BankOK lbank_45_5 :=
  lbank_ok 2655 3664 824 490000 574938205388800 5097571763393 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5 : Cover (Positive (entryOfBank lbank_45_5 45 5 12 123 642559 468050 21950)) 2559 2414 [2559] := ⟨by decide, by decide, positive [42, 45] (by decide +kernel), rfl⟩

abbrev lbank_52_1 : P1_7.Bank := ⟨⟨2860, 3990, 894, 400000⟩, 722478575124480, 7146692989483⟩
theorem lbank_52_1_ok : P3_7_1.BankOK lbank_52_1 :=
  lbank_ok 2860 3990 894 400000 722478575124480 7146692989483 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_1 : Cover (Positive (entryOfBank lbank_52_1 52 1 18 77 128511 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [45, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_2 : P1_7.Bank := ⟨⟨2790, 3892, 869, 400000⟩, 668928047841280, 6452808993948⟩
theorem lbank_52_2_ok : P3_7_1.BankOK lbank_52_2 :=
  lbank_ok 2790 3892 869 400000 668928047841280 6452808993948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_2 : Cover (Positive (entryOfBank lbank_52_2 52 2 17 79 257023 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [46, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_3 : P1_7.Bank := ⟨⟨2780, 3879, 866, 400000⟩, 661831384039424, 6366515074582⟩
theorem lbank_52_3_ok : P3_7_1.BankOK lbank_52_3 :=
  lbank_ok 2780 3879 866 400000 661831384039424 6366515074582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_3 : Cover (Positive (entryOfBank lbank_52_3 52 3 16 81 385535 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [46, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_4 : P1_7.Bank := ⟨⟨2570, 3585, 795, 400000⟩, 520199111966720, 4621535769631⟩
theorem lbank_52_4_ok : P3_7_1.BankOK lbank_52_4 :=
  lbank_ok 2570 3585 795 400000 520199111966720 4621535769631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_4 : Cover (Positive (entryOfBank lbank_52_4 52 4 15 85 514047 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [47, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_5 : P1_7.Bank := ⟨⟨2370, 3306, 735, 400000⟩, 408808094433280, 3349548138198⟩
theorem lbank_52_5_ok : P3_7_1.BankOK lbank_52_5 :=
  lbank_ok 2370 3306 735 400000 408808094433280 3349548138198 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_5 : Cover (Positive (entryOfBank lbank_52_5 52 5 14 89 642559 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [49, 52] (by decide +kernel), rfl⟩

abbrev lbank_58_1 : P1_7.Bank := ⟨⟨2860, 3990, 890, 400000⟩, 720029901127680, 7121842293604⟩
theorem lbank_58_1_ok : P3_7_1.BankOK lbank_58_1 :=
  lbank_ok 2860 3990 890 400000 720029901127680 7121842293604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_1 : Cover (Positive (entryOfBank lbank_58_1 58 1 19 71 128511 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [52, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_2 : P1_7.Bank := ⟨⟨2820, 3934, 878, 400000⟩, 690522006224896, 6733485050560⟩
theorem lbank_58_2_ok : P3_7_1.BankOK lbank_58_2 :=
  lbank_ok 2820 3934 878 400000 690522006224896 6733485050560 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_2 : Cover (Positive (entryOfBank lbank_58_2 58 2 18 71 257023 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [53, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_3 : P1_7.Bank := ⟨⟨2839, 3950, 895, 490000⟩, 711239705559040, 6924425284952⟩
theorem lbank_58_3_ok : P3_7_1.BankOK lbank_58_3 :=
  lbank_ok 2839 3950 895 490000 711239705559040 6924425284952 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_3 : Cover (Positive (entryOfBank lbank_58_3 58 3 17 67 385535 475390 14610)) 2559 2414 [2559] := ⟨by decide, by decide, positive [52, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_4 : P1_7.Bank := ⟨⟨2827, 3920, 877, 490000⟩, 693769642442752, 6650714022616⟩
theorem lbank_58_4_ok : P3_7_1.BankOK lbank_58_4 :=
  lbank_ok 2827 3920 877 490000 693769642442752 6650714022616 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4 : Cover (Positive (entryOfBank lbank_58_4 58 4 16 67 514047 475807 14193)) 2559 2414 [2559] := ⟨by decide, by decide, positive [53, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_5 : P1_7.Bank := ⟨⟨2706, 3761, 833, 490000⟩, 604934577061888, 5592149934812⟩
theorem lbank_58_5_ok : P3_7_1.BankOK lbank_58_5 :=
  lbank_ok 2706 3761 833 490000 604934577061888 5592149934812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_5 : Cover (Positive (entryOfBank lbank_58_5 58 5 15 69 642559 475298 14702)) 2559 2414 [2559] := ⟨by decide, by decide, positive [55, 58] (by decide +kernel), rfl⟩

abbrev lbank_64_1 : P1_7.Bank := ⟨⟨2840, 3962, 884, 400000⟩, 705173077360640, 6925622436142⟩
theorem lbank_64_1_ok : P3_7_1.BankOK lbank_64_1 :=
  lbank_ok 2840 3962 884 400000 705173077360640 6925622436142 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_1 : Cover (Positive (entryOfBank lbank_64_1 64 1 20 67 128511 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [59, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_2 : P1_7.Bank := ⟨⟨2720, 3795, 848, 400000⟩, 620302734196736, 5837006450518⟩
theorem lbank_64_2_ok : P3_7_1.BankOK lbank_64_2 :=
  lbank_ok 2720 3795 848 400000 620302734196736 5837006450518 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_2 : Cover (Positive (entryOfBank lbank_64_2 64 2 19 67 257023 384000 16000)) 2559 2414 [2559] := ⟨by decide, by decide, positive [60, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_3 : P1_7.Bank := ⟨⟨2811, 3885, 900, 490000⟩, 698529052360704, 6592200832437⟩
theorem lbank_64_3_ok : P3_7_1.BankOK lbank_64_3 :=
  lbank_ok 2811 3885 900 490000 698529052360704 6592200832437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_3 : Cover (Positive (entryOfBank lbank_64_3 64 3 18 61 385535 479303 10697)) 2559 2414 [2559] := ⟨by decide, by decide, positive [55, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_4 : P1_7.Bank := ⟨⟨2840, 3941, 891, 490000⟩, 709395151847424, 6849875305393⟩
theorem lbank_64_4_ok : P3_7_1.BankOK lbank_64_4 :=
  lbank_ok 2840 3941 891 490000 709395151847424 6849875305393 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_4 : Cover (Positive (entryOfBank lbank_64_4 64 4 17 59 514047 475237 14763)) 2559 2414 [2559] := ⟨by decide, by decide, positive [60, 64] (by decide +kernel), rfl⟩

abbrev extra90 : P1_7.Bank := ⟨⟨2888, 4009, 900, 491000⟩, 742177286651904, 7294695368607⟩
theorem extra90_ok : P3_7_1.BankOK extra90 :=
  lbank_ok 2888 4009 900 491000 742177286651904 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext90 : Cover (Positive (entryOfBank extra90 90 4 17 44 514047 478769 12231)) 2559 2414 [2559] := ⟨by decide, by decide, positive [87, 90] (by decide +kernel), rfl⟩

abbrev extra84 : P1_7.Bank := ⟨⟨2689, 3731, 838, 491000⟩, 599165020405760, 5475145033307⟩
theorem extra84_ok : P3_7_1.BankOK extra84 :=
  lbank_ok 2689 3731 838 491000 599165020405760 5475145033307 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext84 : Cover (Positive (entryOfBank extra84 84 4 17 45 514047 477382 13618)) 2559 2414 [2559] := ⟨by decide, by decide, positive [81, 84] (by decide +kernel), rfl⟩

abbrev extra80 : P1_7.Bank := ⟨⟨2673, 3694, 831, 491000⟩, 587461516328960, 5267733986880⟩
theorem extra80_ok : P3_7_1.BankOK extra80 :=
  lbank_ok 2673 3694 831 491000 587461516328960 5267733986880 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext80 : Cover (Positive (entryOfBank extra80 80 4 17 47 514047 476861 14139)) 2559 2414 [2559] := ⟨by decide, by decide, positive [77, 80] (by decide +kernel), rfl⟩

abbrev extra78 : P1_7.Bank := ⟨⟨2799, 3900, 858, 491000⟩, 667294430658560, 6431597734985⟩
theorem extra78_ok : P3_7_1.BankOK extra78 :=
  lbank_ok 2799 3900 858 491000 667294430658560 6431597734985 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext78 : Cover (Positive (entryOfBank extra78 78 4 17 49 514047 476314 14686)) 2559 2414 [2559] := ⟨by decide, by decide, positive [75, 78] (by decide +kernel), rfl⟩

abbrev extra74 : P1_7.Bank := ⟨⟨2481, 3456, 769, 491000⟩, 468743159808000, 4002288423817⟩
theorem extra74_ok : P3_7_1.BankOK extra74 :=
  lbank_ok 2481 3456 769 491000 468743159808000 4002288423817 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext74 : Cover (Positive (entryOfBank extra74 74 4 17 51 514047 478193 12807)) 2559 2414 [2559] := ⟨by decide, by decide, positive [71, 74] (by decide +kernel), rfl⟩

abbrev extra72 : P1_7.Bank := ⟨⟨2640, 3659, 802, 491000⟩, 556148469268480, 4969557575545⟩
theorem extra72_ok : P3_7_1.BankOK extra72 :=
  lbank_ok 2640 3659 802 491000 556148469268480 4969557575545 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext72 : Cover (Positive (entryOfBank extra72 72 4 17 53 514047 476182 14818)) 2559 2414 [2559] := ⟨by decide, by decide, positive [69, 72] (by decide +kernel), rfl⟩

abbrev extra70 : P1_7.Bank := ⟨⟨2707, 3739, 839, 491000⟩, 608739314892800, 5518161013903⟩
theorem extra70_ok : P3_7_1.BankOK extra70 :=
  lbank_ok 2707 3739 839 491000 608739314892800 5518161013903 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext70 : Cover (Positive (entryOfBank extra70 70 4 17 55 514047 477487 13513)) 2559 2414 [2559] := ⟨by decide, by decide, positive [67, 70] (by decide +kernel), rfl⟩

abbrev extra68 : P1_7.Bank := ⟨⟨2466, 3428, 755, 491000⟩, 456020146520064, 3843510250147⟩
theorem extra68_ok : P3_7_1.BankOK extra68 :=
  lbank_ok 2466 3428 755 491000 456020146520064 3843510250147 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext68 : Cover (Positive (entryOfBank extra68 68 4 17 57 514047 479091 11909)) 2559 2414 [2559] := ⟨by decide, by decide, positive [64, 68] (by decide +kernel), rfl⟩

abbrev extra66 : P1_7.Bank := ⟨⟨2431, 3357, 751, 491000⟩, 439877241929728, 3578196424284⟩
theorem extra66_ok : P3_7_1.BankOK extra66 :=
  lbank_ok 2431 3357 751 491000 439877241929728 3578196424284 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext66 : Cover (Positive (entryOfBank extra66 66 4 17 59 514047 479616 11384)) 2559 2414 [2559] := ⟨by decide, by decide, positive [61, 66] (by decide +kernel), rfl⟩

abbrev extra64 : P1_7.Bank := ⟨⟨2704, 3752, 847, 491000⟩, 611607350607872, 5621462305656⟩
theorem extra64_ok : P3_7_1.BankOK extra64 :=
  lbank_ok 2704 3752 847 491000 611607350607872 5621462305656 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem ext64 : Cover (Positive (entryOfBank extra64 64 4 17 61 514047 474355 16645)) 2559 2414 [2559] := ⟨by decide, by decide, positive [61, 64] (by decide +kernel), rfl⟩

end Koala6978.Mid80.Leaves
