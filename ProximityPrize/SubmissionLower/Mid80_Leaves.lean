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

abbrev lbank_34_1_14_173 : P1_7.Bank := ⟨⟨2881, 3999, 900, 491000⟩, 738151398375424, 7236237213692⟩
theorem lbank_34_1_14_173_ok : P3_7_1.BankOK lbank_34_1_14_173 :=
  lbank_ok 2881 3999 900 491000 738151398375424 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_1_14_173 : Cover (Positive (entryOfBank lbank_34_1_14_173 34 1 14 173 128471 468729 22271)) 2599 2404 [2599] := ⟨by decide, by decide, positive [20, 23, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_2_13_217 : P1_7.Bank := ⟨⟨2899, 4025, 900, 491000⟩, 748527065497600, 7388895963767⟩
theorem lbank_34_2_13_217_ok : P3_7_1.BankOK lbank_34_2_13_217 :=
  lbank_ok 2899 4025 900 491000 748527065497600 7388895963767 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_2_13_217 : Cover (Positive (entryOfBank lbank_34_2_13_217 34 2 13 217 256943 461909 29091)) 2599 2404 [2599] := ⟨by decide, by decide, positive [21, 24, 33, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_3_12_267 : P1_7.Bank := ⟨⟨2909, 4040, 900, 491000⟩, 754324391854080, 7477958061322⟩
theorem lbank_34_3_12_267_ok : P3_7_1.BankOK lbank_34_3_12_267 :=
  lbank_ok 2909 4040 900 491000 754324391854080 7477958061322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_3_12_267 : Cover (Positive (entryOfBank lbank_34_3_12_267 34 3 12 267 385415 452756 38244)) 2599 2404 [2599] := ⟨by decide, by decide, positive [22, 25, 32, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_4_11_313 : P1_7.Bank := ⟨⟨2917, 4052, 900, 491000⟩, 758979258744832, 7549731742946⟩
theorem lbank_34_4_11_313_ok : P3_7_1.BankOK lbank_34_4_11_313 :=
  lbank_ok 2917 4052 900 491000 758979258744832 7549731742946 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_4_11_313 : Cover (Positive (entryOfBank lbank_34_4_11_313 34 4 11 313 513887 438904 52096)) 2599 2404 [2599] := ⟨by decide, by decide, positive [23, 25, 29, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_5_10_411 : P1_7.Bank := ⟨⟨2923, 4061, 900, 491000⟩, 762480328966144, 7603868694653⟩
theorem lbank_34_5_10_411_ok : P3_7_1.BankOK lbank_34_5_10_411 :=
  lbank_ok 2923 4061 900 491000 762480328966144 7603868694653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_5_10_411 : Cover (Positive (entryOfBank lbank_34_5_10_411 34 5 10 411 642359 426564 64436)) 2599 2404 [2599] := ⟨by decide, by decide, positive [24, 27, 32, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_6_9_635 : P1_7.Bank := ⟨⟨2930, 4071, 900, 491000⟩, 766575657615360, 7664330060888⟩
theorem lbank_34_6_9_635_ok : P3_7_1.BankOK lbank_34_6_9_635 :=
  lbank_ok 2930 4071 900 491000 766575657615360 7664330060888 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_6_9_635 : Cover (Positive (entryOfBank lbank_34_6_9_635 34 6 9 635 770831 408003 82997)) 2599 2404 [2599] := ⟨by decide, by decide, positive [27, 33, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_7_8_569 : P1_7.Bank := ⟨⟨2635, 3661, 811, 491000⟩, 558507270078464, 5021719615336⟩
theorem lbank_34_7_8_569_ok : P3_7_1.BankOK lbank_34_7_8_569 :=
  lbank_ok 2635 3661 811 491000 558507270078464 5021719615336 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_7_8_569 : Cover (Positive (entryOfBank lbank_34_7_8_569 34 7 8 569 899303 405665 85335)) 2599 2404 [2599] := ⟨by decide, by decide, positive [26, 28, 31, 34] (by decide +kernel), rfl⟩

abbrev lbank_36_7_8_329 : P1_7.Bank := ⟨⟨2931, 4072, 900, 491000⟩, 767161649332224, 7670394131466⟩
theorem lbank_36_7_8_329_ok : P3_7_1.BankOK lbank_36_7_8_329 :=
  lbank_ok 2931 4072 900 491000 767161649332224 7670394131466 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_36_7_8_329 : Cover (Positive (entryOfBank lbank_36_7_8_329 36 7 8 329 899303 405166 85834)) 2599 2404 [2599] := ⟨by decide, by decide, positive [30, 34, 36] (by decide +kernel), rfl⟩

abbrev lbank_38_1_15_125 : P1_7.Bank := ⟨⟨2889, 4011, 900, 491000⟩, 742753358315520, 7306425461478⟩
theorem lbank_38_1_15_125_ok : P3_7_1.BankOK lbank_38_1_15_125 :=
  lbank_ok 2889 4011 900 491000 742753358315520 7306425461478 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_1_15_125 : Cover (Positive (entryOfBank lbank_38_1_15_125 38 1 15 125 128471 470146 20854)) 2599 2404 [2599] := ⟨by decide, by decide, positive [23, 25, 30, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_2_14_145 : P1_7.Bank := ⟨⟨2905, 4034, 900, 491000⟩, 752002627010560, 7442246034332⟩
theorem lbank_38_2_14_145_ok : P3_7_1.BankOK lbank_38_2_14_145 :=
  lbank_ok 2905 4034 900 491000 752002627010560 7442246034332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_2_14_145 : Cover (Positive (entryOfBank lbank_38_2_14_145 38 2 14 145 256943 462973 28027)) 2599 2404 [2599] := ⟨by decide, by decide, positive [24, 26, 30, 35, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_3_13_157 : P1_7.Bank := ⟨⟨2915, 4049, 900, 491000⟩, 757814124871680, 7531744558267⟩
theorem lbank_38_3_13_157_ok : P3_7_1.BankOK lbank_38_3_13_157 :=
  lbank_ok 2915 4049 900 491000 757814124871680 7531744558267 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_3_13_157 : Cover (Positive (entryOfBank lbank_38_3_13_157 38 3 13 157 385415 452147 38853)) 2599 2404 [2599] := ⟨by decide, by decide, positive [25, 27, 30, 32, 34, 36, 37, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_4_12_195 : P1_7.Bank := ⟨⟨2922, 4059, 900, 491000⟩, 761896226783232, 7591815503182⟩
theorem lbank_38_4_12_195_ok : P3_7_1.BankOK lbank_38_4_12_195 :=
  lbank_ok 2922 4059 900 491000 761896226783232 7591815503182 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_4_12_195 : Cover (Positive (entryOfBank lbank_38_4_12_195 38 4 12 195 513887 442492 48508)) 2599 2404 [2599] := ⟨by decide, by decide, positive [28, 32, 35, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_5_11_235 : P1_7.Bank := ⟨⟨2928, 4067, 900, 491000⟩, 765404382756864, 7640106403786⟩
theorem lbank_38_5_11_235_ok : P3_7_1.BankOK lbank_38_5_11_235 :=
  lbank_ok 2928 4067 900 491000 765404382756864 7640106403786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_5_11_235 : Cover (Positive (entryOfBank lbank_38_5_11_235 38 5 11 235 642359 429995 61005)) 2599 2404 [2599] := ⟨by decide, by decide, positive [30, 35, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_6_10_279 : P1_7.Bank := ⟨⟨2935, 4078, 900, 491000⟩, 769507978117120, 7706847137252⟩
theorem lbank_38_6_10_279_ok : P3_7_1.BankOK lbank_38_6_10_279 :=
  lbank_ok 2935 4078 900 491000 769507978117120 7706847137252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_6_10_279 : Cover (Positive (entryOfBank lbank_38_6_10_279 38 6 10 279 770831 412494 78506)) 2599 2404 [2599] := ⟨by decide, by decide, positive [32, 37, 38] (by decide +kernel), rfl⟩

abbrev lbank_45_1_15_83 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_45_1_15_83_ok : P3_7_1.BankOK lbank_45_1_15_83 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_1_15_83 : Cover (Positive (entryOfBank lbank_45_1_15_83 45 1 15 83 128471 473603 17397)) 2599 2404 [2599] := ⟨by decide, by decide, positive [30, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_2_14_87 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_45_2_14_87_ok : P3_7_1.BankOK lbank_45_2_14_87 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_2_14_87 : Cover (Positive (entryOfBank lbank_45_2_14_87 45 2 14 87 256943 472446 18554)) 2599 2404 [2599] := ⟨by decide, by decide, positive [31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_3_13_93 : P1_7.Bank := ⟨⟨2898, 4024, 900, 491000⟩, 747948631916544, 7382984300042⟩
theorem lbank_45_3_13_93_ok : P3_7_1.BankOK lbank_45_3_13_93 :=
  lbank_ok 2898 4024 900 491000 747948631916544 7382984300042 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_3_13_93 : Cover (Positive (entryOfBank lbank_45_3_13_93 45 3 13 93 385415 470844 20156)) 2599 2404 [2599] := ⟨by decide, by decide, positive [33, 35, 37, 39, 41, 43, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_4_12_97 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_45_4_12_97_ok : P3_7_1.BankOK lbank_45_4_12_97 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4_12_97 : Cover (Positive (entryOfBank lbank_45_4_12_97 45 4 12 97 513887 469626 21374)) 2599 2404 [2599] := ⟨by decide, by decide, positive [34, 37, 40, 42, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_5_11_101 : P1_7.Bank := ⟨⟨2909, 4040, 900, 491000⟩, 754324391854080, 7477958061322⟩
theorem lbank_45_5_11_101_ok : P3_7_1.BankOK lbank_45_5_11_101 :=
  lbank_ok 2909 4040 900 491000 754324391854080 7477958061322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5_11_101 : Cover (Positive (entryOfBank lbank_45_5_11_101 45 5 11 101 642359 468178 22822)) 2599 2404 [2599] := ⟨by decide, by decide, positive [36, 39, 42, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_6_0_91 : P1_7.Bank := ⟨⟨2903, 4031, 900, 491000⟩, 750843161739264, 7424433639148⟩
theorem lbank_45_6_0_91_ok : P3_7_1.BankOK lbank_45_6_0_91 :=
  lbank_ok 2903 4031 900 491000 750843161739264 7424433639148 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_6_0_91 : Cover (Positive (entryOfBank lbank_45_6_0_91 45 6 0 91 770831 461097 29903)) 2599 2404 [2599] := ⟨by decide, by decide, positive [45] (by decide +kernel), rfl⟩

abbrev lbank_47_6_0_75 : P1_7.Bank := ⟨⟨2906, 4035, 900, 491000⟩, 752582713933824, 7448189958362⟩
theorem lbank_47_6_0_75_ok : P3_7_1.BankOK lbank_47_6_0_75 :=
  lbank_ok 2906 4035 900 491000 752582713933824 7448189958362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_6_0_75 : Cover (Positive (entryOfBank lbank_47_6_0_75 47 6 0 75 770831 410785 80215)) 2599 2404 [2599] := ⟨by decide, by decide, positive [47] (by decide +kernel), rfl⟩

abbrev lbank_52_1_18_77 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_52_1_18_77_ok : P3_7_1.BankOK lbank_52_1_18_77 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_1_18_77 : Cover (Positive (entryOfBank lbank_52_1_18_77 52 1 18 77 128471 475660 15340)) 2599 2404 [2599] := ⟨by decide, by decide, positive [39, 46, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_2_17_79 : P1_7.Bank := ⟨⟨2897, 4022, 900, 491000⟩, 747370434527232, 7371170634916⟩
theorem lbank_52_2_17_79_ok : P3_7_1.BankOK lbank_52_2_17_79 :=
  lbank_ok 2897 4022 900 491000 747370434527232 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_2_17_79 : Cover (Positive (entryOfBank lbank_52_2_17_79 52 2 17 79 256943 474918 16082)) 2599 2404 [2599] := ⟨by decide, by decide, positive [39, 45, 50, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_3_16_77 : P1_7.Bank := ⟨⟨2895, 4020, 900, 491000⟩, 746214748323840, 7359369846882⟩
theorem lbank_52_3_16_77_ok : P3_7_1.BankOK lbank_52_3_16_77 :=
  lbank_ok 2895 4020 900 491000 746214748323840 7359369846882 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_3_16_77 : Cover (Positive (entryOfBank lbank_52_3_16_77 52 3 16 77 385415 475013 15987)) 2599 2404 [2599] := ⟨by decide, by decide, positive [38, 42, 46, 49, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_4_15_77 : P1_7.Bank := ⟨⟨2894, 4018, 900, 491000⟩, 745637259509760, 7347581928732⟩
theorem lbank_52_4_15_77_ok : P3_7_1.BankOK lbank_52_4_15_77 :=
  lbank_ok 2894 4018 900 491000 745637259509760 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_4_15_77 : Cover (Positive (entryOfBank lbank_52_4_15_77 52 4 15 77 513887 474670 16330)) 2599 2404 [2599] := ⟨by decide, by decide, positive [38, 41, 44, 47, 49, 51, 52] (by decide +kernel), rfl⟩

abbrev lbank_52_5_14_79 : P1_7.Bank := ⟨⟨2896, 4021, 900, 491000⟩, 746792473329664, 7365268631713⟩
theorem lbank_52_5_14_79_ok : P3_7_1.BankOK lbank_52_5_14_79 :=
  lbank_ok 2896 4021 900 491000 746792473329664 7365268631713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_5_14_79 : Cover (Positive (entryOfBank lbank_52_5_14_79 52 5 14 79 642359 473687 17313)) 2599 2404 [2599] := ⟨by decide, by decide, positive [40, 44, 48, 51, 52] (by decide +kernel), rfl⟩

abbrev lbank_58_1_19_71 : P1_7.Bank := ⟨⟨2890, 4012, 900, 491000⟩, 743329666170880, 7312295321506⟩
theorem lbank_58_1_19_71_ok : P3_7_1.BankOK lbank_58_1_19_71 :=
  lbank_ok 2890 4012 900 491000 743329666170880 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_1_19_71 : Cover (Positive (entryOfBank lbank_58_1_19_71 58 1 19 71 128471 477678 13322)) 2599 2404 [2599] := ⟨by decide, by decide, positive [47, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_2_18_71 : P1_7.Bank := ⟨⟨2890, 4012, 900, 491000⟩, 743329666170880, 7312295321506⟩
theorem lbank_58_2_18_71_ok : P3_7_1.BankOK lbank_58_2_18_71 :=
  lbank_ok 2890 4012 900 491000 743329666170880 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_2_18_71 : Cover (Positive (entryOfBank lbank_58_2_18_71 58 2 18 71 256943 477393 13607)) 2599 2404 [2599] := ⟨by decide, by decide, positive [46, 53, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_3_17_67 : P1_7.Bank := ⟨⟨2885, 4005, 900, 491000⟩, 740450488811520, 7271273666377⟩
theorem lbank_58_3_17_67_ok : P3_7_1.BankOK lbank_58_3_17_67 :=
  lbank_ok 2885 4005 900 491000 740450488811520 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_3_17_67 : Cover (Positive (entryOfBank lbank_58_3_17_67 58 3 17 67 385415 477914 13086)) 2599 2404 [2599] := ⟨by decide, by decide, positive [42, 45, 48, 51, 53, 55, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_4_16_67 : P1_7.Bank := ⟨⟨2887, 4008, 900, 491000⟩, 741601451180032, 7288835133962⟩
theorem lbank_58_4_16_67_ok : P3_7_1.BankOK lbank_58_4_16_67 :=
  lbank_ok 2887 4008 900 491000 741601451180032 7288835133962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4_16_67 : Cover (Positive (entryOfBank lbank_58_4_16_67 58 4 16 67 513887 477163 13837)) 2599 2404 [2599] := ⟨by decide, by decide, positive [43, 46, 49, 52, 54, 56, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_5_15_67 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_58_5_15_67_ok : P3_7_1.BankOK lbank_58_5_15_67 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_5_15_67 : Cover (Positive (entryOfBank lbank_58_5_15_67 58 5 15 67 642359 474410 16590)) 2599 2404 [2599] := ⟨by decide, by decide, positive [49, 54, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_59_5_15_65 : P1_7.Bank := ⟨⟨2893, 4017, 900, 491000⟩, 745060006887424, 7341692793611⟩
theorem lbank_59_5_15_65_ok : P3_7_1.BankOK lbank_59_5_15_65 :=
  lbank_ok 2893 4017 900 491000 745060006887424 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_59_5_15_65 : Cover (Positive (entryOfBank lbank_59_5_15_65 59 5 15 65 642359 474435 16565)) 2599 2404 [2599] := ⟨by decide, by decide, positive [50, 55, 57, 58, 59] (by decide +kernel), rfl⟩

abbrev lbank_63_5_15_61 : P1_7.Bank := ⟨⟨2891, 4013, 900, 491000⟩, 743906210217984, 7318168391797⟩
theorem lbank_63_5_15_61_ok : P3_7_1.BankOK lbank_63_5_15_61 :=
  lbank_ok 2891 4013 900 491000 743906210217984 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_5_15_61 : Cover (Positive (entryOfBank lbank_63_5_15_61 63 5 15 61 642359 474689 16311)) 2599 2404 [2599] := ⟨by decide, by decide, positive [56, 61, 62, 63] (by decide +kernel), rfl⟩

abbrev lbank_64_1_19_63 : P1_7.Bank := ⟨⟨2879, 3996, 900, 491000⟩, 737003270307840, 7218762179938⟩
theorem lbank_64_1_19_63_ok : P3_7_1.BankOK lbank_64_1_19_63 :=
  lbank_ok 2879 3996 900 491000 737003270307840 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_1_19_63 : Cover (Positive (entryOfBank lbank_64_1_19_63 64 1 19 63 128471 479951 11049)) 2599 2404 [2599] := ⟨by decide, by decide, positive [51, 59, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_2_18_63 : P1_7.Bank := ⟨⟨2879, 3996, 900, 491000⟩, 737003270307840, 7218762179938⟩
theorem lbank_64_2_18_63_ok : P3_7_1.BankOK lbank_64_2_18_63 :=
  lbank_ok 2879 3996 900 491000 737003270307840 7218762179938 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_2_18_63 : Cover (Positive (entryOfBank lbank_64_2_18_63 64 2 18 63 256943 479718 11282)) 2599 2404 [2599] := ⟨by decide, by decide, positive [50, 55, 60, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_3_17_63 : P1_7.Bank := ⟨⟨2881, 3999, 900, 491000⟩, 738151398375424, 7236237213692⟩
theorem lbank_64_3_17_63_ok : P3_7_1.BankOK lbank_64_3_17_63 :=
  lbank_ok 2881 3999 900 491000 738151398375424 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_3_17_63 : Cover (Positive (entryOfBank lbank_64_3_17_63 64 3 17 63 385415 479070 11930)) 2599 2404 [2599] := ⟨by decide, by decide, positive [51, 56, 60, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_4_16_63 : P1_7.Bank := ⟨⟨2887, 4008, 900, 491000⟩, 741601451180032, 7288835133962⟩
theorem lbank_64_4_16_63_ok : P3_7_1.BankOK lbank_64_4_16_63 :=
  lbank_ok 2887 4008 900 491000 741601451180032 7288835133962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_4_16_63 : Cover (Positive (entryOfBank lbank_64_4_16_63 64 4 16 63 513887 477625 13375)) 2599 2404 [2599] := ⟨by decide, by decide, positive [54, 59, 62, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_5_0_61 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_64_5_0_61_ok : P3_7_1.BankOK lbank_64_5_0_61 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_5_0_61 : Cover (Positive (entryOfBank lbank_64_5_0_61 64 5 0 61 642359 474788 16212)) 2599 2404 [2599] := ⟨by decide, by decide, positive [64] (by decide +kernel), rfl⟩

abbrev lbank_76_4_16_55 : P1_7.Bank := ⟨⟨2883, 4002, 900, 491000⟩, 739300471209984, 7253741034396⟩
theorem lbank_76_4_16_55_ok : P3_7_1.BankOK lbank_76_4_16_55 :=
  lbank_ok 2883 4002 900 491000 739300471209984 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_76_4_16_55 : Cover (Positive (entryOfBank lbank_76_4_16_55 76 4 16 55 513887 478346 12654)) 2599 2404 [2599] := ⟨by decide, by decide, positive [69, 74, 76] (by decide +kernel), rfl⟩

abbrev lbank_76_5_0_51 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_76_5_0_51_ok : P3_7_1.BankOK lbank_76_5_0_51 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_76_5_0_51 : Cover (Positive (entryOfBank lbank_76_5_0_51 76 5 0 51 642359 474207 16793)) 2599 2404 [2599] := ⟨by decide, by decide, positive [76] (by decide +kernel), rfl⟩

abbrev lbank_80_5_0_49 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_80_5_0_49_ok : P3_7_1.BankOK lbank_80_5_0_49 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_5_0_49 : Cover (Positive (entryOfBank lbank_80_5_0_49 80 5 0 49 642359 473374 17626)) 2599 2404 [2599] := ⟨by decide, by decide, positive [80] (by decide +kernel), rfl⟩

abbrev lbank_84_5_0_47 : P1_7.Bank := ⟨⟨2905, 4034, 900, 491000⟩, 752002627010560, 7442246034332⟩
theorem lbank_84_5_0_47_ok : P3_7_1.BankOK lbank_84_5_0_47 :=
  lbank_ok 2905 4034 900 491000 752002627010560 7442246034332 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_84_5_0_47 : Cover (Positive (entryOfBank lbank_84_5_0_47 84 5 0 47 642359 455653 35347)) 2599 2404 [2599] := ⟨by decide, by decide, positive [84] (by decide +kernel), rfl⟩

abbrev lbank_85_4_16_51 : P1_7.Bank := ⟨⟨2883, 4002, 900, 491000⟩, 739300471209984, 7253741034396⟩
theorem lbank_85_4_16_51_ok : P3_7_1.BankOK lbank_85_4_16_51 :=
  lbank_ok 2883 4002 900 491000 739300471209984 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_85_4_16_51 : Cover (Positive (entryOfBank lbank_85_4_16_51 85 4 16 51 513887 478677 12323)) 2599 2404 [2599] := ⟨by decide, by decide, positive [80, 84, 85] (by decide +kernel), rfl⟩

end Koala6978.Mid80.Leaves
