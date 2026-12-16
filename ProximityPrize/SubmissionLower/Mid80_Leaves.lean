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

abbrev lbank_45_4_6_102 : P1_7.Bank := ⟨⟨2896, 4021, 900, 491000⟩, 746792473329664, 7365268631713⟩
theorem lbank_45_4_6_102_ok : P3_7_1.BankOK lbank_45_4_6_102 :=
  lbank_ok 2896 4021 900 491000 746792473329664 7365268631713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4_6_102 : Cover (Positive (entryOfBank lbank_45_4_6_102 45 4 6 111 513807 470759 20241)) 2619 2394 [2619] := ⟨by decide, by decide, positive [39, 40, 42, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_5_4_105 : P1_7.Bank := ⟨⟨2897, 4022, 900, 491000⟩, 747370434527232, 7371170634916⟩
theorem lbank_45_5_4_105_ok : P3_7_1.BankOK lbank_45_5_4_105 :=
  lbank_ok 2897 4022 900 491000 747370434527232 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5_4_105 : Cover (Positive (entryOfBank lbank_45_5_4_105 45 5 4 119 642259 470024 20976)) 2619 2394 [2619] := ⟨by decide, by decide, positive [41, 42, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_58_5_2_75 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_58_5_2_75_ok : P3_7_1.BankOK lbank_58_5_2_75 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_5_2_75 : Cover (Positive (entryOfBank lbank_58_5_2_75 58 5 2 83 642259 474461 16539)) 2619 2394 [2619] := ⟨by decide, by decide, positive [57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_6_1_105 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_58_6_1_105_ok : P3_7_1.BankOK lbank_58_6_1_105 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_6_1_105 : Cover (Positive (entryOfBank lbank_58_6_1_105 58 6 1 105 770711 466836 24164)) 2619 2394 [2619] := ⟨by decide, by decide, positive [58] (by decide +kernel), rfl⟩

abbrev lbank_100_5_1_50 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_100_5_1_50_ok : P3_7_1.BankOK lbank_100_5_1_50 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_100_5_1_50 : Cover (Positive (entryOfBank lbank_100_5_1_50 100 5 1 57 642259 475751 15249)) 2619 2394 [2619] := ⟨by decide, by decide, positive [100] (by decide +kernel), rfl⟩

abbrev lbank_34_1_8_145 : P1_7.Bank := ⟨⟨2878, 3995, 900, 491000⟩, 736429560561664, 7212943561582⟩
theorem lbank_34_1_8_145_ok : P3_7_1.BankOK lbank_34_1_8_145 :=
  lbank_ok 2878 3995 900 491000 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_1_8_145 : Cover (Positive (entryOfBank lbank_34_1_8_145 34 1 8 145 128451 474150 16850)) 2619 2394 [2619] := ⟨by decide, by decide, positive [31, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_2_7_163 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_34_2_7_163_ok : P3_7_1.BankOK lbank_34_2_7_163 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_2_7_163 : Cover (Positive (entryOfBank lbank_34_2_7_163 34 2 7 169 256903 471241 19759)) 2619 2394 [2619] := ⟨by decide, by decide, positive [27, 32, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_3_6_199 : P1_7.Bank := ⟨⟨2897, 4023, 900, 491000⟩, 747370434527232, 7377075857392⟩
theorem lbank_34_3_6_199_ok : P3_7_1.BankOK lbank_34_3_6_199 :=
  lbank_ok 2897 4023 900 491000 747370434527232 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_3_6_199 : Cover (Positive (entryOfBank lbank_34_3_6_199 34 3 6 211 385355 467001 23999)) 2619 2394 [2619] := ⟨by decide, by decide, positive [28, 32, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_4_5_217 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_34_4_5_217_ok : P3_7_1.BankOK lbank_34_4_5_217 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_4_5_217 : Cover (Positive (entryOfBank lbank_34_4_5_217 34 4 5 269 513807 462547 28453)) 2619 2394 [2619] := ⟨by decide, by decide, positive [29, 32, 34] (by decide +kernel), rfl⟩

abbrev lbank_34_5_4_271 : P1_7.Bank := ⟨⟨2911, 4043, 900, 491000⟩, 755486691426304, 7495857741782⟩
theorem lbank_34_5_4_271_ok : P3_7_1.BankOK lbank_34_5_4_271 :=
  lbank_ok 2911 4043 900 491000 755486691426304 7495857741782 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_5_4_271 : Cover (Positive (entryOfBank lbank_34_5_4_271 34 5 4 343 642259 455505 35495)) 2619 2394 [2619] := ⟨by decide, by decide, positive [30, 33, 34] (by decide +kernel), rfl⟩

abbrev lbank_38_1_12_127 : P1_7.Bank := ⟨⟨2883, 4002, 900, 491000⟩, 739300471209984, 7253741034396⟩
theorem lbank_38_1_12_127_ok : P3_7_1.BankOK lbank_38_1_12_127 :=
  lbank_ok 2883 4002 900 491000 739300471209984 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_1_12_127 : Cover (Positive (entryOfBank lbank_38_1_12_127 38 1 12 127 128451 473337 17663)) 2619 2394 [2619] := ⟨by decide, by decide, positive [26, 30, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_2_11_145 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_38_2_11_145_ok : P3_7_1.BankOK lbank_38_2_11_145 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_2_11_145 : Cover (Positive (entryOfBank lbank_38_2_11_145 38 2 11 151 256903 469389 21611)) 2619 2394 [2619] := ⟨by decide, by decide, positive [27, 30, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_3_10_163 : P1_7.Bank := ⟨⟨2904, 4033, 900, 491000⟩, 751422776279040, 7436305340387⟩
theorem lbank_38_3_10_163_ok : P3_7_1.BankOK lbank_38_3_10_163 :=
  lbank_ok 2904 4033 900 491000 751422776279040 7436305340387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_3_10_163 : Cover (Positive (entryOfBank lbank_38_3_10_163 38 3 10 183 385355 463418 27582)) 2619 2394 [2619] := ⟨by decide, by decide, positive [28, 30, 36, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_4_9_181 : P1_7.Bank := ⟨⟨2913, 4046, 900, 491000⟩, 756649935765504, 7513786565988⟩
theorem lbank_38_4_9_181_ok : P3_7_1.BankOK lbank_38_4_9_181 :=
  lbank_ok 2913 4046 900 491000 756649935765504 7513786565988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_4_9_181 : Cover (Positive (entryOfBank lbank_38_4_9_181 38 4 9 219 513807 453612 37388)) 2619 2394 [2619] := ⟨by decide, by decide, positive [29, 31, 35, 38] (by decide +kernel), rfl⟩

abbrev lbank_38_5_8_181 : P1_7.Bank := ⟨⟨2915, 4049, 900, 491000⟩, 757814124871680, 7531744558267⟩
theorem lbank_38_5_8_181_ok : P3_7_1.BankOK lbank_38_5_8_181 :=
  lbank_ok 2915 4049 900 491000 757814124871680 7531744558267 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_5_8_181 : Cover (Positive (entryOfBank lbank_38_5_8_181 38 5 8 257 642259 448569 42431)) 2619 2394 [2619] := ⟨by decide, by decide, positive [30, 32, 36, 38] (by decide +kernel), rfl⟩

abbrev lbank_42_1_15_109 : P1_7.Bank := ⟨⟨2887, 4008, 900, 491000⟩, 741601451180032, 7288835133962⟩
theorem lbank_42_1_15_109_ok : P3_7_1.BankOK lbank_42_1_15_109 :=
  lbank_ok 2887 4008 900 491000 741601451180032 7288835133962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_42_1_15_109 : Cover (Positive (entryOfBank lbank_42_1_15_109 42 1 15 111 128451 472192 18808)) 2619 2394 [2619] := ⟨by decide, by decide, positive [27, 30, 38, 42] (by decide +kernel), rfl⟩

abbrev lbank_42_2_14_127 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_42_2_14_127_ok : P3_7_1.BankOK lbank_42_2_14_127 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_42_2_14_127 : Cover (Positive (entryOfBank lbank_42_2_14_127 42 2 14 129 256903 466615 24385)) 2619 2394 [2619] := ⟨by decide, by decide, positive [28, 30, 34, 42] (by decide +kernel), rfl⟩

abbrev lbank_42_3_13_127 : P1_7.Bank := ⟨⟨2908, 4039, 900, 491000⟩, 753743596355584, 7471997973352⟩
theorem lbank_42_3_13_127_ok : P3_7_1.BankOK lbank_42_3_13_127 :=
  lbank_ok 2908 4039 900 491000 753743596355584 7471997973352 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_42_3_13_127 : Cover (Positive (entryOfBank lbank_42_3_13_127 42 3 13 149 385355 462082 28918)) 2619 2394 [2619] := ⟨by decide, by decide, positive [29, 31, 35, 42] (by decide +kernel), rfl⟩

abbrev lbank_42_4_12_127 : P1_7.Bank := ⟨⟨2866, 3980, 887, 491000⟩, 721570449326080, 7046001574713⟩
theorem lbank_42_4_12_127_ok : P3_7_1.BankOK lbank_42_4_12_127 :=
  lbank_ok 2866 3980 887 491000 721570449326080 7046001574713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_42_4_12_127 : Cover (Positive (entryOfBank lbank_42_4_12_127 42 4 12 169 513807 461840 29160)) 2619 2394 [2619] := ⟨by decide, by decide, positive [30, 32, 36, 42] (by decide +kernel), rfl⟩

abbrev lbank_42_5_11_127 : P1_7.Bank := ⟨⟨2909, 4040, 900, 491000⟩, 754324391854080, 7477958061322⟩
theorem lbank_42_5_11_127_ok : P3_7_1.BankOK lbank_42_5_11_127 :=
  lbank_ok 2909 4040 900 491000 754324391854080 7477958061322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_42_5_11_127 : Cover (Positive (entryOfBank lbank_42_5_11_127 42 5 11 193 642259 460386 30614)) 2619 2394 [2619] := ⟨by decide, by decide, positive [31, 33, 37, 42] (by decide +kernel), rfl⟩

abbrev lbank_45_1_17_135 : P1_7.Bank := ⟨⟨2900, 4027, 900, 491000⟩, 749105735270400, 7400728958046⟩
theorem lbank_45_1_17_135_ok : P3_7_1.BankOK lbank_45_1_17_135 :=
  lbank_ok 2900 4027 900 491000 749105735270400 7400728958046 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_1_17_135 : Cover (Positive (entryOfBank lbank_45_1_17_135 45 1 17 135 128451 472029 18971)) 2619 2394 [2619] := ⟨by decide, by decide, positive [44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_2_13_118 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_45_2_13_118_ok : P3_7_1.BankOK lbank_45_2_13_118 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_2_13_118 : Cover (Positive (entryOfBank lbank_45_2_13_118 45 2 13 118 256903 470043 20957)) 2619 2394 [2619] := ⟨by decide, by decide, positive [36, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_3_9_105 : P1_7.Bank := ⟨⟨2901, 4029, 900, 491000⟩, 749684641234944, 7412574847437⟩
theorem lbank_45_3_9_105_ok : P3_7_1.BankOK lbank_45_3_9_105 :=
  lbank_ok 2901 4029 900 491000 749684641234944 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_3_9_105 : Cover (Positive (entryOfBank lbank_45_3_9_105 45 3 9 107 385355 469607 21393)) 2619 2394 [2619] := ⟨by decide, by decide, positive [36, 38, 40, 43, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_4_5_102 : P1_7.Bank := ⟨⟨2896, 4021, 900, 491000⟩, 746792473329664, 7365268631713⟩
theorem lbank_45_4_5_102_ok : P3_7_1.BankOK lbank_45_4_5_102 :=
  lbank_ok 2896 4021 900 491000 746792473329664 7365268631713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4_5_102 : Cover (Positive (entryOfBank lbank_45_4_5_102 45 4 5 109 513807 470759 20241)) 2619 2394 [2619] := ⟨by decide, by decide, positive [40, 41, 42, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_5_3_105 : P1_7.Bank := ⟨⟨2897, 4022, 900, 491000⟩, 747370434527232, 7371170634916⟩
theorem lbank_45_5_3_105_ok : P3_7_1.BankOK lbank_45_5_3_105 :=
  lbank_ok 2897 4022 900 491000 747370434527232 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5_3_105 : Cover (Positive (entryOfBank lbank_45_5_3_105 45 5 3 117 642259 470024 20976)) 2619 2394 [2619] := ⟨by decide, by decide, positive [42, 43, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_6_1_105 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_45_6_1_105_ok : P3_7_1.BankOK lbank_45_6_1_105 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_6_1_105 : Cover (Positive (entryOfBank lbank_45_6_1_105 45 6 1 125 770711 466836 24164)) 2619 2394 [2619] := ⟨by decide, by decide, positive [44, 45] (by decide +kernel), rfl⟩

abbrev lbank_51_3_9_85 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_51_3_9_85_ok : P3_7_1.BankOK lbank_51_3_9_85 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_51_3_9_85 : Cover (Positive (entryOfBank lbank_51_3_9_85 51 3 9 87 385355 474810 16190)) 2619 2394 [2619] := ⟨by decide, by decide, positive [43, 45, 48, 51] (by decide +kernel), rfl⟩

abbrev lbank_51_5_3_85 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_51_5_3_85_ok : P3_7_1.BankOK lbank_51_5_3_85 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_51_5_3_85 : Cover (Positive (entryOfBank lbank_51_5_3_85 51 5 3 95 642259 473486 17514)) 2619 2394 [2619] := ⟨by decide, by decide, positive [48, 49, 50, 51] (by decide +kernel), rfl⟩

abbrev lbank_58_3_9_75 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_58_3_9_75_ok : P3_7_1.BankOK lbank_58_3_9_75 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_3_9_75 : Cover (Positive (entryOfBank lbank_58_3_9_75 58 3 9 77 385355 477651 13349)) 2619 2394 [2619] := ⟨by decide, by decide, positive [50, 53, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_4_5_77 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_58_4_5_77_ok : P3_7_1.BankOK lbank_58_4_5_77 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4_5_77 : Cover (Positive (entryOfBank lbank_58_4_5_77 58 4 5 79 513807 476688 14312)) 2619 2394 [2619] := ⟨by decide, by decide, positive [53, 54, 55, 56, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_58_5_1_75 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_58_5_1_75_ok : P3_7_1.BankOK lbank_58_5_1_75 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_5_1_75 : Cover (Positive (entryOfBank lbank_58_5_1_75 58 5 1 83 642259 474461 16539)) 2619 2394 [2619] := ⟨by decide, by decide, positive [58] (by decide +kernel), rfl⟩

abbrev lbank_60_4_5_72 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_60_4_5_72_ok : P3_7_1.BankOK lbank_60_4_5_72 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_60_4_5_72 : Cover (Positive (entryOfBank lbank_60_4_5_72 60 4 5 77 513807 477094 13906)) 2619 2394 [2619] := ⟨by decide, by decide, positive [55, 57, 59, 60] (by decide +kernel), rfl⟩

abbrev lbank_60_5_1_70 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_60_5_1_70_ok : P3_7_1.BankOK lbank_60_5_1_70 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_60_5_1_70 : Cover (Positive (entryOfBank lbank_60_5_1_70 60 5 1 81 642259 474672 16328)) 2619 2394 [2619] := ⟨by decide, by decide, positive [60] (by decide +kernel), rfl⟩

abbrev lbank_64_5_1_65 : P1_7.Bank := ⟨⟨2889, 4011, 900, 491000⟩, 742753358315520, 7306425461478⟩
theorem lbank_64_5_1_65_ok : P3_7_1.BankOK lbank_64_5_1_65 :=
  lbank_ok 2889 4011 900 491000 742753358315520 7306425461478 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_5_1_65 : Cover (Positive (entryOfBank lbank_64_5_1_65 64 5 1 75 642259 475000 16000)) 2619 2394 [2619] := ⟨by decide, by decide, positive [63, 64] (by decide +kernel), rfl⟩

abbrev lbank_66_5_1_65 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_66_5_1_65_ok : P3_7_1.BankOK lbank_66_5_1_65 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_66_5_1_65 : Cover (Positive (entryOfBank lbank_66_5_1_65 66 5 1 75 642259 475191 15809)) 2619 2394 [2619] := ⟨by decide, by decide, positive [66] (by decide +kernel), rfl⟩

abbrev lbank_68_3_9_65 : P1_7.Bank := ⟨⟨2881, 3999, 900, 491000⟩, 738151398375424, 7236237213692⟩
theorem lbank_68_3_9_65_ok : P3_7_1.BankOK lbank_68_3_9_65 :=
  lbank_ok 2881 3999 900 491000 738151398375424 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_68_3_9_65 : Cover (Positive (entryOfBank lbank_68_3_9_65 68 3 9 69 385355 479050 11950)) 2619 2394 [2619] := ⟨by decide, by decide, positive [59, 60, 62, 64, 66, 68] (by decide +kernel), rfl⟩

abbrev lbank_70_4_4_67 : P1_7.Bank := ⟨⟨2890, 4012, 900, 491000⟩, 743329666170880, 7312295321506⟩
theorem lbank_70_4_4_67_ok : P3_7_1.BankOK lbank_70_4_4_67 :=
  lbank_ok 2890 4012 900 491000 743329666170880 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_4_4_67 : Cover (Positive (entryOfBank lbank_70_4_4_67 70 4 4 69 513807 477639 13361)) 2619 2394 [2619] := ⟨by decide, by decide, positive [68, 70] (by decide +kernel), rfl⟩

abbrev lbank_71_5_1_60 : P1_7.Bank := ⟨⟨2889, 4011, 900, 491000⟩, 742753358315520, 7306425461478⟩
theorem lbank_71_5_1_60_ok : P3_7_1.BankOK lbank_71_5_1_60 :=
  lbank_ok 2889 4011 900 491000 742753358315520 7306425461478 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_71_5_1_60 : Cover (Positive (entryOfBank lbank_71_5_1_60 71 5 1 69 642259 475340 15660)) 2619 2394 [2619] := ⟨by decide, by decide, positive [71] (by decide +kernel), rfl⟩

abbrev lbank_76_5_1_60 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_76_5_1_60_ok : P3_7_1.BankOK lbank_76_5_1_60 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_76_5_1_60 : Cover (Positive (entryOfBank lbank_76_5_1_60 76 5 1 65 642259 475671 15329)) 2619 2394 [2619] := ⟨by decide, by decide, positive [75, 76] (by decide +kernel), rfl⟩

abbrev lbank_81_5_1_55 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_81_5_1_55_ok : P3_7_1.BankOK lbank_81_5_1_55 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_81_5_1_55 : Cover (Positive (entryOfBank lbank_81_5_1_55 81 5 1 63 642259 475702 15298)) 2619 2394 [2619] := ⟨by decide, by decide, positive [80, 81] (by decide +kernel), rfl⟩

-- Supplementary Spread rows
abbrev lbank_45_1_20_117 : P1_7.Bank := ⟨⟨2887, 4008, 900, 491000⟩, 741601451180032, 7288835133962⟩
theorem lbank_45_1_20_117_ok : P3_7_1.BankOK lbank_45_1_20_117 :=
  lbank_ok 2887 4008 900 491000 741601451180032 7288835133962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_1_20_117 : Cover (Positive (entryOfBank lbank_45_1_20_117 45 1 20 117 128451 472192 18808)) 2619 2394 [2619] := ⟨by decide, by decide, positive [25, 29, 41, 45] (by decide +kernel), rfl⟩

abbrev lbank_45_4_10_123 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_45_4_10_123_ok : P3_7_1.BankOK lbank_45_4_10_123 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4_10_123 : Cover (Positive (entryOfBank lbank_45_4_10_123 45 4 10 123 513807 462547 28453)) 2619 2394 [2619] := ⟨by decide, by decide, positive [36, 38, 40, 42, 43, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_48_4_8_101 : P1_7.Bank := ⟨⟨2896, 4021, 900, 491000⟩, 746792473329664, 7365268631713⟩
theorem lbank_48_4_8_101_ok : P3_7_1.BankOK lbank_48_4_8_101 :=
  lbank_ok 2896 4021 900 491000 746792473329664 7365268631713 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_48_4_8_101 : Cover (Positive (entryOfBank lbank_48_4_8_101 48 4 8 101 513807 470759 20241)) 2619 2394 [2619] := ⟨by decide, by decide, positive [40, 41, 42, 43, 45, 47, 48] (by decide +kernel), rfl⟩

abbrev lbank_58_4_6_79 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_58_4_6_79_ok : P3_7_1.BankOK lbank_58_4_6_79 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4_6_79 : Cover (Positive (entryOfBank lbank_58_4_6_79 58 4 6 79 513807 476688 14312)) 2619 2394 [2619] := ⟨by decide, by decide, positive [52, 53, 54, 55, 56, 57, 58] (by decide +kernel), rfl⟩

abbrev lbank_71_4_4_67 : P1_7.Bank := ⟨⟨2890, 4012, 900, 491000⟩, 743329666170880, 7312295321506⟩
theorem lbank_71_4_4_67_ok : P3_7_1.BankOK lbank_71_4_4_67 :=
  lbank_ok 2890 4012 900 491000 743329666170880 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_71_4_4_67 : Cover (Positive (entryOfBank lbank_71_4_4_67 71 4 4 67 513807 477639 13361)) 2619 2394 [2619] := ⟨by decide, by decide, positive [68, 69, 70, 71] (by decide +kernel), rfl⟩

abbrev lbank_45_5_6_125 : P1_7.Bank := ⟨⟨2897, 4022, 900, 491000⟩, 747370434527232, 7371170634916⟩
theorem lbank_45_5_6_125_ok : P3_7_1.BankOK lbank_45_5_6_125 :=
  lbank_ok 2897 4022 900 491000 747370434527232 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5_6_125 : Cover (Positive (entryOfBank lbank_45_5_6_125 45 5 6 125 642259 470024 20976)) 2619 2394 [2619] := ⟨by decide, by decide, positive [39, 40, 42, 45] (by decide +kernel), rfl⟩

abbrev lbank_50_5_4_99 : P1_7.Bank := ⟨⟨2897, 4022, 900, 491000⟩, 747370434527232, 7371170634916⟩
theorem lbank_50_5_4_99_ok : P3_7_1.BankOK lbank_50_5_4_99 :=
  lbank_ok 2897 4022 900 491000 747370434527232 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_50_5_4_99 : Cover (Positive (entryOfBank lbank_50_5_4_99 50 5 4 99 642259 470024 20976)) 2619 2394 [2619] := ⟨by decide, by decide, positive [46, 47, 48, 49, 50] (by decide +kernel), rfl⟩

abbrev lbank_55_5_3_87 : P1_7.Bank := ⟨⟨2892, 4015, 900, 491000⟩, 744482990456832, 7329924166772⟩
theorem lbank_55_5_3_87_ok : P3_7_1.BankOK lbank_55_5_3_87 :=
  lbank_ok 2892 4015 900 491000 744482990456832 7329924166772 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_55_5_3_87 : Cover (Positive (entryOfBank lbank_55_5_3_87 55 5 3 87 642259 474461 16539)) 2619 2394 [2619] := ⟨by decide, by decide, positive [52, 53, 54, 55] (by decide +kernel), rfl⟩

abbrev lbank_64_5_2_75 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_64_5_2_75_ok : P3_7_1.BankOK lbank_64_5_2_75 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_5_2_75 : Cover (Positive (entryOfBank lbank_64_5_2_75 64 5 2 75 642259 475671 15329)) 2619 2394 [2619] := ⟨by decide, by decide, positive [62, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_81_5_1_63 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_81_5_1_63_ok : P3_7_1.BankOK lbank_81_5_1_63 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_81_5_1_63 : Cover (Positive (entryOfBank lbank_81_5_1_63 81 5 1 63 642259 475702 15298)) 2619 2394 [2619] := ⟨by decide, by decide, positive [80, 81] (by decide +kernel), rfl⟩

abbrev lbank_55_6_1_91 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_55_6_1_91_ok : P3_7_1.BankOK lbank_55_6_1_91 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_55_6_1_91 : Cover (Positive (entryOfBank lbank_55_6_1_91 55 6 1 91 770711 466836 24164)) 2619 2394 [2619] := ⟨by decide, by decide, positive [54, 55] (by decide +kernel), rfl⟩

abbrev lbank_61_6_0_79 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_61_6_0_79_ok : P3_7_1.BankOK lbank_61_6_0_79 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_61_6_0_79 : Cover (Positive (entryOfBank lbank_61_6_0_79 61 6 0 79 770711 466836 24164)) 2619 2394 [2619] := ⟨by decide, by decide, positive [61] (by decide +kernel), rfl⟩

abbrev lbank_64_6_0_75 : P1_7.Bank := ⟨⟨2902, 4030, 900, 491000⟩, 750263783391232, 7418502630052⟩
theorem lbank_64_6_0_75_ok : P3_7_1.BankOK lbank_64_6_0_75 :=
  lbank_ok 2902 4030 900 491000 750263783391232 7418502630052 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_6_0_75 : Cover (Positive (entryOfBank lbank_64_6_0_75 64 6 0 75 770711 466836 24164)) 2619 2394 [2619] := ⟨by decide, by decide, positive [64] (by decide +kernel), rfl⟩

abbrev lbank_59_3_13_77 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_59_3_13_77_ok : P3_7_1.BankOK lbank_59_3_13_77 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_59_3_13_77 : Cover (Positive (entryOfBank lbank_59_3_13_77 59 3 13 77 385355 477651 13349)) 2619 2394 [2619] := ⟨by decide, by decide, positive [47, 50, 54, 59] (by decide +kernel), rfl⟩

abbrev lbank_64_4_6_73 : P1_7.Bank := ⟨⟨2890, 4012, 900, 491000⟩, 743329666170880, 7312295321506⟩
theorem lbank_64_4_6_73_ok : P3_7_1.BankOK lbank_64_4_6_73 :=
  lbank_ok 2890 4012 900 491000 743329666170880 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_4_6_73 : Cover (Positive (entryOfBank lbank_64_4_6_73 64 4 6 73 513807 477639 13361)) 2619 2394 [2619] := ⟨by decide, by decide, positive [58, 59, 60, 61, 62, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_70_5_2_69 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_70_5_2_69_ok : P3_7_1.BankOK lbank_70_5_2_69 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_5_2_69 : Cover (Positive (entryOfBank lbank_70_5_2_69 70 5 2 69 642259 475751 15249)) 2619 2394 [2619] := ⟨by decide, by decide, positive [69, 70] (by decide +kernel), rfl⟩

abbrev lbank_45_3_14_119 : P1_7.Bank := ⟨⟨2904, 4033, 900, 491000⟩, 751422776279040, 7436305340387⟩
theorem lbank_45_3_14_119_ok : P3_7_1.BankOK lbank_45_3_14_119 :=
  lbank_ok 2904 4033 900 491000 751422776279040 7436305340387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_3_14_119 : Cover (Positive (entryOfBank lbank_45_3_14_119 45 3 14 119 385355 463418 27582)) 2619 2394 [2619] := ⟨by decide, by decide, positive [31, 33, 35, 38, 40, 42, 43, 44, 45] (by decide +kernel), rfl⟩

abbrev lbank_51_2_16_91 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_51_2_16_91_ok : P3_7_1.BankOK lbank_51_2_16_91 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_51_2_16_91 : Cover (Positive (entryOfBank lbank_51_2_16_91 51 2 16 91 256903 471241 19759)) 2619 2394 [2619] := ⟨by decide, by decide, positive [38, 43, 47, 50, 51] (by decide +kernel), rfl⟩

abbrev lbank_45_2_14_107 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_45_2_14_107_ok : P3_7_1.BankOK lbank_45_2_14_107 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_2_14_107 : Cover (Positive (entryOfBank lbank_45_2_14_107 45 2 14 107 256903 469389 21611)) 2619 2394 [2619] := ⟨by decide, by decide, positive [31, 33, 36, 41, 45] (by decide +kernel), rfl⟩

abbrev lbank_48_2_16_97 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_48_2_16_97_ok : P3_7_1.BankOK lbank_48_2_16_97 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_48_2_16_97 : Cover (Positive (entryOfBank lbank_48_2_16_97 48 2 16 97 256903 469389 21611)) 2619 2394 [2619] := ⟨by decide, by decide, positive [32, 34, 37, 40, 43, 45, 46, 47, 48] (by decide +kernel), rfl⟩

abbrev lbank_50_2_17_91 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_50_2_17_91_ok : P3_7_1.BankOK lbank_50_2_17_91 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_50_2_17_91 : Cover (Positive (entryOfBank lbank_50_2_17_91 50 2 17 91 256903 471241 19759)) 2619 2394 [2619] := ⟨by decide, by decide, positive [34, 37, 41, 44, 47, 49, 50] (by decide +kernel), rfl⟩

abbrev lbank_33_1_8_147 : P1_7.Bank := ⟨⟨2883, 4002, 900, 491000⟩, 739300471209984, 7253741034396⟩
theorem lbank_33_1_8_147_ok : P3_7_1.BankOK lbank_33_1_8_147 :=
  lbank_ok 2883 4002 900 491000 739300471209984 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_1_8_147 : Cover (Positive (entryOfBank lbank_33_1_8_147 33 1 8 147 128451 473337 17663)) 2619 2394 [2619] := ⟨by decide, by decide, positive [25, 30, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_2_7_185 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_33_2_7_185_ok : P3_7_1.BankOK lbank_33_2_7_185 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_2_7_185 : Cover (Positive (entryOfBank lbank_33_2_7_185 33 2 7 185 256903 469389 21611)) 2619 2394 [2619] := ⟨by decide, by decide, positive [26, 30, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_3_6_239 : P1_7.Bank := ⟨⟨2904, 4033, 900, 491000⟩, 751422776279040, 7436305340387⟩
theorem lbank_33_3_6_239_ok : P3_7_1.BankOK lbank_33_3_6_239 :=
  lbank_ok 2904 4033 900 491000 751422776279040 7436305340387 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_3_6_239 : Cover (Positive (entryOfBank lbank_33_3_6_239 33 3 6 239 385355 463418 27582)) 2619 2394 [2619] := ⟨by decide, by decide, positive [27, 31, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_4_5_311 : P1_7.Bank := ⟨⟨2913, 4046, 900, 491000⟩, 756649935765504, 7513786565988⟩
theorem lbank_33_4_5_311_ok : P3_7_1.BankOK lbank_33_4_5_311 :=
  lbank_ok 2913 4046 900 491000 756649935765504 7513786565988 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_4_5_311 : Cover (Positive (entryOfBank lbank_33_4_5_311 33 4 5 311 513807 453612 37388)) 2619 2394 [2619] := ⟨by decide, by decide, positive [28, 31, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_5_4_413 : P1_7.Bank := ⟨⟨2915, 4049, 900, 491000⟩, 757814124871680, 7531744558267⟩
theorem lbank_33_5_4_413_ok : P3_7_1.BankOK lbank_33_5_4_413 :=
  lbank_ok 2915 4049 900 491000 757814124871680 7531744558267 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_5_4_413 : Cover (Positive (entryOfBank lbank_33_5_4_413 33 5 4 413 642259 448569 42431)) 2619 2394 [2619] := ⟨by decide, by decide, positive [29, 32, 33] (by decide +kernel), rfl⟩

end Koala6978.Mid80.Leaves
