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

abbrev lbank_100_5_1_55 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_100_5_1_55_ok : P3_7_1.BankOK lbank_100_5_1_55 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_100_5_1_55 : Cover (Positive (entryOfBank lbank_100_5_1_55 100 5 1 55 642059 476628 14372)) 2659 2415 [2659] := ⟨by decide, by decide, positive [100] (by decide +kernel), rfl⟩

abbrev lbank_110_5_1_50 : P1_7.Bank := ⟨⟨2882, 4001, 900, 491000⟩, 738725816696832, 7247903227443⟩
theorem lbank_110_5_1_50_ok : P3_7_1.BankOK lbank_110_5_1_50 :=
  lbank_ok 2882 4001 900 491000 738725816696832 7247903227443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_110_5_1_50 : Cover (Positive (entryOfBank lbank_110_5_1_50 110 5 1 50 642059 476336 14664)) 2659 2415 [2659] := ⟨by decide, by decide, positive [109, 110] (by decide +kernel), rfl⟩

abbrev lbank_30_1_2_142 : P1_7.Bank := ⟨⟨2864, 3975, 900, 491000⟩, 728422424248320, 7097240934792⟩
theorem lbank_30_1_2_142_ok : P3_7_1.BankOK lbank_30_1_2_142 :=
  lbank_ok 2864 3975 900 491000 728422424248320 7097240934792 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_30_1_2_142 : Cover (Positive (entryOfBank lbank_30_1_2_142 30 1 2 142 128411 475901 15099)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 30] (by decide +kernel), rfl⟩

abbrev lbank_30_2_2_192 : P1_7.Bank := ⟨⟨2882, 4001, 900, 491000⟩, 738725816696832, 7247903227443⟩
theorem lbank_30_2_2_192_ok : P3_7_1.BankOK lbank_30_2_2_192 :=
  lbank_ok 2882 4001 900 491000 738725816696832 7247903227443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_30_2_2_192 : Cover (Positive (entryOfBank lbank_30_2_2_192 30 2 2 192 256823 471893 19107)) 2659 2415 [2659] := ⟨by decide, by decide, positive [30] (by decide +kernel), rfl⟩

abbrev lbank_30_3_2_252 : P1_7.Bank := ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩
theorem lbank_30_3_2_252_ok : P3_7_1.BankOK lbank_30_3_2_252 :=
  lbank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_30_3_2_252 : Cover (Positive (entryOfBank lbank_30_3_2_252 30 3 2 252 385235 466986 24014)) 2659 2415 [2659] := ⟨by decide, by decide, positive [29, 30] (by decide +kernel), rfl⟩

abbrev lbank_30_4_2_376 : P1_7.Bank := ⟨⟨2899, 4026, 900, 491000⟩, 748527065497600, 7394810849468⟩
theorem lbank_30_4_2_376_ok : P3_7_1.BankOK lbank_30_4_2_376 :=
  lbank_ok 2899 4026 900 491000 748527065497600 7394810849468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_30_4_2_376 : Cover (Positive (entryOfBank lbank_30_4_2_376 30 4 2 376 513647 458695 32305)) 2659 2415 [2659] := ⟨by decide, by decide, positive [29, 30] (by decide +kernel), rfl⟩

abbrev lbank_30_5_2_602 : P1_7.Bank := ⟨⟨2915, 4049, 900, 491000⟩, 757814124871680, 7531744558267⟩
theorem lbank_30_5_2_602_ok : P3_7_1.BankOK lbank_30_5_2_602 :=
  lbank_ok 2915 4049 900 491000 757814124871680 7531744558267 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_30_5_2_602 : Cover (Positive (entryOfBank lbank_30_5_2_602 30 5 2 602 642059 444532 46468)) 2659 2415 [2659] := ⟨by decide, by decide, positive [29, 30] (by decide +kernel), rfl⟩

abbrev lbank_33_1_6_158 : P1_7.Bank := ⟨⟨2878, 3995, 900, 491000⟩, 736429560561664, 7212943561582⟩
theorem lbank_33_1_6_158_ok : P3_7_1.BankOK lbank_33_1_6_158 :=
  lbank_ok 2878 3995 900 491000 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_1_6_158 : Cover (Positive (entryOfBank lbank_33_1_6_158 33 1 6 158 128411 474328 16672)) 2659 2415 [2659] := ⟨by decide, by decide, positive [33] (by decide +kernel), rfl⟩

abbrev lbank_33_2_6_192 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_33_2_6_192_ok : P3_7_1.BankOK lbank_33_2_6_192 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_2_6_192 : Cover (Positive (entryOfBank lbank_33_2_6_192 33 2 6 192 256823 470648 20352)) 2659 2415 [2659] := ⟨by decide, by decide, positive [29, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_3_6_252 : P1_7.Bank := ⟨⟨2896, 4022, 900, 491000⟩, 746792473329664, 7371170634916⟩
theorem lbank_33_3_6_252_ok : P3_7_1.BankOK lbank_33_3_6_252 :=
  lbank_ok 2896 4022 900 491000 746792473329664 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_3_6_252 : Cover (Positive (entryOfBank lbank_33_3_6_252 33 3 6 252 385235 464658 26342)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_4_6_376 : P1_7.Bank := ⟨⟨2906, 4036, 900, 491000⟩, 752582713933824, 7454137113378⟩
theorem lbank_33_4_6_376_ok : P3_7_1.BankOK lbank_33_4_6_376 :=
  lbank_ok 2906 4036 900 491000 752582713933824 7454137113378 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_4_6_376 : Cover (Positive (entryOfBank lbank_33_4_6_376 33 4 6 376 513647 454993 36007)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 33] (by decide +kernel), rfl⟩

abbrev lbank_33_5_6_521 : P1_7.Bank := ⟨⟨2909, 4040, 900, 491000⟩, 754324391854080, 7477958061322⟩
theorem lbank_33_5_6_521_ok : P3_7_1.BankOK lbank_33_5_6_521 :=
  lbank_ok 2909 4040 900 491000 754324391854080 7477958061322 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_33_5_6_521 : Cover (Positive (entryOfBank lbank_33_5_6_521 33 5 6 521 642059 442190 48810)) 2659 2415 [2659] := ⟨by decide, by decide, positive [27, 30, 33] (by decide +kernel), rfl⟩

abbrev lbank_37_1_10_146 : P1_7.Bank := ⟨⟨2878, 3995, 900, 491000⟩, 736429560561664, 7212943561582⟩
theorem lbank_37_1_10_146_ok : P3_7_1.BankOK lbank_37_1_10_146 :=
  lbank_ok 2878 3995 900 491000 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_37_1_10_146 : Cover (Positive (entryOfBank lbank_37_1_10_146 37 1 10 146 128411 473845 17155)) 2659 2415 [2659] := ⟨by decide, by decide, positive [32, 37] (by decide +kernel), rfl⟩

abbrev lbank_37_2_10_181 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_37_2_10_181_ok : P3_7_1.BankOK lbank_37_2_10_181 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_37_2_10_181 : Cover (Positive (entryOfBank lbank_37_2_10_181 37 2 10 181 256823 469178 21822)) 2659 2415 [2659] := ⟨by decide, by decide, positive [30, 37] (by decide +kernel), rfl⟩

abbrev lbank_37_3_10_217 : P1_7.Bank := ⟨⟨2901, 4029, 900, 491000⟩, 749684641234944, 7412574847437⟩
theorem lbank_37_3_10_217_ok : P3_7_1.BankOK lbank_37_3_10_217 :=
  lbank_ok 2901 4029 900 491000 749684641234944 7412574847437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_37_3_10_217 : Cover (Positive (entryOfBank lbank_37_3_10_217 37 3 10 217 385235 462654 28346)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 33, 37] (by decide +kernel), rfl⟩

abbrev lbank_37_4_10_263 : P1_7.Bank := ⟨⟨2911, 4043, 900, 491000⟩, 755486691426304, 7495857741782⟩
theorem lbank_37_4_10_263_ok : P3_7_1.BankOK lbank_37_4_10_263 :=
  lbank_ok 2911 4043 900 491000 755486691426304 7495857741782 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_37_4_10_263 : Cover (Positive (entryOfBank lbank_37_4_10_263 37 4 10 263 513647 450933 40067)) 2659 2415 [2659] := ⟨by decide, by decide, positive [27, 29, 33, 37] (by decide +kernel), rfl⟩

abbrev lbank_37_5_10_373 : P1_7.Bank := ⟨⟨2914, 4049, 900, 491000⟩, 757231912222720, 7531744558267⟩
theorem lbank_37_5_10_373_ok : P3_7_1.BankOK lbank_37_5_10_373 :=
  lbank_ok 2914 4049 900 491000 757231912222720 7531744558267 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_37_5_10_373 : Cover (Positive (entryOfBank lbank_37_5_10_373 37 5 10 373 642059 437715 53285)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 32, 37] (by decide +kernel), rfl⟩

abbrev lbank_40_3_10_162 : P1_7.Bank := ⟨⟨2898, 4024, 900, 491000⟩, 747948631916544, 7382984300042⟩
theorem lbank_40_3_10_162_ok : P3_7_1.BankOK lbank_40_3_10_162 :=
  lbank_ok 2898 4024 900 491000 747948631916544 7382984300042 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_40_3_10_162 : Cover (Positive (entryOfBank lbank_40_3_10_162 40 3 10 162 385235 465592 25408)) 2659 2415 [2659] := ⟨by decide, by decide, positive [31, 34, 40] (by decide +kernel), rfl⟩

abbrev lbank_41_1_13_124 : P1_7.Bank := ⟨⟨2882, 4001, 900, 491000⟩, 738725816696832, 7247903227443⟩
theorem lbank_41_1_13_124_ok : P3_7_1.BankOK lbank_41_1_13_124 :=
  lbank_ok 2882 4001 900 491000 738725816696832 7247903227443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_41_1_13_124 : Cover (Positive (entryOfBank lbank_41_1_13_124 41 1 13 124 128411 473608 17392)) 2659 2415 [2659] := ⟨by decide, by decide, positive [30, 38, 41] (by decide +kernel), rfl⟩

abbrev lbank_41_2_13_141 : P1_7.Bank := ⟨⟨2893, 4017, 900, 491000⟩, 745060006887424, 7341692793611⟩
theorem lbank_41_2_13_141_ok : P3_7_1.BankOK lbank_41_2_13_141 :=
  lbank_ok 2893 4017 900 491000 745060006887424 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_41_2_13_141 : Cover (Positive (entryOfBank lbank_41_2_13_141 41 2 13 141 256823 468685 22315)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 30, 34, 41] (by decide +kernel), rfl⟩

abbrev lbank_41_3_13_170 : P1_7.Bank := ⟨⟨2905, 4035, 900, 491000⟩, 752002627010560, 7448189958362⟩
theorem lbank_41_3_13_170_ok : P3_7_1.BankOK lbank_41_3_13_170 :=
  lbank_ok 2905 4035 900 491000 752002627010560 7448189958362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_41_3_13_170 : Cover (Positive (entryOfBank lbank_41_3_13_170 41 3 13 170 385235 460010 30990)) 2659 2415 [2659] := ⟨by decide, by decide, positive [28, 30, 34, 39, 41] (by decide +kernel), rfl⟩

abbrev lbank_41_4_13_206 : P1_7.Bank := ⟨⟨2918, 4054, 900, 491000⟩, 759562179969024, 7561739429412⟩
theorem lbank_41_4_13_206_ok : P3_7_1.BankOK lbank_41_4_13_206 :=
  lbank_ok 2918 4054 900 491000 759562179969024 7561739429412 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_41_4_13_206 : Cover (Positive (entryOfBank lbank_41_4_13_206 41 4 13 206 513647 448857 42143)) 2659 2415 [2659] := ⟨by decide, by decide, positive [29, 32, 36, 41] (by decide +kernel), rfl⟩

abbrev lbank_41_5_13_258 : P1_7.Bank := ⟨⟨2884, 4006, 889, 491000⟩, 733012359905280, 7207931161196⟩
theorem lbank_41_5_13_258_ok : P3_7_1.BankOK lbank_41_5_13_258 :=
  lbank_ok 2884 4006 889 491000 733012359905280 7207931161196 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_41_5_13_258 : Cover (Positive (entryOfBank lbank_41_5_13_258 41 5 13 258 642059 434793 56207)) 2659 2415 [2659] := ⟨by decide, by decide, positive [30, 35, 40, 41] (by decide +kernel), rfl⟩

abbrev lbank_44_1_16_122 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_44_1_16_122_ok : P3_7_1.BankOK lbank_44_1_16_122 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_44_1_16_122 : Cover (Positive (entryOfBank lbank_44_1_16_122 44 1 16 122 128411 472640 18360)) 2659 2415 [2659] := ⟨by decide, by decide, positive [32, 43, 44] (by decide +kernel), rfl⟩

abbrev lbank_44_2_16_141 : P1_7.Bank := ⟨⟨2899, 4026, 900, 491000⟩, 748527065497600, 7394810849468⟩
theorem lbank_44_2_16_141_ok : P3_7_1.BankOK lbank_44_2_16_141 :=
  lbank_ok 2899 4026 900 491000 748527065497600 7394810849468 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_44_2_16_141 : Cover (Positive (entryOfBank lbank_44_2_16_141 44 2 16 141 256823 466550 24450)) 2659 2415 [2659] := ⟨by decide, by decide, positive [31, 38, 44] (by decide +kernel), rfl⟩

abbrev lbank_44_3_16_170 : P1_7.Bank := ⟨⟨2914, 4048, 900, 491000⟩, 757231912222720, 7525755318442⟩
theorem lbank_44_3_16_170_ok : P3_7_1.BankOK lbank_44_3_16_170 :=
  lbank_ok 2914 4048 900 491000 757231912222720 7525755318442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_44_3_16_170 : Cover (Positive (entryOfBank lbank_44_3_16_170 44 3 16 170 385235 456918 34082)) 2659 2415 [2659] := ⟨by decide, by decide, positive [31, 37, 44] (by decide +kernel), rfl⟩

abbrev lbank_44_4_16_206 : P1_7.Bank := ⟨⟨2923, 4061, 900, 491000⟩, 762480328966144, 7603868694653⟩
theorem lbank_44_4_16_206_ok : P3_7_1.BankOK lbank_44_4_16_206 :=
  lbank_ok 2923 4061 900 491000 762480328966144 7603868694653 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_44_4_16_206 : Cover (Positive (entryOfBank lbank_44_4_16_206 44 4 16 206 513647 445781 45219)) 2659 2415 [2659] := ⟨by decide, by decide, positive [32, 39, 44] (by decide +kernel), rfl⟩

abbrev lbank_44_5_16_258 : P1_7.Bank := ⟨⟨2926, 4065, 900, 491000⟩, 764234052665344, 7628014137747⟩
theorem lbank_44_5_16_258_ok : P3_7_1.BankOK lbank_44_5_16_258 :=
  lbank_ok 2926 4065 900 491000 764234052665344 7628014137747 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_44_5_16_258 : Cover (Positive (entryOfBank lbank_44_5_16_258 44 5 16 258 642059 437863 53137)) 2659 2415 [2659] := ⟨by decide, by decide, positive [33, 41, 44] (by decide +kernel), rfl⟩

abbrev lbank_47_1_17_99 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_47_1_17_99_ok : P3_7_1.BankOK lbank_47_1_17_99 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_1_17_99 : Cover (Positive (entryOfBank lbank_47_1_17_99 47 1 17 99 128411 471760 19240)) 2659 2415 [2659] := ⟨by decide, by decide, positive [30, 31, 33, 36, 39, 42, 46, 47] (by decide +kernel), rfl⟩

abbrev lbank_47_2_13_101 : P1_7.Bank := ⟨⟨2895, 4020, 900, 491000⟩, 746214748323840, 7359369846882⟩
theorem lbank_47_2_13_101_ok : P3_7_1.BankOK lbank_47_2_13_101 :=
  lbank_ok 2895 4020 900 491000 746214748323840 7359369846882 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_2_13_101 : Cover (Positive (entryOfBank lbank_47_2_13_101 47 2 13 101 256823 470399 20601)) 2659 2415 [2659] := ⟨by decide, by decide, positive [34, 35, 36, 38, 40, 41, 42, 43, 44, 45, 46, 47] (by decide +kernel), rfl⟩

abbrev lbank_47_3_9_105 : P1_7.Bank := ⟨⟨2897, 4023, 900, 491000⟩, 747370434527232, 7377075857392⟩
theorem lbank_47_3_9_105_ok : P3_7_1.BankOK lbank_47_3_9_105 :=
  lbank_ok 2897 4023 900 491000 747370434527232 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_3_9_105 : Cover (Positive (entryOfBank lbank_47_3_9_105 47 3 9 105 385235 470129 20871)) 2659 2415 [2659] := ⟨by decide, by decide, positive [38, 39, 41, 43, 45, 47] (by decide +kernel), rfl⟩

abbrev lbank_47_4_5_105 : P1_7.Bank := ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩
theorem lbank_47_4_5_105_ok : P3_7_1.BankOK lbank_47_4_5_105 :=
  lbank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_4_5_105 : Cover (Positive (entryOfBank lbank_47_4_5_105 47 4 5 105 513647 470432 20568)) 2659 2415 [2659] := ⟨by decide, by decide, positive [42, 43, 44, 45, 46, 47] (by decide +kernel), rfl⟩

abbrev lbank_47_5_3_110 : P1_7.Bank := ⟨⟨2896, 4022, 900, 491000⟩, 746792473329664, 7371170634916⟩
theorem lbank_47_5_3_110_ok : P3_7_1.BankOK lbank_47_5_3_110 :=
  lbank_ok 2896 4022 900 491000 746792473329664 7371170634916 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_5_3_110 : Cover (Positive (entryOfBank lbank_47_5_3_110 47 5 3 110 642059 469735 21265)) 2659 2415 [2659] := ⟨by decide, by decide, positive [44, 45, 46, 47] (by decide +kernel), rfl⟩

abbrev lbank_47_6_1_113 : P1_7.Bank := ⟨⟨2900, 4027, 900, 491000⟩, 749105735270400, 7400728958046⟩
theorem lbank_47_6_1_113_ok : P3_7_1.BankOK lbank_47_6_1_113 :=
  lbank_ok 2900 4027 900 491000 749105735270400 7400728958046 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_47_6_1_113 : Cover (Positive (entryOfBank lbank_47_6_1_113 47 6 1 113 770471 467873 23127)) 2659 2415 [2659] := ⟨by decide, by decide, positive [46, 47] (by decide +kernel), rfl⟩

abbrev lbank_51_4_5_97 : P1_7.Bank := ⟨⟨2895, 4020, 900, 491000⟩, 746214748323840, 7359369846882⟩
theorem lbank_51_4_5_97_ok : P3_7_1.BankOK lbank_51_4_5_97 :=
  lbank_ok 2895 4020 900 491000 746214748323840 7359369846882 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_51_4_5_97 : Cover (Positive (entryOfBank lbank_51_4_5_97 51 4 5 97 513647 472701 18299)) 2659 2415 [2659] := ⟨by decide, by decide, positive [47, 49, 51] (by decide +kernel), rfl⟩

abbrev lbank_51_5_3_95 : P1_7.Bank := ⟨⟨2892, 4016, 900, 491000⟩, 744482990456832, 7335806873258⟩
theorem lbank_51_5_3_95_ok : P3_7_1.BankOK lbank_51_5_3_95 :=
  lbank_ok 2892 4016 900 491000 744482990456832 7335806873258 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_51_5_3_95 : Cover (Positive (entryOfBank lbank_51_5_3_95 51 5 3 95 642059 473134 17866)) 2659 2415 [2659] := ⟨by decide, by decide, positive [48, 49, 50, 51] (by decide +kernel), rfl⟩

abbrev lbank_54_3_9_85 : P1_7.Bank := ⟨⟨2887, 4009, 900, 491000⟩, 741601451180032, 7294695368607⟩
theorem lbank_54_3_9_85_ok : P3_7_1.BankOK lbank_54_3_9_85 :=
  lbank_ok 2887 4009 900 491000 741601451180032 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_54_3_9_85 : Cover (Positive (entryOfBank lbank_54_3_9_85 54 3 9 85 385235 475329 15671)) 2659 2415 [2659] := ⟨by decide, by decide, positive [46, 48, 50, 52, 54] (by decide +kernel), rfl⟩

abbrev lbank_54_4_5_87 : P1_7.Bank := ⟨⟨2889, 4012, 900, 491000⟩, 742753358315520, 7312295321506⟩
theorem lbank_54_4_5_87_ok : P3_7_1.BankOK lbank_54_4_5_87 :=
  lbank_ok 2889 4012 900 491000 742753358315520 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_54_4_5_87 : Cover (Positive (entryOfBank lbank_54_4_5_87 54 4 5 87 513647 475071 15929)) 2659 2415 [2659] := ⟨by decide, by decide, positive [49, 50, 51, 52, 53, 54] (by decide +kernel), rfl⟩

abbrev lbank_54_5_3_90 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_54_5_3_90_ok : P3_7_1.BankOK lbank_54_5_3_90 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_54_5_3_90 : Cover (Positive (entryOfBank lbank_54_5_3_90 54 5 3 90 642059 473770 17230)) 2659 2415 [2659] := ⟨by decide, by decide, positive [51, 52, 53, 54] (by decide +kernel), rfl⟩

abbrev lbank_54_6_1_89 : P1_7.Bank := ⟨⟨2897, 4023, 900, 491000⟩, 747370434527232, 7377075857392⟩
theorem lbank_54_6_1_89_ok : P3_7_1.BankOK lbank_54_6_1_89 :=
  lbank_ok 2897 4023 900 491000 747370434527232 7377075857392 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_54_6_1_89 : Cover (Positive (entryOfBank lbank_54_6_1_89 54 6 1 89 770471 468861 22139)) 2659 2415 [2659] := ⟨by decide, by decide, positive [53, 54] (by decide +kernel), rfl⟩

abbrev lbank_58_4_5_82 : P1_7.Bank := ⟨⟨2886, 4007, 900, 491000⟩, 741025851899904, 7282978105976⟩
theorem lbank_58_4_5_82_ok : P3_7_1.BankOK lbank_58_4_5_82 :=
  lbank_ok 2886 4007 900 491000 741025851899904 7282978105976 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4_5_82 : Cover (Positive (entryOfBank lbank_58_4_5_82 58 4 5 82 513647 476528 14472)) 2659 2415 [2659] := ⟨by decide, by decide, positive [54, 56, 58] (by decide +kernel), rfl⟩

abbrev lbank_60_3_9_75 : P1_7.Bank := ⟨⟨2881, 3999, 900, 491000⟩, 738151398375424, 7236237213692⟩
theorem lbank_60_3_9_75_ok : P3_7_1.BankOK lbank_60_3_9_75 :=
  lbank_ok 2881 3999 900 491000 738151398375424 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_60_3_9_75 : Cover (Positive (entryOfBank lbank_60_3_9_75 60 3 9 75 385235 477889 13111)) 2659 2415 [2659] := ⟨by decide, by decide, positive [51, 52, 53, 54, 55, 56, 57, 58, 59, 60] (by decide +kernel), rfl⟩

abbrev lbank_60_4_5_77 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_60_4_5_77_ok : P3_7_1.BankOK lbank_60_4_5_77 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_60_4_5_77 : Cover (Positive (entryOfBank lbank_60_4_5_77 60 4 5 77 513647 476827 14173)) 2659 2415 [2659] := ⟨by decide, by decide, positive [55, 56, 57, 58, 59, 60] (by decide +kernel), rfl⟩

abbrev lbank_60_5_1_80 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_60_5_1_80_ok : P3_7_1.BankOK lbank_60_5_1_80 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_60_5_1_80 : Cover (Positive (entryOfBank lbank_60_5_1_80 60 5 1 80 642059 474605 16395)) 2659 2415 [2659] := ⟨by decide, by decide, positive [60] (by decide +kernel), rfl⟩

abbrev lbank_66_5_1_71 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_66_5_1_71_ok : P3_7_1.BankOK lbank_66_5_1_71 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_66_5_1_71 : Cover (Positive (entryOfBank lbank_66_5_1_71 66 5 1 71 642059 475211 15789)) 2659 2415 [2659] := ⟨by decide, by decide, positive [66] (by decide +kernel), rfl⟩

abbrev lbank_70_4_4_72 : P1_7.Bank := ⟨⟨2885, 4005, 900, 491000⟩, 740450488811520, 7271273666377⟩
theorem lbank_70_4_4_72_ok : P3_7_1.BankOK lbank_70_4_4_72 :=
  lbank_ok 2885 4005 900 491000 740450488811520 7271273666377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_4_4_72 : Cover (Positive (entryOfBank lbank_70_4_4_72 70 4 4 72 513647 477495 13505)) 2659 2415 [2659] := ⟨by decide, by decide, positive [70] (by decide +kernel), rfl⟩

abbrev lbank_71_5_1_70 : P1_7.Bank := ⟨⟨2891, 4014, 900, 491000⟩, 743906210217984, 7324044673252⟩
theorem lbank_71_5_1_70_ok : P3_7_1.BankOK lbank_71_5_1_70 :=
  lbank_ok 2891 4014 900 491000 743906210217984 7324044673252 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_71_5_1_70 : Cover (Positive (entryOfBank lbank_71_5_1_70 71 5 1 70 642059 475561 15439)) 2659 2415 [2659] := ⟨by decide, by decide, positive [71] (by decide +kernel), rfl⟩

abbrev lbank_76_5_1_65 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_76_5_1_65_ok : P3_7_1.BankOK lbank_76_5_1_65 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_76_5_1_65 : Cover (Positive (entryOfBank lbank_76_5_1_65 76 5 1 65 642059 475839 15161)) 2659 2415 [2659] := ⟨by decide, by decide, positive [76] (by decide +kernel), rfl⟩

abbrev lbank_81_5_1_60 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_81_5_1_60_ok : P3_7_1.BankOK lbank_81_5_1_60 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_81_5_1_60 : Cover (Positive (entryOfBank lbank_81_5_1_60 81 5 1 60 642059 475988 15012)) 2659 2415 [2659] := ⟨by decide, by decide, positive [80, 81] (by decide +kernel), rfl⟩

abbrev lbank_85_4_4_62 : P1_7.Bank := ⟨⟨2883, 4003, 900, 491000⟩, 739300471209984, 7259582042602⟩
theorem lbank_85_4_4_62_ok : P3_7_1.BankOK lbank_85_4_4_62 :=
  lbank_ok 2883 4003 900 491000 739300471209984 7259582042602 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_85_4_4_62 : Cover (Positive (entryOfBank lbank_85_4_4_62 85 4 4 62 513647 478345 12655)) 2659 2415 [2659] := ⟨by decide, by decide, positive [85] (by decide +kernel), rfl⟩

abbrev lbank_95_4_4_57 : P1_7.Bank := ⟨⟨2880, 3998, 900, 491000⟩, 737577216245760, 7230409005092⟩
theorem lbank_95_4_4_57_ok : P3_7_1.BankOK lbank_95_4_4_57 :=
  lbank_ok 2880 3998 900 491000 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_95_4_4_57 : Cover (Positive (entryOfBank lbank_95_4_4_57 95 4 4 57 513647 478720 12280)) 2659 2415 [2659] := ⟨by decide, by decide, positive [94, 95] (by decide +kernel), rfl⟩

end Koala6978.Mid80.Leaves
