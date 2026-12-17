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

abbrev lbank_100_5_3_66 : P1_7.Bank := ⟨⟨2883, 4003, 900, 491000⟩, 739300471209984, 7259582042602⟩
theorem lbank_100_5_3_66_ok : P3_7_1.BankOK lbank_100_5_3_66 :=
  lbank_ok 2883 4003 900 491000 739300471209984 7259582042602 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_100_5_3_66 : Cover (Positive (entryOfBank lbank_100_5_3_66 100 5 3 66 641839 476813 14187)) 2703 2401 [2703] := ⟨by decide, by decide, positive [100] (by decide +kernel), rfl⟩

abbrev lbank_100_6_0_48 : P1_7.Bank := ⟨⟨2889, 4012, 897, 491000⟩, 740877249544192, 7293358733572⟩
theorem lbank_100_6_0_48_ok : P3_7_1.BankOK lbank_100_6_0_48 :=
  lbank_ok 2889 4012 897 491000 740877249544192 7293358733572 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_100_6_0_48 : Cover (Positive (entryOfBank lbank_100_6_0_48 100 6 0 48 770207 432304 58696)) 2703 2401 [2703] := ⟨by decide, by decide, positive [100] (by decide +kernel), rfl⟩

abbrev lbank_105_4_5_66 : P1_7.Bank := ⟨⟨2875, 3991, 900, 491000⟩, 734709848473600, 7189701028608⟩
theorem lbank_105_4_5_66_ok : P3_7_1.BankOK lbank_105_4_5_66 :=
  lbank_ok 2875 3991 900 491000 734709848473600 7189701028608 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_105_4_5_66 : Cover (Positive (entryOfBank lbank_105_4_5_66 105 4 5 66 513471 478550 12450)) 2703 2401 [2703] := ⟨by decide, by decide, positive [104, 105] (by decide +kernel), rfl⟩

abbrev lbank_115_5_3_60 : P1_7.Bank := ⟨⟨2819, 3913, 881, 491000⟩, 691757363232768, 6635934824521⟩
theorem lbank_115_5_3_60_ok : P3_7_1.BankOK lbank_115_5_3_60 :=
  lbank_ok 2819 3913 881 491000 691757363232768 6635934824521 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_115_5_3_60 : Cover (Positive (entryOfBank lbank_115_5_3_60 115 5 3 60 641839 477559 13441)) 2703 2401 [2703] := ⟨by decide, by decide, positive [114, 115] (by decide +kernel), rfl⟩

abbrev lbank_116_5_3_60 : P1_7.Bank := ⟨⟨2819, 3913, 881, 491000⟩, 691757363232768, 6635934824521⟩
theorem lbank_116_5_3_60_ok : P3_7_1.BankOK lbank_116_5_3_60 :=
  lbank_ok 2819 3913 881 491000 691757363232768 6635934824521 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_116_5_3_60 : Cover (Positive (entryOfBank lbank_116_5_3_60 116 5 3 60 641839 477559 13441)) 2703 2401 [2703] := ⟨by decide, by decide, positive [115, 116] (by decide +kernel), rfl⟩

abbrev lbank_120_5_3_60 : P1_7.Bank := ⟨⟨2882, 4001, 900, 491000⟩, 738725816696832, 7247903227443⟩
theorem lbank_120_5_3_60_ok : P3_7_1.BankOK lbank_120_5_3_60 :=
  lbank_ok 2882 4001 900 491000 738725816696832 7247903227443 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_120_5_3_60 : Cover (Positive (entryOfBank lbank_120_5_3_60 120 5 3 60 641839 477332 13668)) 2703 2401 [2703] := ⟨by decide, by decide, positive [120] (by decide +kernel), rfl⟩

abbrev lbank_125_4_5_60 : P1_7.Bank := ⟨⟨2855, 3963, 894, 491000⟩, 719650244526080, 6992058125803⟩
theorem lbank_125_4_5_60_ok : P3_7_1.BankOK lbank_125_4_5_60 :=
  lbank_ok 2855 3963 894 491000 719650244526080 6992058125803 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_125_4_5_60 : Cover (Positive (entryOfBank lbank_125_4_5_60 125 4 5 60 513471 479107 11893)) 2703 2401 [2703] := ⟨by decide, by decide, positive [123, 124, 125] (by decide +kernel), rfl⟩

abbrev lbank_125_5_3_60 : P1_7.Bank := ⟨⟨2881, 4000, 900, 491000⟩, 738151398375424, 7242068620842⟩
theorem lbank_125_5_3_60_ok : P3_7_1.BankOK lbank_125_5_3_60 :=
  lbank_ok 2881 4000 900 491000 738151398375424 7242068620842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_125_5_3_60 : Cover (Positive (entryOfBank lbank_125_5_3_60 125 5 3 60 641839 477407 13593)) 2703 2401 [2703] := ⟨by decide, by decide, positive [125] (by decide +kernel), rfl⟩

abbrev lbank_135_5_3_60 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_135_5_3_60_ok : P3_7_1.BankOK lbank_135_5_3_60 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_135_5_3_60 : Cover (Positive (entryOfBank lbank_135_5_3_60 135 5 3 60 641839 477531 13469)) 2703 2401 [2703] := ⟨by decide, by decide, positive [135] (by decide +kernel), rfl⟩

abbrev lbank_145_5_3_60 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_145_5_3_60_ok : P3_7_1.BankOK lbank_145_5_3_60 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_145_5_3_60 : Cover (Positive (entryOfBank lbank_145_5_3_60 145 5 3 60 641839 477531 13469)) 2703 2401 [2703] := ⟨by decide, by decide, positive [145] (by decide +kernel), rfl⟩

abbrev lbank_150_5_3_54 : P1_7.Bank := ⟨⟨2880, 3998, 900, 491000⟩, 737577216245760, 7230409005092⟩
theorem lbank_150_5_3_54_ok : P3_7_1.BankOK lbank_150_5_3_54 :=
  lbank_ok 2880 3998 900 491000 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_150_5_3_54 : Cover (Positive (entryOfBank lbank_150_5_3_54 150 5 3 54 641839 477684 13316)) 2703 2401 [2703] := ⟨by decide, by decide, positive [150] (by decide +kernel), rfl⟩

abbrev lbank_154_5_3_54 : P1_7.Bank := ⟨⟨2880, 3998, 900, 491000⟩, 737577216245760, 7230409005092⟩
theorem lbank_154_5_3_54_ok : P3_7_1.BankOK lbank_154_5_3_54 :=
  lbank_ok 2880 3998 900 491000 737577216245760 7230409005092 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_154_5_3_54 : Cover (Positive (entryOfBank lbank_154_5_3_54 154 5 3 54 641839 477684 13316)) 2703 2401 [2703] := ⟨by decide, by decide, positive [154] (by decide +kernel), rfl⟩

abbrev lbank_171_5_3_54 : P1_7.Bank := ⟨⟨2881, 4000, 900, 491000⟩, 738151398375424, 7242068620842⟩
theorem lbank_171_5_3_54_ok : P3_7_1.BankOK lbank_171_5_3_54 :=
  lbank_ok 2881 4000 900 491000 738151398375424 7242068620842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_171_5_3_54 : Cover (Positive (entryOfBank lbank_171_5_3_54 171 5 3 54 641839 477851 13149)) 2703 2401 [2703] := ⟨by decide, by decide, positive [171] (by decide +kernel), rfl⟩

abbrev lbank_62_1_25_96 : P1_7.Bank := ⟨⟨2893, 4017, 900, 491000⟩, 745060006887424, 7341692793611⟩
theorem lbank_62_1_25_96_ok : P3_7_1.BankOK lbank_62_1_25_96 :=
  lbank_ok 2893 4017 900 491000 745060006887424 7341692793611 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_1_25_96 : Cover (Positive (entryOfBank lbank_62_1_25_96 62 1 25 96 128367 472522 18478)) 2703 2401 [2703] := ⟨by decide, by decide, positive [41, 48, 54, 59, 62] (by decide +kernel), rfl⟩

abbrev lbank_62_2_16_90 : P1_7.Bank := ⟨⟨2858, 3969, 893, 491000⟩, 720735823462400, 7020121807425⟩
theorem lbank_62_2_16_90_ok : P3_7_1.BankOK lbank_62_2_16_90 :=
  lbank_ok 2858 3969 893 491000 720735823462400 7020121807425 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_2_16_90 : Cover (Positive (entryOfBank lbank_62_2_16_90 62 2 16 90 256735 475358 15642)) 2703 2401 [2703] := ⟨by decide, by decide, positive [47, 50, 53, 56, 58, 60, 62] (by decide +kernel), rfl⟩

abbrev lbank_62_3_11_96 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_62_3_11_96_ok : P3_7_1.BankOK lbank_62_3_11_96 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_3_11_96 : Cover (Positive (entryOfBank lbank_62_3_11_96 62 3 11 96 385103 474553 16447)) 2703 2401 [2703] := ⟨by decide, by decide, positive [54, 58, 62] (by decide +kernel), rfl⟩

abbrev lbank_62_4_7_96 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_62_4_7_96_ok : P3_7_1.BankOK lbank_62_4_7_96 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_4_7_96 : Cover (Positive (entryOfBank lbank_62_4_7_96 62 4 7 96 513471 474726 16274)) 2703 2401 [2703] := ⟨by decide, by decide, positive [56, 58, 61, 62] (by decide +kernel), rfl⟩

abbrev lbank_62_5_4_96 : P1_7.Bank := ⟨⟨2887, 4009, 900, 491000⟩, 741601451180032, 7294695368607⟩
theorem lbank_62_5_4_96_ok : P3_7_1.BankOK lbank_62_5_4_96 :=
  lbank_ok 2887 4009 900 491000 741601451180032 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_5_4_96 : Cover (Positive (entryOfBank lbank_62_5_4_96 62 5 4 96 641839 474287 16713)) 2703 2401 [2703] := ⟨by decide, by decide, positive [58, 59, 60, 61, 62] (by decide +kernel), rfl⟩

abbrev lbank_62_6_1_102 : P1_7.Bank := ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩
theorem lbank_62_6_1_102_ok : P3_7_1.BankOK lbank_62_6_1_102 :=
  lbank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_62_6_1_102 : Cover (Positive (entryOfBank lbank_62_6_1_102 62 6 1 102 770207 471292 19708)) 2703 2401 [2703] := ⟨by decide, by decide, positive [62] (by decide +kernel), rfl⟩

abbrev lbank_63_1_24_90 : P1_7.Bank := ⟨⟨2887, 4009, 900, 491000⟩, 741601451180032, 7294695368607⟩
theorem lbank_63_1_24_90_ok : P3_7_1.BankOK lbank_63_1_24_90 :=
  lbank_ok 2887 4009 900 491000 741601451180032 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_1_24_90 : Cover (Positive (entryOfBank lbank_63_1_24_90 63 1 24 90 128367 474171 16829)) 2703 2401 [2703] := ⟨by decide, by decide, positive [41, 46, 51, 56, 59, 62, 63] (by decide +kernel), rfl⟩

abbrev lbank_63_2_16_90 : P1_7.Bank := ⟨⟨2882, 4002, 900, 491000⟩, 738725816696832, 7253741034396⟩
theorem lbank_63_2_16_90_ok : P3_7_1.BankOK lbank_63_2_16_90 :=
  lbank_ok 2882 4002 900 491000 738725816696832 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_2_16_90 : Cover (Positive (entryOfBank lbank_63_2_16_90 63 2 16 90 256735 475345 15655)) 2703 2401 [2703] := ⟨by decide, by decide, positive [49, 53, 57, 61, 63] (by decide +kernel), rfl⟩

abbrev lbank_63_3_11_90 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_63_3_11_90_ok : P3_7_1.BankOK lbank_63_3_11_90 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_3_11_90 : Cover (Positive (entryOfBank lbank_63_3_11_90 63 3 11 90 385103 475737 15263)) 2703 2401 [2703] := ⟨by decide, by decide, positive [53, 55, 57, 59, 61, 63] (by decide +kernel), rfl⟩

abbrev lbank_63_4_7_96 : P1_7.Bank := ⟨⟨2889, 4012, 900, 491000⟩, 742753358315520, 7312295321506⟩
theorem lbank_63_4_7_96_ok : P3_7_1.BankOK lbank_63_4_7_96 :=
  lbank_ok 2889 4012 900 491000 742753358315520 7312295321506 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_4_7_96 : Cover (Positive (entryOfBank lbank_63_4_7_96 63 4 7 96 513471 474866 16134)) 2703 2401 [2703] := ⟨by decide, by decide, positive [58, 62, 63] (by decide +kernel), rfl⟩

abbrev lbank_63_5_4_96 : P1_7.Bank := ⟨⟨2883, 4003, 898, 491000⟩, 738056268677120, 7247054320437⟩
theorem lbank_63_5_4_96_ok : P3_7_1.BankOK lbank_63_5_4_96 :=
  lbank_ok 2883 4003 898 491000 738056268677120 7247054320437 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_5_4_96 : Cover (Positive (entryOfBank lbank_63_5_4_96 63 5 4 96 641839 474358 16642)) 2703 2401 [2703] := ⟨by decide, by decide, positive [60, 62, 63] (by decide +kernel), rfl⟩

abbrev lbank_63_6_1_96 : P1_7.Bank := ⟨⟨2893, 4018, 900, 491000⟩, 745060006887424, 7347581928732⟩
theorem lbank_63_6_1_96_ok : P3_7_1.BankOK lbank_63_6_1_96 :=
  lbank_ok 2893 4018 900 491000 745060006887424 7347581928732 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_63_6_1_96 : Cover (Positive (entryOfBank lbank_63_6_1_96 63 6 1 96 770207 471248 19752)) 2703 2401 [2703] := ⟨by decide, by decide, positive [63] (by decide +kernel), rfl⟩

abbrev lbank_64_1_23_90 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_64_1_23_90_ok : P3_7_1.BankOK lbank_64_1_23_90 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_1_23_90 : Cover (Positive (entryOfBank lbank_64_1_23_90 64 1 23 90 128367 474599 16401)) 2703 2401 [2703] := ⟨by decide, by decide, positive [45, 52, 58, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_2_15_90 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_64_2_15_90_ok : P3_7_1.BankOK lbank_64_2_15_90 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_2_15_90 : Cover (Positive (entryOfBank lbank_64_2_15_90 64 2 15 90 256735 475639 15361)) 2703 2401 [2703] := ⟨by decide, by decide, positive [53, 58, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_3_10_90 : P1_7.Bank := ⟨⟨2881, 4000, 900, 491000⟩, 738151398375424, 7242068620842⟩
theorem lbank_64_3_10_90_ok : P3_7_1.BankOK lbank_64_3_10_90 :=
  lbank_ok 2881 4000 900 491000 738151398375424 7242068620842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_3_10_90 : Cover (Positive (entryOfBank lbank_64_3_10_90 64 3 10 90 385103 475956 15044)) 2703 2401 [2703] := ⟨by decide, by decide, positive [56, 59, 62, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_4_7_90 : P1_7.Bank := ⟨⟨2881, 4000, 900, 491000⟩, 738151398375424, 7242068620842⟩
theorem lbank_64_4_7_90_ok : P3_7_1.BankOK lbank_64_4_7_90 :=
  lbank_ok 2881 4000 900 491000 738151398375424 7242068620842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_4_7_90 : Cover (Positive (entryOfBank lbank_64_4_7_90 64 4 7 90 513471 476002 14998)) 2703 2401 [2703] := ⟨by decide, by decide, positive [57, 58, 59, 60, 61, 62, 63, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_5_4_96 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_64_5_4_96_ok : P3_7_1.BankOK lbank_64_5_4_96 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_5_4_96 : Cover (Positive (entryOfBank lbank_64_5_4_96 64 5 4 96 641839 474389 16611)) 2703 2401 [2703] := ⟨by decide, by decide, positive [62, 64] (by decide +kernel), rfl⟩

abbrev lbank_64_6_1_96 : P1_7.Bank := ⟨⟨2894, 4019, 900, 491000⟩, 745637259509760, 7353474279522⟩
theorem lbank_64_6_1_96_ok : P3_7_1.BankOK lbank_64_6_1_96 :=
  lbank_ok 2894 4019 900 491000 745637259509760 7353474279522 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_6_1_96 : Cover (Positive (entryOfBank lbank_64_6_1_96 64 6 1 96 770207 471302 19698)) 2703 2401 [2703] := ⟨by decide, by decide, positive [64] (by decide +kernel), rfl⟩

abbrev lbank_69_4_7_84 : P1_7.Bank := ⟨⟨2879, 3997, 900, 491000⟩, 737003270307840, 7224583994141⟩
theorem lbank_69_4_7_84_ok : P3_7_1.BankOK lbank_69_4_7_84 :=
  lbank_ok 2879 3997 900 491000 737003270307840 7224583994141 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_69_4_7_84 : Cover (Positive (entryOfBank lbank_69_4_7_84 69 4 7 84 513471 476933 14067)) 2703 2401 [2703] := ⟨by decide, by decide, positive [62, 63, 64, 65, 66, 67, 68, 69] (by decide +kernel), rfl⟩

abbrev lbank_69_5_4_90 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_69_5_4_90_ok : P3_7_1.BankOK lbank_69_5_4_90 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_69_5_4_90 : Cover (Positive (entryOfBank lbank_69_5_4_90 69 5 4 90 641839 474950 16050)) 2703 2401 [2703] := ⟨by decide, by decide, positive [68, 69] (by decide +kernel), rfl⟩

abbrev lbank_69_6_1_84 : P1_7.Bank := ⟨⟨2890, 4013, 900, 491000⟩, 743329666170880, 7318168391797⟩
theorem lbank_69_6_1_84_ok : P3_7_1.BankOK lbank_69_6_1_84 :=
  lbank_ok 2890 4013 900 491000 743329666170880 7318168391797 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_69_6_1_84 : Cover (Positive (entryOfBank lbank_69_6_1_84 69 6 1 84 770207 471630 19370)) 2703 2401 [2703] := ⟨by decide, by decide, positive [68, 69] (by decide +kernel), rfl⟩

abbrev lbank_70_1_20_78 : P1_7.Bank := ⟨⟨2876, 3993, 900, 491000⟩, 735282849644544, 7201315908807⟩
theorem lbank_70_1_20_78_ok : P3_7_1.BankOK lbank_70_1_20_78 :=
  lbank_ok 2876 3993 900 491000 735282849644544 7201315908807 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_1_20_78 : Cover (Positive (entryOfBank lbank_70_1_20_78 70 1 20 78 128367 478185 12815)) 2703 2401 [2703] := ⟨by decide, by decide, positive [51, 54, 57, 60, 63, 66, 68, 70] (by decide +kernel), rfl⟩

abbrev lbank_70_2_14_84 : P1_7.Bank := ⟨⟨2877, 3994, 900, 491000⟩, 735856087007232, 7207128138172⟩
theorem lbank_70_2_14_84_ok : P3_7_1.BankOK lbank_70_2_14_84 :=
  lbank_ok 2877 3994 900 491000 735856087007232 7207128138172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_2_14_84 : Cover (Positive (entryOfBank lbank_70_2_14_84 70 2 14 84 256735 477553 13447)) 2703 2401 [2703] := ⟨by decide, by decide, positive [61, 68, 70] (by decide +kernel), rfl⟩

abbrev lbank_70_3_10_84 : P1_7.Bank := ⟨⟨2880, 3999, 900, 491000⟩, 737577216245760, 7236237213692⟩
theorem lbank_70_3_10_84_ok : P3_7_1.BankOK lbank_70_3_10_84 :=
  lbank_ok 2880 3999 900 491000 737577216245760 7236237213692 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_3_10_84 : Cover (Positive (entryOfBank lbank_70_3_10_84 70 3 10 84 385103 477616 13384)) 2703 2401 [2703] := ⟨by decide, by decide, positive [63, 67, 70] (by decide +kernel), rfl⟩

abbrev lbank_70_4_6_84 : P1_7.Bank := ⟨⟨2874, 3990, 898, 491000⟩, 732902221414400, 7171505952841⟩
theorem lbank_70_4_6_84_ok : P3_7_1.BankOK lbank_70_4_6_84 :=
  lbank_ok 2874 3990 898 491000 732902221414400 7171505952841 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_4_6_84 : Cover (Positive (entryOfBank lbank_70_4_6_84 70 4 6 84 513471 477007 13993)) 2703 2401 [2703] := ⟨by decide, by decide, positive [65, 67, 69, 70] (by decide +kernel), rfl⟩

abbrev lbank_70_5_3_84 : P1_7.Bank := ⟨⟨2885, 4006, 900, 491000⟩, 740450488811520, 7277124283748⟩
theorem lbank_70_5_3_84_ok : P3_7_1.BankOK lbank_70_5_3_84 :=
  lbank_ok 2885 4006 900 491000 740450488811520 7277124283748 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_5_3_84 : Cover (Positive (entryOfBank lbank_70_5_3_84 70 5 3 84 641839 475208 15792)) 2703 2401 [2703] := ⟨by decide, by decide, positive [68, 69, 70] (by decide +kernel), rfl⟩

abbrev lbank_70_6_1_84 : P1_7.Bank := ⟨⟨2821, 3916, 880, 491000⟩, 692262522322944, 6646477678879⟩
theorem lbank_70_6_1_84_ok : P3_7_1.BankOK lbank_70_6_1_84 :=
  lbank_ok 2821 3916 880 491000 692262522322944 6646477678879 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_70_6_1_84 : Cover (Positive (entryOfBank lbank_70_6_1_84 70 6 1 84 770207 472392 18608)) 2703 2401 [2703] := ⟨by decide, by decide, positive [70] (by decide +kernel), rfl⟩

abbrev lbank_75_1_19_78 : P1_7.Bank := ⟨⟨2878, 3995, 900, 491000⟩, 736429560561664, 7212943561582⟩
theorem lbank_75_1_19_78_ok : P3_7_1.BankOK lbank_75_1_19_78 :=
  lbank_ok 2878 3995 900 491000 736429560561664 7212943561582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_1_19_78 : Cover (Positive (entryOfBank lbank_75_1_19_78 75 1 19 78 128367 478881 12119)) 2703 2401 [2703] := ⟨by decide, by decide, positive [63, 72, 75] (by decide +kernel), rfl⟩

abbrev lbank_75_2_13_78 : P1_7.Bank := ⟨⟨2875, 3992, 900, 491000⟩, 734709848473600, 7195506872586⟩
theorem lbank_75_2_13_78_ok : P3_7_1.BankOK lbank_75_2_13_78 :=
  lbank_ok 2875 3992 900 491000 734709848473600 7195506872586 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_2_13_78 : Cover (Positive (entryOfBank lbank_75_2_13_78 75 2 13 78 256735 479075 11925)) 2703 2401 [2703] := ⟨by decide, by decide, positive [65, 70, 75] (by decide +kernel), rfl⟩

abbrev lbank_75_3_9_78 : P1_7.Bank := ⟨⟨2873, 3989, 900, 491000⟩, 733564554706944, 7178098913777⟩
theorem lbank_75_3_9_78_ok : P3_7_1.BankOK lbank_75_3_9_78 :=
  lbank_ok 2873 3989 900 491000 733564554706944 7178098913777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_3_9_78 : Cover (Positive (entryOfBank lbank_75_3_9_78 75 3 9 78 385103 478537 12463)) 2703 2401 [2703] := ⟨by decide, by decide, positive [67, 69, 71, 73, 74, 75] (by decide +kernel), rfl⟩

abbrev lbank_75_4_6_84 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_75_4_6_84_ok : P3_7_1.BankOK lbank_75_4_6_84 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_4_6_84 : Cover (Positive (entryOfBank lbank_75_4_6_84 75 4 6 84 513471 477085 13915)) 2703 2401 [2703] := ⟨by decide, by decide, positive [75] (by decide +kernel), rfl⟩

abbrev lbank_75_5_3_84 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_75_5_3_84_ok : P3_7_1.BankOK lbank_75_5_3_84 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_5_3_84 : Cover (Positive (entryOfBank lbank_75_5_3_84 75 5 3 84 641839 475467 15533)) 2703 2401 [2703] := ⟨by decide, by decide, positive [75] (by decide +kernel), rfl⟩

abbrev lbank_75_6_0_78 : P1_7.Bank := ⟨⟨2887, 4009, 900, 491000⟩, 741601451180032, 7294695368607⟩
theorem lbank_75_6_0_78_ok : P3_7_1.BankOK lbank_75_6_0_78 :=
  lbank_ok 2887 4009 900 491000 741601451180032 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_75_6_0_78 : Cover (Positive (entryOfBank lbank_75_6_0_78 75 6 0 78 770207 471948 19052)) 2703 2401 [2703] := ⟨by decide, by decide, positive [75] (by decide +kernel), rfl⟩

abbrev lbank_80_1_18_72 : P1_7.Bank := ⟨⟨2869, 3982, 900, 491000⟩, 731276801474560, 7137591935076⟩
theorem lbank_80_1_18_72_ok : P3_7_1.BankOK lbank_80_1_18_72 :=
  lbank_ok 2869 3982 900 491000 731276801474560 7137591935076 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_1_18_72 : Cover (Positive (entryOfBank lbank_80_1_18_72 80 1 18 72 128367 480373 10627)) 2703 2401 [2703] := ⟨by decide, by decide, positive [63, 65, 68, 71, 74, 77, 79, 80] (by decide +kernel), rfl⟩

abbrev lbank_80_2_13_78 : P1_7.Bank := ⟨⟨2875, 3991, 900, 491000⟩, 734709848473600, 7189701028608⟩
theorem lbank_80_2_13_78_ok : P3_7_1.BankOK lbank_80_2_13_78 :=
  lbank_ok 2875 3991 900 491000 734709848473600 7189701028608 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_2_13_78 : Cover (Positive (entryOfBank lbank_80_2_13_78 80 2 13 78 256735 479457 11543)) 2703 2401 [2703] := ⟨by decide, by decide, positive [75, 80] (by decide +kernel), rfl⟩

abbrev lbank_80_3_9_78 : P1_7.Bank := ⟨⟨2876, 3994, 900, 491000⟩, 735282849644544, 7207128138172⟩
theorem lbank_80_3_9_78_ok : P3_7_1.BankOK lbank_80_3_9_78 :=
  lbank_ok 2876 3994 900 491000 735282849644544 7207128138172 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_3_9_78 : Cover (Positive (entryOfBank lbank_80_3_9_78 80 3 9 78 385103 478631 12369)) 2703 2401 [2703] := ⟨by decide, by decide, positive [77, 80] (by decide +kernel), rfl⟩

abbrev lbank_80_4_5_78 : P1_7.Bank := ⟨⟨2882, 4002, 900, 491000⟩, 738725816696832, 7253741034396⟩
theorem lbank_80_4_5_78_ok : P3_7_1.BankOK lbank_80_4_5_78 :=
  lbank_ok 2882 4002 900 491000 738725816696832 7253741034396 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_4_5_78 : Cover (Positive (entryOfBank lbank_80_4_5_78 80 4 5 78 513471 477511 13489)) 2703 2401 [2703] := ⟨by decide, by decide, positive [79, 80] (by decide +kernel), rfl⟩

abbrev lbank_80_5_3_78 : P1_7.Bank := ⟨⟨2887, 4009, 900, 491000⟩, 741601451180032, 7294695368607⟩
theorem lbank_80_5_3_78_ok : P3_7_1.BankOK lbank_80_5_3_78 :=
  lbank_ok 2887 4009 900 491000 741601451180032 7294695368607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_5_3_78 : Cover (Positive (entryOfBank lbank_80_5_3_78 80 5 3 78 641839 475868 15132)) 2703 2401 [2703] := ⟨by decide, by decide, positive [80] (by decide +kernel), rfl⟩

abbrev lbank_80_6_0_72 : P1_7.Bank := ⟨⟨2888, 4010, 900, 491000⟩, 742177286651904, 7300558810812⟩
theorem lbank_80_6_0_72_ok : P3_7_1.BankOK lbank_80_6_0_72 :=
  lbank_ok 2888 4010 900 491000 742177286651904 7300558810812 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_80_6_0_72 : Cover (Positive (entryOfBank lbank_80_6_0_72 80 6 0 72 770207 471922 19078)) 2703 2401 [2703] := ⟨by decide, by decide, positive [80] (by decide +kernel), rfl⟩

abbrev lbank_90_3_9_72 : P1_7.Bank := ⟨⟨2873, 3989, 900, 491000⟩, 733564554706944, 7178098913777⟩
theorem lbank_90_3_9_72_ok : P3_7_1.BankOK lbank_90_3_9_72 :=
  lbank_ok 2873 3989 900 491000 733564554706944 7178098913777 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_90_3_9_72 : Cover (Positive (entryOfBank lbank_90_3_9_72 90 3 9 72 385103 479044 11956)) 2703 2401 [2703] := ⟨by decide, by decide, positive [87, 90] (by decide +kernel), rfl⟩

abbrev lbank_90_4_5_72 : P1_7.Bank := ⟨⟨2881, 4000, 900, 491000⟩, 738151398375424, 7242068620842⟩
theorem lbank_90_4_5_72_ok : P3_7_1.BankOK lbank_90_4_5_72 :=
  lbank_ok 2881 4000 900 491000 738151398375424 7242068620842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_90_4_5_72 : Cover (Positive (entryOfBank lbank_90_4_5_72 90 4 5 72 513471 478046 12954)) 2703 2401 [2703] := ⟨by decide, by decide, positive [89, 90] (by decide +kernel), rfl⟩

abbrev lbank_90_5_3_72 : P1_7.Bank := ⟨⟨2884, 4004, 900, 491000⟩, 739875361914880, 7265426252962⟩
theorem lbank_90_5_3_72_ok : P3_7_1.BankOK lbank_90_5_3_72 :=
  lbank_ok 2884 4004 900 491000 739875361914880 7265426252962 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_90_5_3_72 : Cover (Positive (entryOfBank lbank_90_5_3_72 90 5 3 72 641839 476463 14537)) 2703 2401 [2703] := ⟨by decide, by decide, positive [90] (by decide +kernel), rfl⟩

abbrev lbank_90_6_0_60 : P1_7.Bank := ⟨⟨2863, 3975, 891, 491000⟩, 722337660928000, 7042098786831⟩
theorem lbank_90_6_0_60_ok : P3_7_1.BankOK lbank_90_6_0_60 :=
  lbank_ok 2863 3975 891 491000 722337660928000 7042098786831 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_90_6_0_60 : Cover (Positive (entryOfBank lbank_90_6_0_60 90 6 0 60 770207 439510 51490)) 2703 2401 [2703] := ⟨by decide, by decide, positive [90] (by decide +kernel), rfl⟩

end Koala6978.Mid80.Leaves
