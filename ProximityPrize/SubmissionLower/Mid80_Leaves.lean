import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Band78_OrdCoreS2
import ProximityPrize.SubmissionLower.Z6969PoleFast

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace Koala6978.Mid80.Leaves
open _root_.Research6969.PhysicalWindow (Cover)
open Koala6978.Band2429.RectPower (Positive)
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

abbrev lbank_34_1 : P1_7.Bank := ⟨⟨2740, 3823, 858, 400000⟩, 636192559988736, 6031536231066⟩
theorem lbank_34_1_ok : P3_7_1.BankOK lbank_34_1 :=
  lbank_ok 2740 3823 858 400000 636192559988736 6031536231066 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_1 : Cover (Positive (entryOfBank lbank_34_1 34 1 14 143 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_2 : P1_7.Bank := ⟨⟨2410, 3362, 751, 400000⟩, 431409325932544, 3595390627924⟩
theorem lbank_34_2_ok : P3_7_1.BankOK lbank_34_2 :=
  lbank_ok 2410 3362 751 400000 431409325932544 3595390627924 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_2 : Cover (Positive (entryOfBank lbank_34_2 34 2 13 181 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_3 : P1_7.Bank := ⟨⟨1990, 2776, 617, 400000⟩, 242056383692800, 1665593598236⟩
theorem lbank_34_3_ok : P3_7_1.BankOK lbank_34_3 :=
  lbank_ok 1990 2776 617 400000 242056383692800 1665593598236 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_3 : Cover (Positive (entryOfBank lbank_34_3 34 3 12 243 385679 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_4 : P1_7.Bank := ⟨⟨2920, 4074, 900, 400000⟩, 760728730992640, 7682532066492⟩
theorem lbank_34_4_ok : P3_7_1.BankOK lbank_34_4 :=
  lbank_ok 2920 4074 900 400000 760728730992640 7682532066492 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_4 : Cover (Positive (entryOfBank lbank_34_4 34 4 11 309 514239 360000 40000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_5 : P1_7.Bank := ⟨⟨2910, 4061, 897, 400000⟩, 752996268113920, 7584148634694⟩
theorem lbank_34_5_ok : P3_7_1.BankOK lbank_34_5 :=
  lbank_ok 2910 4061 897 400000 752996268113920 7584148634694 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_5 : Cover (Positive (entryOfBank lbank_34_5 34 5 10 407 642799 360000 40000)) 2511 2368 [2410, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_6 : P1_7.Bank := ⟨⟨2580, 3600, 790, 400000⟩, 522237248798720, 4661153815209⟩
theorem lbank_34_6_ok : P3_7_1.BankOK lbank_34_6 :=
  lbank_ok 2580 3600 790 400000 522237248798720 4661153815209 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_6 : Cover (Positive (entryOfBank lbank_34_6 34 6 9 635 771359 360000 40000)) 2511 2368 [2375, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_34_7 : P1_7.Bank := ⟨⟨2930, 4088, 898, 400000⟩, 765281987198976, 7754425391222⟩
theorem lbank_34_7_ok : P3_7_1.BankOK lbank_34_7 :=
  lbank_ok 2930 4088 898 400000 765281987198976 7754425391222 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_34_7 : Cover (Positive (entryOfBank lbank_34_7 34 7 8 1013 899919 320000 80000)) 2511 2368 [2375, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_1 : P1_7.Bank := ⟨⟨2800, 3906, 876, 400000⟩, 678421496070144, 6568680482696⟩
theorem lbank_38_1_ok : P3_7_1.BankOK lbank_38_1 :=
  lbank_ok 2800 3906 876 400000 678421496070144 6568680482696 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_1 : Cover (Positive (entryOfBank lbank_38_1 38 1 15 113 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_2 : P1_7.Bank := ⟨⟨2590, 3613, 805, 400000⟩, 534350154956800, 4785054805915⟩
theorem lbank_38_2_ok : P3_7_1.BankOK lbank_38_2 :=
  lbank_ok 2590 3613 805 400000 534350154956800 4785054805915 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_2 : Cover (Positive (entryOfBank lbank_38_2 38 2 14 131 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_3 : P1_7.Bank := ⟨⟨2310, 3223, 717, 400000⟩, 378801407918080, 3027313373123⟩
theorem lbank_38_3_ok : P3_7_1.BankOK lbank_38_3 :=
  lbank_ok 2310 3223 717 400000 378801407918080 3027313373123 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_3 : Cover (Positive (entryOfBank lbank_38_3 38 3 13 157 385679 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_4 : P1_7.Bank := ⟨⟨2010, 2804, 623, 400000⟩, 249361382506496, 1733282280414⟩
theorem lbank_38_4_ok : P3_7_1.BankOK lbank_38_4 :=
  lbank_ok 2010 2804 623 400000 249361382506496 1733282280414 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_4 : Cover (Positive (entryOfBank lbank_38_4 38 4 12 195 514239 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_5 : P1_7.Bank := ⟨⟨2900, 4046, 894, 400000⟩, 745316376903680, 7474808706783⟩
theorem lbank_38_5_ok : P3_7_1.BankOK lbank_38_5 :=
  lbank_ok 2900 4046 894 400000 745316376903680 7474808706783 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_5 : Cover (Positive (entryOfBank lbank_38_5 38 5 11 235 642799 360000 40000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_38_6 : P1_7.Bank := ⟨⟨2870, 4004, 881, 400000⟩, 720110653538304, 7145927010133⟩
theorem lbank_38_6_ok : P3_7_1.BankOK lbank_38_6 :=
  lbank_ok 2870 4004 881 400000 720110653538304 7145927010133 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_38_6 : Cover (Positive (entryOfBank lbank_38_6 38 6 10 279 771359 360000 40000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_45_1 : P1_7.Bank := ⟨⟨2870, 4004, 897, 400000⟩, 730001877237760, 7246615439504⟩
theorem lbank_45_1_ok : P3_7_1.BankOK lbank_45_1 :=
  lbank_ok 2870 4004 897 400000 730001877237760 7246615439504 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_1 : Cover (Positive (entryOfBank lbank_45_1 45 1 16 87 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_45_2 : P1_7.Bank := ⟨⟨2740, 3823, 854, 400000⟩, 633946558955520, 6009687859362⟩
theorem lbank_45_2_ok : P3_7_1.BankOK lbank_45_2 :=
  lbank_ok 2740 3823 854 400000 633946558955520 6009687859362 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_2 : Cover (Positive (entryOfBank lbank_45_2 45 2 15 93 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_45_3 : P1_7.Bank := ⟨⟨2780, 3879, 866, 400000⟩, 661831384039424, 6366515074582⟩
theorem lbank_45_3_ok : P3_7_1.BankOK lbank_45_3 :=
  lbank_ok 2780 3879 866 400000 661831384039424 6366515074582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_3 : Cover (Positive (entryOfBank lbank_45_3 45 3 14 99 385679 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_45_4 : P1_7.Bank := ⟨⟨2570, 3585, 795, 400000⟩, 520199111966720, 4621535769631⟩
theorem lbank_45_4_ok : P3_7_1.BankOK lbank_45_4 :=
  lbank_ok 2570 3585 795 400000 520199111966720 4621535769631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_4 : Cover (Positive (entryOfBank lbank_45_4 45 4 13 109 514239 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_45_5 : P1_7.Bank := ⟨⟨2140, 2985, 662, 400000⟩, 300454370344960, 2222478572529⟩
theorem lbank_45_5_ok : P3_7_1.BankOK lbank_45_5 :=
  lbank_ok 2140 2985 662 400000 300454370344960 2222478572529 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_45_5 : Cover (Positive (entryOfBank lbank_45_5 45 5 12 123 642799 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_52_1 : P1_7.Bank := ⟨⟨2860, 3990, 894, 400000⟩, 722478575124480, 7146692989483⟩
theorem lbank_52_1_ok : P3_7_1.BankOK lbank_52_1 :=
  lbank_ok 2860 3990 894 400000 722478575124480 7146692989483 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_1 : Cover (Positive (entryOfBank lbank_52_1 52 1 18 77 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_52_2 : P1_7.Bank := ⟨⟨2790, 3892, 869, 400000⟩, 668928047841280, 6452808993948⟩
theorem lbank_52_2_ok : P3_7_1.BankOK lbank_52_2 :=
  lbank_ok 2790 3892 869 400000 668928047841280 6452808993948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_2 : Cover (Positive (entryOfBank lbank_52_2 52 2 17 79 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_52_3 : P1_7.Bank := ⟨⟨2780, 3879, 866, 400000⟩, 661831384039424, 6366515074582⟩
theorem lbank_52_3_ok : P3_7_1.BankOK lbank_52_3 :=
  lbank_ok 2780 3879 866 400000 661831384039424 6366515074582 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_3 : Cover (Positive (entryOfBank lbank_52_3 52 3 16 81 385679 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_52_4 : P1_7.Bank := ⟨⟨2570, 3585, 795, 400000⟩, 520199111966720, 4621535769631⟩
theorem lbank_52_4_ok : P3_7_1.BankOK lbank_52_4 :=
  lbank_ok 2570 3585 795 400000 520199111966720 4621535769631 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_4 : Cover (Positive (entryOfBank lbank_52_4 52 4 15 85 514239 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_52_5 : P1_7.Bank := ⟨⟨2370, 3306, 735, 400000⟩, 408808094433280, 3349548138198⟩
theorem lbank_52_5_ok : P3_7_1.BankOK lbank_52_5 :=
  lbank_ok 2370 3306 735 400000 408808094433280 3349548138198 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_52_5 : Cover (Positive (entryOfBank lbank_52_5 52 5 14 89 642799 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_58_1 : P1_7.Bank := ⟨⟨2860, 3990, 890, 400000⟩, 720029901127680, 7121842293604⟩
theorem lbank_58_1_ok : P3_7_1.BankOK lbank_58_1 :=
  lbank_ok 2860 3990 890 400000 720029901127680 7121842293604 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_1 : Cover (Positive (entryOfBank lbank_58_1 58 1 19 71 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_58_2 : P1_7.Bank := ⟨⟨2820, 3934, 878, 400000⟩, 690522006224896, 6733485050560⟩
theorem lbank_58_2_ok : P3_7_1.BankOK lbank_58_2 :=
  lbank_ok 2820 3934 878 400000 690522006224896 6733485050560 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_2 : Cover (Positive (entryOfBank lbank_58_2 58 2 18 71 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_58_3 : P1_7.Bank := ⟨⟨2800, 3907, 868, 400000⟩, 673724585476096, 6527408417313⟩
theorem lbank_58_3_ok : P3_7_1.BankOK lbank_58_3 :=
  lbank_ok 2800 3907 868 400000 673724585476096 6527408417313 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_3 : Cover (Positive (entryOfBank lbank_58_3 58 3 17 67 385679 388000 12000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_58_4 : P1_7.Bank := ⟨⟨2841, 3964, 881, 400000⟩, 703914438033408, 6918587138353⟩
theorem lbank_58_4_ok : P3_7_1.BankOK lbank_58_4 :=
  lbank_ok 2841 3964 881 400000 703914438033408 6918587138353 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_4 : Cover (Positive (entryOfBank lbank_58_4 58 4 16 67 514239 384000 16000)) 2511 2368 [2369, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_58_5 : P1_7.Bank := ⟨⟨2328, 3248, 722, 400000⟩, 387480983699456, 3120392517842⟩
theorem lbank_58_5_ok : P3_7_1.BankOK lbank_58_5 :=
  lbank_ok 2328 3248 722 400000 387480983699456 3120392517842 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_58_5 : Cover (Positive (entryOfBank lbank_58_5 58 5 15 69 642799 384000 16000)) 2511 2368 [2369, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_64_1 : P1_7.Bank := ⟨⟨2840, 3962, 884, 400000⟩, 705173077360640, 6925622436142⟩
theorem lbank_64_1_ok : P3_7_1.BankOK lbank_64_1 :=
  lbank_ok 2840 3962 884 400000 705173077360640 6925622436142 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_1 : Cover (Positive (entryOfBank lbank_64_1 64 1 20 67 128559 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_64_2 : P1_7.Bank := ⟨⟨2720, 3795, 848, 400000⟩, 620302734196736, 5837006450518⟩
theorem lbank_64_2_ok : P3_7_1.BankOK lbank_64_2 :=
  lbank_ok 2720 3795 848 400000 620302734196736 5837006450518 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_2 : Cover (Positive (entryOfBank lbank_64_2 64 2 19 67 257119 384000 16000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_64_3 : P1_7.Bank := ⟨⟨2770, 3865, 859, 400000⟩, 652484859658240, 6253242510567⟩
theorem lbank_64_3_ok : P3_7_1.BankOK lbank_64_3 :=
  lbank_ok 2770 3865 859 400000 652484859658240 6253242510567 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_3 : Cover (Positive (entryOfBank lbank_64_3 64 3 18 61 385679 388000 12000)) 2511 2368 [2511] := ⟨by decide, by decide, by decide +kernel, rfl⟩

abbrev lbank_64_4 : P1_7.Bank := ⟨⟨2849, 3975, 885, 400000⟩, 710799101788160, 7005232305549⟩
theorem lbank_64_4_ok : P3_7_1.BankOK lbank_64_4 :=
  lbank_ok 2849 3975 885 400000 710799101788160 7005232305549 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem lf_64_4 : Cover (Positive (entryOfBank lbank_64_4 64 4 17 59 514239 384000 16000)) 2511 2368 [2368, 2511] := ⟨by decide, by decide, by decide +kernel, by decide, by decide, by decide +kernel, rfl⟩

end Koala6978.Mid80.Leaves
