import ProximityPrize.SubmissionLower.Opt6972FastCover_74
import ProximityPrize.SubmissionLower.Band74M_HelperForbid2
import ProximityPrize.SubmissionLower.Band74M_PairBanks

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6974.Band74M.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74M.Helper5 (helperBank helperCutoff helperReserve helperU bankAt)
open Koala6974.Band74M.HelperForbid (avoiding_of_tri_cover avoiding_of_rect_cover)
open Koala6974.Band74M.HelperForbid2 (IsHeavy IsDeep)
open scoped Classical

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega,
    ZPoleFast.certified_of_fast b j P jb pole, small⟩

abbrev bankR_1200_1669_366 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1669,366,u⟩,52501327642624,215795999824⟩
theorem bankR_1200_1669_366_ok (u : ℕ) : P3_7_1.BankOK (bankR_1200_1669_366 u) :=
  bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2066_2871_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066,2871,630,u⟩,267443819249664,1886510231272⟩
theorem bankR_2066_2871_630_ok (u : ℕ) : P3_7_1.BankOK (bankR_2066_2871_630 u) :=
  bank_ok 2066 2871 630 u 267443819249664 1886510231272 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2066_2873_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066,2873,630,u⟩,267443819249664,1890743776856⟩
theorem bankR_2066_2873_630_ok (u : ℕ) : P3_7_1.BankOK (bankR_2066_2873_630 u) :=
  bank_ok 2066 2873 630 u 267443819249664 1890743776856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2073_2882_632 (u : ℕ) : P1_7.Bank := ⟨⟨2073,2882,632,u⟩,270125715685376,1914592158836⟩
theorem bankR_2073_2882_632_ok (u : ℕ) : P3_7_1.BankOK (bankR_2073_2882_632 u) :=
  bank_ok 2073 2882 632 u 270125715685376 1914592158836 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2127_2957_664 (u : ℕ) : P1_7.Bank := ⟨⟨2127,2957,664,u⟩,297058068070400,2161091200790⟩
theorem bankR_2127_2957_664_ok (u : ℕ) : P3_7_1.BankOK (bankR_2127_2957_664 u) :=
  bank_ok 2127 2957 664 u 297058068070400 2161091200790 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2548_3540_777 (u : ℕ) : P1_7.Bank := ⟨⟨2548,3540,777,u⟩,501487917858816,4358992391217⟩
theorem bankR_2548_3540_777_ok (u : ℕ) : P3_7_1.BankOK (bankR_2548_3540_777 u) :=
  bank_ok 2548 3540 777 u 501487917858816 4358992391217 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_2750_3823_838 (u : ℕ) : P1_7.Bank := ⟨⟨2750,3823,838,u⟩,630035852558336,5921943371591⟩
theorem bankR_2750_3823_838_ok (u : ℕ) : P3_7_1.BankOK (bankR_2750_3823_838 u) :=
  bank_ok 2750 3823 838 u 630035852558336 5921943371591 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3269_4544_1021 (u : ℕ) : P1_7.Bank := ⟨⟨3269,4544,1021,u⟩,1077978359922688,12044987564918⟩
theorem bankR_3269_4544_1021_ok (u : ℕ) : P3_7_1.BankOK (bankR_3269_4544_1021 u) :=
  bank_ok 3269 4544 1021 u 1077978359922688 12044987564918 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3575_4966_1089 (u : ℕ) : P1_7.Bank := ⟨⟨3575,4966,1089,u⟩,1383252909096960,16857618068305⟩
theorem bankR_3575_4966_1089_ok (u : ℕ) : P3_7_1.BankOK (bankR_3575_4966_1089 u) :=
  bank_ok 3575 4966 1089 u 1383252909096960 16857618068305 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_3931_5459_1199 (u : ℕ) : P1_7.Bank := ⟨⟨3931,5459,1199,u⟩,1840600580096000,24642737533980⟩
theorem bankR_3931_5459_1199_ok (u : ℕ) : P3_7_1.BankOK (bankR_3931_5459_1199 u) :=
  bank_ok 3931 5459 1199 u 1840600580096000 24642737533980 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4132_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4132,5745,1260,u⟩,2137102826340352,30190922234628⟩
theorem bankR_4132_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4132_5745_1260 u) :=
  bank_ok 4132 5745 1260 u 2137102826340352 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4133_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4133,5745,1260,u⟩,2138260790575104,30190922234628⟩
theorem bankR_4133_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4133_5745_1260 u) :=
  bank_ok 4133 5745 1260 u 2138260790575104 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4461_6201_1361 (u : ℕ) : P1_7.Bank := ⟨⟨4461,6201,1361,u⟩,2690100159315968,40997996575084⟩
theorem bankR_4461_6201_1361_ok (u : ℕ) : P3_7_1.BankOK (bankR_4461_6201_1361 u) :=
  bank_ok 4461 6201 1361 u 2690100159315968 40997996575084 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_4544_6319_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4544,6319,1386,u⟩,2842507046289408,44185412841705⟩
theorem bankR_4544_6319_1386_ok (u : ℕ) : P3_7_1.BankOK (bankR_4544_6319_1386 u) :=
  bank_ok 4544 6319 1386 u 2842507046289408 44185412841705 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_5907_8203_1802 (u : ℕ) : P1_7.Bank := ⟨⟨5907,8203,1802,u⟩,6243541350612992,125592538295891⟩
theorem bankR_5907_8203_1802_ok (u : ℕ) : P3_7_1.BankOK (bankR_5907_8203_1802 u) :=
  bank_ok 5907 8203 1802 u 6243541350612992 125592538295891 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_6647_9241_2076 (u : ℕ) : P1_7.Bank := ⟨⟨6647,9241,2076,u⟩,9055665510154240,205809348549456⟩
theorem bankR_6647_9241_2076_ok (u : ℕ) : P3_7_1.BankOK (bankR_6647_9241_2076 u) :=
  bank_ok 6647 9241 2076 u 9055665510154240 205809348549456 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_7862_10919_2398 (u : ℕ) : P1_7.Bank := ⟨⟨7862,10919,2398,u⟩,14715945820880896,394097817144116⟩
theorem bankR_7862_10919_2398_ok (u : ℕ) : P3_7_1.BankOK (bankR_7862_10919_2398 u) :=
  bank_ok 7862 10919 2398 u 14715945820880896 394097817144116 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_8263_11490_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263,11490,2521,u⟩,17087562202480640,482851940858310⟩
theorem bankR_8263_11490_2521_ok (u : ℕ) : P3_7_1.BankOK (bankR_8263_11490_2521 u) :=
  bank_ok 8263 11490 2521 u 17087562202480640 482851940858310 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_9714_13494_3023 (u : ℕ) : P1_7.Bank := ⟨⟨9714,13494,3023,u⟩,28181100201246720,933443956225736⟩
theorem bankR_9714_13494_3023_ok (u : ℕ) : P3_7_1.BankOK (bankR_9714_13494_3023 u) :=
  bank_ok 9714 13494 3023 u 28181100201246720 933443956225736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_9715_13494_3023 (u : ℕ) : P1_7.Bank := ⟨⟨9715,13494,3023,u⟩,28187603308118016,933443956225736⟩
theorem bankR_9715_13494_3023_ok (u : ℕ) : P3_7_1.BankOK (bankR_9715_13494_3023 u) :=
  bank_ok 9715 13494 3023 u 28187603308118016 933443956225736 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10703_14856_3331 (u : ℕ) : P1_7.Bank := ⟨⟨10703,14856,3331,u⟩,37694928956948480,1372145601436160⟩
theorem bankR_10703_14856_3331_ok (u : ℕ) : P3_7_1.BankOK (bankR_10703_14856_3331 u) :=
  bank_ok 10703 14856 3331 u 37694928956948480 1372145601436160 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10742_14925_3277 (u : ℕ) : P1_7.Bank := ⟨⟨10742,14925,3277,u⟩,37534582141878272,1375179338547205⟩
theorem bankR_10742_14925_3277_ok (u : ℕ) : P3_7_1.BankOK (bankR_10742_14925_3277 u) :=
  bank_ok 10742 14925 3277 u 37534582141878272 1375179338547205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10743_14925_3277 (u : ℕ) : P1_7.Bank := ⟨⟨10743,14925,3277,u⟩,37542405711855616,1375179338547205⟩
theorem bankR_10743_14925_3277_ok (u : ℕ) : P3_7_1.BankOK (bankR_10743_14925_3277 u) :=
  bank_ok 10743 14925 3277 u 37542405711855616 1375179338547205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_10744_14916_3277 (u : ℕ) : P1_7.Bank := ⟨⟨10744,14916,3277,u⟩,37550230141140992,1372510657006075⟩
theorem bankR_10744_14916_3277_ok (u : ℕ) : P3_7_1.BankOK (bankR_10744_14916_3277 u) :=
  bank_ok 10744 14916 3277 u 37550230141140992 1372510657006075 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_11981_16644_3655 (u : ℕ) : P1_7.Bank := ⟨⟨11981,16644,3655,u⟩,52076028681519104,2126964733309607⟩
theorem bankR_11981_16644_3655_ok (u : ℕ) : P3_7_1.BankOK (bankR_11981_16644_3655 u) :=
  bank_ok 11981 16644 3655 u 52076028681519104 2126964733309607 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_13297_18483_4153 (u : ℕ) : P1_7.Bank := ⟨⟨13297,18483,4153,u⟩,72469761122369536,3292663357636421⟩
theorem bankR_13297_18483_4153_ok (u : ℕ) : P3_7_1.BankOK (bankR_13297_18483_4153 u) :=
  bank_ok 13297 18483 4153 u 72469761122369536 3292663357636421 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14872_20676_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872,20676,4537,u⟩,99594947834150912,5061716378973377⟩
theorem bankR_14872_20676_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14872_20676_4537 u) :=
  bank_ok 14872 20676 4537 u 99594947834150912 5061716378973377 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14872_20682_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872,20682,4537,u⟩,99594947834150912,5066448114400350⟩
theorem bankR_14872_20682_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14872_20682_4537 u) :=
  bank_ok 14872 20682 4537 u 99594947834150912 5066448114400350 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_14874_20673_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874,20673,4537,u⟩,99624937888940032,5059351639081089⟩
theorem bankR_14874_20673_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14874_20673_4537 u) :=
  bank_ok 14874 20673 4537 u 99624937888940032 5059351639081089 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_17174_23839_5157 (u : ℕ) : P1_7.Bank := ⟨⟨17174,23839,5157,u⟩,151526494238932992,8845654808886623⟩
theorem bankR_17174_23839_5157_ok (u : ℕ) : P3_7_1.BankOK (bankR_17174_23839_5157 u) :=
  bank_ok 17174 23839 5157 u 151526494238932992 8845654808886623 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_17549_24387_5354 (u : ℕ) : P1_7.Bank := ⟨⟨17549,24387,5354,u⟩,163638483934248960,9799594870243792⟩
theorem bankR_17549_24387_5354_ok (u : ℕ) : P3_7_1.BankOK (bankR_17549_24387_5354 u) :=
  bank_ok 17549 24387 5354 u 163638483934248960 9799594870243792 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_19334_26863_5898 (u : ℕ) : P1_7.Bank := ⟨⟨19334,26863,5898,u⟩,218801345677230080,14427879113051588⟩
theorem bankR_19334_26863_5898_ok (u : ℕ) : P3_7_1.BankOK (bankR_19334_26863_5898 u) :=
  bank_ok 19334 26863 5898 u 218801345677230080 14427879113051588 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_19341_26847_5898 (u : ℕ) : P1_7.Bank := ⟨⟨19341,26847,5898,u⟩,218978751885344768,14400222528378948⟩
theorem bankR_19341_26847_5898_ok (u : ℕ) : P3_7_1.BankOK (bankR_19341_26847_5898 u) :=
  bank_ok 19341 26847 5898 u 218978751885344768 14400222528378948 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_19945_27725_6229 (u : ℕ) : P1_7.Bank := ⟨⟨19945,27725,6229,u⟩,244528207686533120,16666545963736005⟩
theorem bankR_19945_27725_6229_ok (u : ℕ) : P3_7_1.BankOK (bankR_19945_27725_6229 u) :=
  bank_ok 19945 27725 6229 u 244528207686533120 16666545963736005 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21481_29862_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21481,29862,6554,u⟩,300116666698956800,22025187467056753⟩
theorem bankR_21481_29862_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21481_29862_6554 u) :=
  bank_ok 21481 29862 6554 u 300116666698956800 22025187467056753 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21482_29862_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21482,29862,6554,u⟩,300147949332070400,22025187467056753⟩
theorem bankR_21482_29862_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21482_29862_6554 u) :=
  bank_ok 21482 29862 6554 u 300147949332070400 22025187467056753 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21487_29862_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21487,29862,6554,u⟩,300304388272947200,22025187467056753⟩
theorem bankR_21487_29862_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21487_29862_6554 u) :=
  bank_ok 21487 29862 6554 u 300304388272947200 22025187467056753 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_21490_29862_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21490,29862,6554,u⟩,300398272257720320,22025187467056753⟩
theorem bankR_21490_29862_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21490_29862_6554 u) :=
  bank_ok 21490 29862 6554 u 300398272257720320 22025187467056753 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23158_32169_7061 (u : ℕ) : P1_7.Bank := ⟨⟨23158,32169,7061,u⟩,375841437000663040,29663171872762402⟩
theorem bankR_23158_32169_7061_ok (u : ℕ) : P3_7_1.BankOK (bankR_23158_32169_7061 u) :=
  bank_ok 23158 32169 7061 u 375841437000663040 29663171872762402 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23206_32246_7078 (u : ℕ) : P1_7.Bank := ⟨⟨23206,32246,7078,u⟩,378279317186019328,29948508245922013⟩
theorem bankR_23206_32246_7078_ok (u : ℕ) : P3_7_1.BankOK (bankR_23206_32246_7078 u) :=
  bank_ok 23206 32246 7078 u 378279317186019328 29948508245922013 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_23211_32246_7078 (u : ℕ) : P1_7.Bank := ⟨⟨23211,32246,7078,u⟩,378461826989948928,29948508245922013⟩
theorem bankR_23211_32246_7078_ok (u : ℕ) : P3_7_1.BankOK (bankR_23211_32246_7078 u) :=
  bank_ok 23211 32246 7078 u 378461826989948928 29948508245922013 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_25353_35227_7734 (u : ℕ) : P1_7.Bank := ⟨⟨25353,35227,7734,u⟩,493334405627248640,42661683083951107⟩
theorem bankR_25353_35227_7734_ok (u : ℕ) : P3_7_1.BankOK (bankR_25353_35227_7734 u) :=
  bank_ok 25353 35227 7734 u 493334405627248640 42661683083951107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_25365_35227_7734 (u : ℕ) : P1_7.Bank := ⟨⟨25365,35227,7734,u⟩,493857365566423040,42661683083951107⟩
theorem bankR_25365_35227_7734_ok (u : ℕ) : P3_7_1.BankOK (bankR_25365_35227_7734 u) :=
  bank_ok 25365 35227 7734 u 493857365566423040 42661683083951107 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_25709_35705_7839 (u : ℕ) : P1_7.Bank := ⟨⟨25709,35705,7839,u⟩,514228455399751680,45024878049440370⟩
theorem bankR_25709_35705_7839_ok (u : ℕ) : P3_7_1.BankOK (bankR_25709_35705_7839 u) :=
  bank_ok 25709 35705 7839 u 514228455399751680 45024878049440370 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_26000_36132_7930 (u : ℕ) : P1_7.Bank := ⟨⟨26000,36132,7930,u⟩,532003293522821120,47204777693240264⟩
theorem bankR_26000_36132_7930_ok (u : ℕ) : P3_7_1.BankOK (bankR_26000_36132_7930 u) :=
  bank_ok 26000 36132 7930 u 532003293522821120 47204777693240264 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_27933_38782_8520 (u : ℕ) : P1_7.Bank := ⟨⟨27933,38782,8520,u⟩,659718132038631424,62699716348278844⟩
theorem bankR_27933_38782_8520_ok (u : ℕ) : P3_7_1.BankOK (bankR_27933_38782_8520 u) :=
  bank_ok 27933 38782 8520 u 659718132038631424 62699716348278844 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_27937_38782_8520 (u : ℕ) : P1_7.Bank := ⟨⟨27937,38782,8520,u⟩,659929670644662272,62699716348278844⟩
theorem bankR_27937_38782_8520_ok (u : ℕ) : P3_7_1.BankOK (bankR_27937_38782_8520 u) :=
  bank_ok 27937 38782 8520 u 659929670644662272 62699716348278844 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_28080_39017_8564 (u : ℕ) : P1_7.Bank := ⟨⟨28080,39017,8564,u⟩,670138080530268160,64188676208915061⟩
theorem bankR_28080_39017_8564_ok (u : ℕ) : P3_7_1.BankOK (bankR_28080_39017_8564 u) :=
  bank_ok 28080 39017 8564 u 670138080530268160 64188676208915061 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_31152_43275_9503 (u : ℕ) : P1_7.Bank := ⟨⟨31152,43275,9503,u⟩,915157900031164416,97171430396819442⟩
theorem bankR_31152_43275_9503_ok (u : ℕ) : P3_7_1.BankOK (bankR_31152_43275_9503 u) :=
  bank_ok 31152 43275 9503 u 915157900031164416 97171430396819442 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_37452_52052_11696 (u : ℕ) : P1_7.Bank := ⟨⟨37452,52052,11696,u⟩,1618779664545218560,207056899263911247⟩
theorem bankR_37452_52052_11696_ok (u : ℕ) : P3_7_1.BankOK (bankR_37452_52052_11696 u) :=
  bank_ok 37452 52052 11696 u 1618779664545218560 207056899263911247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_37463_52052_11696 (u : ℕ) : P1_7.Bank := ⟨⟨37463,52052,11696,u⟩,1619845847150755840,207056899263911247⟩
theorem bankR_37463_52052_11696_ok (u : ℕ) : P3_7_1.BankOK (bankR_37463_52052_11696 u) :=
  bank_ok 37463 52052 11696 u 1619845847150755840 207056899263911247 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_40938_56864_12779 (u : ℕ) : P1_7.Bank := ⟨⟨40938,56864,12779,u⟩,2113451928618270720,294937541547963042⟩
theorem bankR_40938_56864_12779_ok (u : ℕ) : P3_7_1.BankOK (bankR_40938_56864_12779 u) :=
  bank_ok 40938 56864 12779 u 2113451928618270720 294937541547963042 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_45088_62637_14079 (u : ℕ) : P1_7.Bank := ⟨⟨45088,62637,14079,u⟩,2824212743895121920,434271822888294726⟩
theorem bankR_45088_62637_14079_ok (u : ℕ) : P3_7_1.BankOK (bankR_45088_62637_14079 u) :=
  bank_ok 45088 62637 14079 u 2824212743895121920 434271822888294726 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
abbrev bankR_55000_76472_16940 (u : ℕ) : P1_7.Bank := ⟨⟨55000,76472,16940,u⟩,5073087969831157760,953923641135602393⟩
theorem bankR_55000_76472_16940_ok (u : ℕ) : P3_7_1.BankOK (bankR_55000_76472_16940 u) :=
  bank_ok 55000 76472 16940 u 5073087969831157760 953923641135602393 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)


private def req_av_solo_0 : Request := ⟨bankR_2127_2957_664 38411, 0, 2, 1, 300270, 16⟩
theorem av_solo_0 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2127_2957_664 38411).shape (Lower6960.HelperSource.cutoffCount (bankR_2127_2957_664 38411).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_0 5761 [2278, 2284, 2290] (bankR_2127_2957_664_ok 38411) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_0]; omega)
private def req_av_solo_1 : Request := ⟨bankR_3269_4544_1021 59099, 6, 2, 1, 300270, 16⟩
theorem av_solo_1 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_3269_4544_1021 59099).shape (Lower6960.HelperSource.cutoffCount (bankR_3269_4544_1021 59099).shape 179691 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_1 8864 [2277, 2280, 2289, 2290] (bankR_3269_4544_1021_ok 59099) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_1]; omega)
private def req_av_solo_2 : Request := ⟨bankR_6647_9241_2076 123101, 25, 2, 1, 300270, 16⟩
theorem av_solo_2 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_6647_9241_2076 123101).shape (Lower6960.HelperSource.cutoffCount (bankR_6647_9241_2076 123101).shape 179691 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_2 18465 [2277, 2280, 2289, 2290] (bankR_6647_9241_2076_ok 123101) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_2]; omega)
private def req_av_solo_3 : Request := ⟨bankR_13297_18483_4153 248201, 62, 2, 1, 300270, 16⟩
theorem av_solo_3 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_13297_18483_4153 248201).shape (Lower6960.HelperSource.cutoffCount (bankR_13297_18483_4153 248201).shape 179691 h 62 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_3 37230 [2277, 2280, 2289, 2290] (bankR_13297_18483_4153_ok 248201) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_3]; omega)
private def req_av_solo_4 : Request := ⟨bankR_19945_27725_6229 360411, 90, 2, 1, 300270, 16⟩
theorem av_solo_4 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 300270 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_19945_27725_6229 360411).shape (Lower6960.HelperSource.cutoffCount (bankR_19945_27725_6229 360411).shape 179691 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_4 54061 [2277, 2280, 2289, 2290] (bankR_19945_27725_6229_ok 360411) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_4]; omega)
private def req_av_solo_5 : Request := ⟨bankR_37452_52052_11696 761000, 227, 2, 1, 305026, 16⟩
theorem av_solo_5 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 305026 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_37452_52052_11696 761000).shape (Lower6960.HelperSource.cutoffCount (bankR_37452_52052_11696 761000).shape 179691 h 227 - 1), ¬ G ∣ Q :=
  avoiding_of_rect_cover req_av_solo_5 114150 [2277, 2280, 2288, 2290] (bankR_37452_52052_11696_ok 761000) rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (Compact.rectangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw (by dsimp only [req_av_solo_5]; omega)
private def req_av_solo_6 : Request := ⟨bankR_45088_62637_14079 522089, 415, 2, 1, 303743, 36⟩
theorem av_solo_6 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 303743 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 36 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_45088_62637_14079 522089).shape (Lower6960.HelperSource.cutoffCount (bankR_45088_62637_14079 522089).shape 179691 h 415 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_6 [2277, 2280, 2288, 2290] (bankR_45088_62637_14079_ok 522089) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_7 : Request := ⟨bankR_37463_52052_11696 441809, 589, 2, 1, 301991, 42⟩
theorem av_solo_7 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 301991 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_37463_52052_11696 441809).shape (Lower6960.HelperSource.cutoffCount (bankR_37463_52052_11696 441809).shape 179691 h 589 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_7 [2277, 2280, 2289, 2290] (bankR_37463_52052_11696_ok 441809) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_9 : Request := ⟨bankR_2548_3540_777 69601, 0, 3, 1, 386342, 24⟩
theorem av_solo_9 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2548_3540_777 69601).shape (Lower6960.HelperSource.cutoffCount (bankR_2548_3540_777 69601).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_9 [2277, 2280, 2289, 2290] (bankR_2548_3540_777_ok 69601) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_10 : Request := ⟨bankR_3931_5459_1199 118097, 7, 3, 1, 386342, 24⟩
theorem av_solo_10 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_3931_5459_1199 118097).shape (Lower6960.HelperSource.cutoffCount (bankR_3931_5459_1199 118097).shape 179691 h 7 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_10 [2277, 2280, 2289, 2290] (bankR_3931_5459_1199_ok 118097) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_11 : Request := ⟨bankR_7862_10919_2398 239220, 25, 3, 1, 386342, 24⟩
theorem av_solo_11 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_7862_10919_2398 239220).shape (Lower6960.HelperSource.cutoffCount (bankR_7862_10919_2398 239220).shape 179691 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_11 [2277, 2280, 2289, 2290] (bankR_7862_10919_2398_ok 239220) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_12 : Request := ⟨bankR_11981_16644_3655 379940, 45, 3, 1, 386342, 24⟩
theorem av_solo_12 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_11981_16644_3655 379940).shape (Lower6960.HelperSource.cutoffCount (bankR_11981_16644_3655 379940).shape 179691 h 45 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_12 [2277, 2280, 2289, 2290] (bankR_11981_16644_3655_ok 379940) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_13 : Request := ⟨bankR_19334_26863_5898 567679, 75, 3, 1, 386342, 24⟩
theorem av_solo_13 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_19334_26863_5898 567679).shape (Lower6960.HelperSource.cutoffCount (bankR_19334_26863_5898 567679).shape 179691 h 75 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_13 [2277, 2280, 2289, 2290] (bankR_19334_26863_5898_ok 567679) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_14 : Request := ⟨bankR_21481_29862_6554 422929, 46, 3, 1, 386342, 24⟩
theorem av_solo_14 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21481_29862_6554 422929).shape (Lower6960.HelperSource.cutoffCount (bankR_21481_29862_6554 422929).shape 179691 h 46 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_14 [2277, 2280, 2289, 2290] (bankR_21481_29862_6554_ok 422929) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_15 : Request := ⟨bankR_2073_2882_632 48814, 0, 3, 1, 386342, 26⟩
theorem av_solo_15 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2073_2882_632 48814).shape (Lower6960.HelperSource.cutoffCount (bankR_2073_2882_632 48814).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_15 [2277, 2280, 2289, 2290] (bankR_2073_2882_632_ok 48814) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_16 : Request := ⟨bankR_3575_4966_1089 79393, 7, 3, 1, 386342, 26⟩
theorem av_solo_16 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_3575_4966_1089 79393).shape (Lower6960.HelperSource.cutoffCount (bankR_3575_4966_1089 79393).shape 179691 h 7 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_16 [2277, 2280, 2289, 2290] (bankR_3575_4966_1089_ok 79393) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_17 : Request := ⟨bankR_5907_8203_1802 140417, 20, 3, 1, 386342, 26⟩
theorem av_solo_17 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_5907_8203_1802 140417).shape (Lower6960.HelperSource.cutoffCount (bankR_5907_8203_1802 140417).shape 179691 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_17 [2277, 2280, 2289, 2290] (bankR_5907_8203_1802_ok 140417) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_18 : Request := ⟨bankR_10742_14925_3277 271331, 47, 3, 1, 386342, 26⟩
theorem av_solo_18 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10742_14925_3277 271331).shape (Lower6960.HelperSource.cutoffCount (bankR_10742_14925_3277 271331).shape 179691 h 47 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_18 [2277, 2280, 2289, 2290] (bankR_10742_14925_3277_ok 271331) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_19 : Request := ⟨bankR_17549_24387_5354 394901, 77, 3, 1, 386342, 26⟩
theorem av_solo_19 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_17549_24387_5354 394901).shape (Lower6960.HelperSource.cutoffCount (bankR_17549_24387_5354 394901).shape 179691 h 77 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_19 [2277, 2280, 2289, 2290] (bankR_17549_24387_5354_ok 394901) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_20 : Request := ⟨bankR_21482_29862_6554 356548, 64, 3, 1, 386342, 26⟩
theorem av_solo_20 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21482_29862_6554 356548).shape (Lower6960.HelperSource.cutoffCount (bankR_21482_29862_6554 356548).shape 179691 h 64 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_20 [2277, 2280, 2289, 2290] (bankR_21482_29862_6554_ok 356548) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_21 : Request := ⟨bankR_31152_43275_9503 567311, 203, 3, 1, 386342, 29⟩
theorem av_solo_21 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_31152_43275_9503 567311).shape (Lower6960.HelperSource.cutoffCount (bankR_31152_43275_9503 567311).shape 179691 h 203 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_21 [2277, 2280, 2289, 2290] (bankR_31152_43275_9503_ok 567311) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_22 : Request := ⟨bankR_27933_38782_8520 381967, 315, 3, 1, 386342, 35⟩
theorem av_solo_22 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_27933_38782_8520 381967).shape (Lower6960.HelperSource.cutoffCount (bankR_27933_38782_8520 381967).shape 179691 h 315 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_22 [2277, 2280, 2289, 2290] (bankR_27933_38782_8520_ok 381967) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_23 : Request := ⟨bankR_28080_39017_8564 374925, 450, 3, 1, 386342, 40⟩
theorem av_solo_23 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_28080_39017_8564 374925).shape (Lower6960.HelperSource.cutoffCount (bankR_28080_39017_8564 374925).shape 179691 h 450 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_23 [2277, 2280, 2289, 2290] (bankR_28080_39017_8564_ok 374925) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_24 : Request := ⟨bankR_1200_1669_366 32527, 0, 4, 1, 515123, 16⟩
theorem av_solo_24 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_1200_1669_366 32527).shape (Lower6960.HelperSource.cutoffCount (bankR_1200_1669_366 32527).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_24 [2277, 2280, 2290] (bankR_1200_1669_366_ok 32527) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_25 : Request := ⟨bankR_2066_2871_630 73946, 13, 4, 1, 515123, 16⟩
theorem av_solo_25 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2871_630 73946).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2871_630 73946).shape 179691 h 13 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_25 [2277, 2280, 2289, 2290] (bankR_2066_2871_630_ok 73946) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_26 : Request := ⟨bankR_4461_6201_1361 153930, 39, 4, 1, 515123, 16⟩
theorem av_solo_26 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4461_6201_1361 153930).shape (Lower6960.HelperSource.cutoffCount (bankR_4461_6201_1361 153930).shape 179691 h 39 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_26 [2277, 2280, 2289, 2290] (bankR_4461_6201_1361_ok 153930) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_27 : Request := ⟨bankR_10743_14925_3277 362021, 107, 4, 1, 515123, 16⟩
theorem av_solo_27 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10743_14925_3277 362021).shape (Lower6960.HelperSource.cutoffCount (bankR_10743_14925_3277 362021).shape 179691 h 107 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_27 [2277, 2280, 2289, 2290] (bankR_10743_14925_3277_ok 362021) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_28 : Request := ⟨bankR_14874_20673_4537 429974, 131, 4, 1, 515123, 16⟩
theorem av_solo_28 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14874_20673_4537 429974).shape (Lower6960.HelperSource.cutoffCount (bankR_14874_20673_4537 429974).shape 179691 h 131 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_28 [2277, 2280, 2289, 2290] (bankR_14874_20673_4537_ok 429974) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_29 : Request := ⟨bankR_25353_35227_7734 886106, 274, 4, 1, 515123, 16⟩
theorem av_solo_29 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_25353_35227_7734 886106).shape (Lower6960.HelperSource.cutoffCount (bankR_25353_35227_7734 886106).shape 179691 h 274 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_29 [2277, 2280, 2289, 2290] (bankR_25353_35227_7734_ok 886106) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_30 : Request := ⟨bankR_25353_35227_7734 776436, 299, 4, 1, 515123, 20⟩
theorem av_solo_30 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_25353_35227_7734 776436).shape (Lower6960.HelperSource.cutoffCount (bankR_25353_35227_7734 776436).shape 179691 h 299 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_30 [2277, 2280, 2289, 2290] (bankR_25353_35227_7734_ok 776436) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_31 : Request := ⟨bankR_23206_32246_7078 540369, 310, 4, 1, 515123, 26⟩
theorem av_solo_31 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_23206_32246_7078 540369).shape (Lower6960.HelperSource.cutoffCount (bankR_23206_32246_7078 540369).shape 179691 h 310 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_31 [2277, 2280, 2289, 2290] (bankR_23206_32246_7078_ok 540369) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_32 : Request := ⟨bankR_27937_38782_8520 428299, 460, 4, 1, 515123, 34⟩
theorem av_solo_32 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_27937_38782_8520 428299).shape (Lower6960.HelperSource.cutoffCount (bankR_27937_38782_8520 428299).shape 179691 h 460 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_32 [2277, 2280, 2289, 2290] (bankR_27937_38782_8520_ok 428299) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_33 : Request := ⟨bankR_9714_13494_3023 150448, 183, 4, 1, 515123, 37⟩
theorem av_solo_33 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 37 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_9714_13494_3023 150448).shape (Lower6960.HelperSource.cutoffCount (bankR_9714_13494_3023 150448).shape 179691 h 183 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_33 [2277, 2280, 2289, 2290] (bankR_9714_13494_3023_ok 150448) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_34 : Request := ⟨bankR_10703_14856_3331 146981, 203, 4, 1, 515123, 38⟩
theorem av_solo_34 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 38 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10703_14856_3331 146981).shape (Lower6960.HelperSource.cutoffCount (bankR_10703_14856_3331 146981).shape 179691 h 203 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_34 [2277, 2280, 2289, 2290] (bankR_10703_14856_3331_ok 146981) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_35 : Request := ⟨bankR_17174_23839_5157 237623, 316, 4, 1, 515123, 39⟩
theorem av_solo_35 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_17174_23839_5157 237623).shape (Lower6960.HelperSource.cutoffCount (bankR_17174_23839_5157 237623).shape 179691 h 316 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_35 [2277, 2280, 2289, 2290] (bankR_17174_23839_5157_ok 237623) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_36 : Request := ⟨bankR_10703_14856_3331 123767, 237, 4, 1, 515123, 44⟩
theorem av_solo_36 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10703_14856_3331 123767).shape (Lower6960.HelperSource.cutoffCount (bankR_10703_14856_3331 123767).shape 179691 h 237 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_36 [2277, 2280, 2289, 2290] (bankR_10703_14856_3331_ok 123767) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_37 : Request := ⟨bankR_1200_1669_366 19955, 0, 5, 1, 643904, 13⟩
theorem av_solo_37 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_1200_1669_366 19955).shape (Lower6960.HelperSource.cutoffCount (bankR_1200_1669_366 19955).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_37 [2278, 2285, 2290] (bankR_1200_1669_366_ok 19955) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_38 : Request := ⟨bankR_2066_2873_630 39610, 14, 5, 1, 643904, 13⟩
theorem av_solo_38 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2873_630 39610).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2873_630 39610).shape 179691 h 14 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_38 [2278, 2284, 2290] (bankR_2066_2873_630_ok 39610) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_39 : Request := ⟨bankR_4132_5745_1260 106869, 60, 5, 1, 643904, 13⟩
theorem av_solo_39 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4132_5745_1260 106869).shape (Lower6960.HelperSource.cutoffCount (bankR_4132_5745_1260 106869).shape 179691 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_39 [2277, 2280, 2290] (bankR_4132_5745_1260_ok 106869) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_40 : Request := ⟨bankR_10744_14916_3277 329238, 198, 5, 1, 643904, 13⟩
theorem av_solo_40 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10744_14916_3277 329238).shape (Lower6960.HelperSource.cutoffCount (bankR_10744_14916_3277 329238).shape 179691 h 198 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_40 [2277, 2280, 2289, 2290] (bankR_10744_14916_3277_ok 329238) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_41 : Request := ⟨bankR_19341_26847_5898 585583, 362, 5, 1, 643904, 13⟩
theorem av_solo_41 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_19341_26847_5898 585583).shape (Lower6960.HelperSource.cutoffCount (bankR_19341_26847_5898 585583).shape 179691 h 362 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_41 [2277, 2280, 2289, 2290] (bankR_19341_26847_5898_ok 585583) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_42 : Request := ⟨bankR_21487_29862_6554 506404, 327, 5, 1, 643904, 13⟩
theorem av_solo_42 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21487_29862_6554 506404).shape (Lower6960.HelperSource.cutoffCount (bankR_21487_29862_6554 506404).shape 179691 h 327 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_42 [2277, 2280, 2289, 2290] (bankR_21487_29862_6554_ok 506404) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_43 : Request := ⟨bankR_26000_36132_7930 538313, 274, 5, 1, 643904, 9⟩
theorem av_solo_43 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_26000_36132_7930 538313).shape (Lower6960.HelperSource.cutoffCount (bankR_26000_36132_7930 538313).shape 179691 h 274 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_43 [2277, 2280, 2289, 2290] (bankR_26000_36132_7930_ok 538313) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_44 : Request := ⟨bankR_1200_1669_366 16083, 0, 6, 1, 772685, 9⟩
theorem av_solo_44 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_1200_1669_366 16083).shape (Lower6960.HelperSource.cutoffCount (bankR_1200_1669_366 16083).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_44 [2277, 2281, 2290] (bankR_1200_1669_366_ok 16083) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_45 : Request := ⟨bankR_2066_2873_630 36062, 24, 6, 1, 772685, 9⟩
theorem av_solo_45 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2873_630 36062).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2873_630 36062).shape 179691 h 24 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_45 [2278, 2284, 2290] (bankR_2066_2873_630_ok 36062) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_46 : Request := ⟨bankR_4133_5745_1260 118221, 101, 6, 1, 772685, 9⟩
theorem av_solo_46 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4133_5745_1260 118221).shape (Lower6960.HelperSource.cutoffCount (bankR_4133_5745_1260 118221).shape 179691 h 101 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_46 [2277, 2280, 2289, 2290] (bankR_4133_5745_1260_ok 118221) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_47 : Request := ⟨bankR_23158_32169_7061 682695, 626, 6, 1, 772685, 9⟩
theorem av_solo_47 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_23158_32169_7061 682695).shape (Lower6960.HelperSource.cutoffCount (bankR_23158_32169_7061 682695).shape 179691 h 626 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_47 [2277, 2280, 2289, 2290] (bankR_23158_32169_7061_ok 682695) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_48 : Request := ⟨bankR_25709_35705_7839 762468, 699, 6, 1, 772685, 9⟩
theorem av_solo_48 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_25709_35705_7839 762468).shape (Lower6960.HelperSource.cutoffCount (bankR_25709_35705_7839 762468).shape 179691 h 699 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_48 [2277, 2280, 2289, 2290] (bankR_25709_35705_7839_ok 762468) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_49 : Request := ⟨bankR_25365_35227_7734 725357, 675, 6, 1, 772685, 9⟩
theorem av_solo_49 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_25365_35227_7734 725357).shape (Lower6960.HelperSource.cutoffCount (bankR_25365_35227_7734 725357).shape 179691 h 675 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_49 [2277, 2280, 2289, 2290] (bankR_25365_35227_7734_ok 725357) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_50 : Request := ⟨bankR_26000_36132_7930 538313, 274, 6, 1, 772685, 7⟩
theorem av_solo_50 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 772685 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_26000_36132_7930 538313).shape (Lower6960.HelperSource.cutoffCount (bankR_26000_36132_7930 538313).shape 179691 h 274 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_50 [2290] (bankR_26000_36132_7930_ok 538313) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_51 : Request := ⟨bankR_26000_36132_7930 538313, 274, 7, 1, 901466, 6⟩
theorem av_solo_51 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 901466 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_26000_36132_7930 538313).shape (Lower6960.HelperSource.cutoffCount (bankR_26000_36132_7930 538313).shape 179691 h 274 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_51 [2290] (bankR_26000_36132_7930_ok 538313) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_52 : Request := ⟨bankR_21490_29862_6554 276326, 398, 3, 1, 386342, 43⟩
theorem av_solo_52 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21490_29862_6554 276326).shape (Lower6960.HelperSource.cutoffCount (bankR_21490_29862_6554 276326).shape 179691 h 398 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_52 [2277, 2280, 2289, 2290] (bankR_21490_29862_6554_ok 276326) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_53 : Request := ⟨bankR_23211_32246_7078 277524, 462, 3, 1, 386342, 45⟩
theorem av_solo_53 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_23211_32246_7078 277524).shape (Lower6960.HelperSource.cutoffCount (bankR_23211_32246_7078 277524).shape 179691 h 462 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_53 [2277, 2280, 2289, 2290] (bankR_23211_32246_7078_ok 277524) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_54 : Request := ⟨bankR_9715_13494_3023 230474, 210, 5, 1, 643904, 25⟩
theorem av_solo_54 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_9715_13494_3023 230474).shape (Lower6960.HelperSource.cutoffCount (bankR_9715_13494_3023 230474).shape 179691 h 210 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_54 [2277, 2280, 2289, 2290] (bankR_9715_13494_3023_ok 230474) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_55 : Request := ⟨bankR_10703_14856_3331 160221, 243, 5, 1, 643904, 35⟩
theorem av_solo_55 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 643904 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_10703_14856_3331 160221).shape (Lower6960.HelperSource.cutoffCount (bankR_10703_14856_3331 160221).shape 179691 h 243 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_55 [2277, 2280, 2289, 2290] (bankR_10703_14856_3331_ok 160221) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_56 : Request := ⟨bankR_55000_76472_16940 639591, 467, 3, 1, 386342, 33⟩
theorem av_solo_56 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 33 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_55000_76472_16940 639591).shape (Lower6960.HelperSource.cutoffCount (bankR_55000_76472_16940 639591).shape 179691 h 467 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_56 [2277, 2280, 2289, 2290] (bankR_55000_76472_16940_ok 639591) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_57 : Request := ⟨bankR_55000_76472_16940 1451700, 605, 4, 1, 515123, 20⟩
theorem av_solo_57 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_55000_76472_16940 1451700).shape (Lower6960.HelperSource.cutoffCount (bankR_55000_76472_16940 1451700).shape 179691 h 605 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_57 [2277, 2280, 2289, 2290] (bankR_55000_76472_16940_ok 1451700) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_58 : Request := ⟨bankR_55000_76472_16940 1311837, 770, 4, 1, 515123, 26⟩
theorem av_solo_58 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_55000_76472_16940 1311837).shape (Lower6960.HelperSource.cutoffCount (bankR_55000_76472_16940 1311837).shape 179691 h 770 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_58 [2277, 2280, 2288, 2290] (bankR_55000_76472_16940_ok 1311837) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_59 : Request := ⟨bankR_55000_76472_16940 803516, 770, 4, 1, 515123, 31⟩
theorem av_solo_59 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 515123 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_55000_76472_16940 803516).shape (Lower6960.HelperSource.cutoffCount (bankR_55000_76472_16940 803516).shape 179691 h 770 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_59 [2277, 2280, 2289, 2290] (bankR_55000_76472_16940_ok 803516) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs
private def req_av_solo_60 : Request := ⟨bankR_55000_76472_16940 800000, 435, 3, 1, 386342, 31⟩
theorem av_solo_60 {h : ℕ} (lo : 2277 ≤ h) (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 386342 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_55000_76472_16940 800000).shape (Lower6960.HelperSource.cutoffCount (bankR_55000_76472_16940 800000).shape 179691 h 435 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_solo_60 [2277, 2280, 2289, 2290] (bankR_55000_76472_16940_ok 800000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs


end
end Koala6974.Band74M.RescueSrc

end Band74M
