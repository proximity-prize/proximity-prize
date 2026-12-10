import ProximityPrize.SubmissionLower.Opt6972FastCover_74
import ProximityPrize.SubmissionLower.Band74U_HelperForbid2
import ProximityPrize.SubmissionLower.Band74U_PairBanks

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

namespace Koala6974.Band74U.RescueSrc
noncomputable section

open Polynomial Finset
open K1_14 (Jet L Shape)
open K1_14_1 (PoleData CRTLift evaluated)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_mul seedDegree_mul)
open _root_.Lower6960 _root_.Research6969 Research6966
open PhysicalWindow
open Koala6974.Band74U.Helper5 (helperBank helperCutoff helperReserve helperU bankAt)
open Koala6974.Band74U.HelperForbid (avoiding_of_tri_cover)
open Koala6974.Band74U.HelperForbid2 (IsHeavy IsDeep)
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

abbrev bankR_2127_2959_664 (u : ℕ) : P1_7.Bank := ⟨⟨2127,2959,664,u⟩,297058068070400,2165802984475⟩
theorem bankR_2127_2959_664_ok (u : ℕ) : P3_7_1.BankOK (bankR_2127_2959_664 u) :=
  bank_ok 2127 2959 664 u 297058068070400 2165802984475 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_3269_4547_1021 (u : ℕ) : P1_7.Bank := ⟨⟨3269,4547,1021,u⟩,1077978359922688,12070626219841⟩
theorem bankR_3269_4547_1021_ok (u : ℕ) : P3_7_1.BankOK (bankR_3269_4547_1021 u) :=
  bank_ok 3269 4547 1021 u 1077978359922688 12070626219841 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_6647_9246_2076 (u : ℕ) : P1_7.Bank := ⟨⟨6647,9246,2076,u⟩,9055665510154240,206168379361401⟩
theorem bankR_6647_9246_2076_ok (u : ℕ) : P3_7_1.BankOK (bankR_6647_9246_2076 u) :=
  bank_ok 6647 9246 2076 u 9055665510154240 206168379361401 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_13297_18494_4153 (u : ℕ) : P1_7.Bank := ⟨⟨13297,18494,4153,u⟩,72469761122369536,3298982300018041⟩
theorem bankR_13297_18494_4153_ok (u : ℕ) : P3_7_1.BankOK (bankR_13297_18494_4153 u) :=
  bank_ok 13297 18494 4153 u 72469761122369536 3298982300018041 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_19945_27741_6229 (u : ℕ) : P1_7.Bank := ⟨⟨19945,27741,6229,u⟩,244528207686533120,16697560989166205⟩
theorem bankR_19945_27741_6229_ok (u : ℕ) : P3_7_1.BankOK (bankR_19945_27741_6229 u) :=
  bank_ok 19945 27741 6229 u 244528207686533120 16697560989166205 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_34678_48231_10830 (u : ℕ) : P1_7.Bank := ⟨⟨34678,48231,10830,u⟩,1285104071133364224,152552438939334488⟩
theorem bankR_34678_48231_10830_ok (u : ℕ) : P3_7_1.BankOK (bankR_34678_48231_10830 u) :=
  bank_ok 34678 48231 10830 u 1285104071133364224 152552438939334488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_34683_48231_10830 (u : ℕ) : P1_7.Bank := ⟨⟨34683,48231,10830,u⟩,1285519543219257344,152552438939334488⟩
theorem bankR_34683_48231_10830_ok (u : ℕ) : P3_7_1.BankOK (bankR_34683_48231_10830 u) :=
  bank_ok 34683 48231 10830 u 1285519543219257344 152552438939334488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_34688_48231_10830 (u : ℕ) : P1_7.Bank := ⟨⟨34688,48231,10830,u⟩,1285935086287192064,152552438939334488⟩
theorem bankR_34688_48231_10830_ok (u : ℕ) : P3_7_1.BankOK (bankR_34688_48231_10830 u) :=
  bank_ok 34688 48231 10830 u 1285935086287192064 152552438939334488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_34693_48231_10830 (u : ℕ) : P1_7.Bank := ⟨⟨34693,48231,10830,u⟩,1286350700337168384,152552438939334488⟩
theorem bankR_34693_48231_10830_ok (u : ℕ) : P3_7_1.BankOK (bankR_34693_48231_10830 u) :=
  bank_ok 34693 48231 10830 u 1286350700337168384 152552438939334488 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_1757_2444_536 (u : ℕ) : P1_7.Bank := ⟨⟨1757,2444,536,u⟩,164615410155520,990746891298⟩
theorem bankR_1757_2444_536_ok (u : ℕ) : P3_7_1.BankOK (bankR_1757_2444_536 u) :=
  bank_ok 1757 2444 536 u 164615410155520 990746891298 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_3024_4206_922 (u : ℕ) : P1_7.Bank := ⟨⟨3024,4206,922,u⟩,837964443942912,8674702051209⟩
theorem bankR_3024_4206_922_ok (u : ℕ) : P3_7_1.BankOK (bankR_3024_4206_922 u) :=
  bank_ok 3024 4206 922 u 837964443942912 8674702051209 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_6048_8412_1845 (u : ℕ) : P1_7.Bank := ⟨⟨6048,8412,1845,u⟩,6701235230736384,138715652195771⟩
theorem bankR_6048_8412_1845_ok (u : ℕ) : P3_7_1.BankOK (bankR_6048_8412_1845 u) :=
  bank_ok 6048 8412 1845 u 6701235230736384 138715652195771 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_8263_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8263,11492,2521,u⟩,17087562202480640,483122636685517⟩
theorem bankR_8263_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankR_8263_11492_2521 u) :=
  bank_ok 8263 11492 2521 u 17087562202480640 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_14872_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14872,20685,4537,u⟩,99594947834150912,5068815110180087⟩
theorem bankR_14872_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14872_20685_4537 u) :=
  bank_ok 14872 20685 4537 u 99594947834150912 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21481_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21481,29879,6554,u⟩,300116666698956800,22065592170957173⟩
theorem bankR_21481_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21481_29879_6554 u) :=
  bank_ok 21481 29879 6554 u 300116666698956800 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_2750_3824_838 (u : ℕ) : P1_7.Bank := ⟨⟨2750,3824,838,u⟩,630035852558336,5926931532826⟩
theorem bankR_2750_3824_838_ok (u : ℕ) : P3_7_1.BankOK (bankR_2750_3824_838 u) :=
  bank_ok 2750 3824 838 u 630035852558336 5926931532826 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_4544_6320_1386 (u : ℕ) : P1_7.Bank := ⟨⟨4544,6320,1386,u⟩,2842507046289408,44207931012786⟩
theorem bankR_4544_6320_1386_ok (u : ℕ) : P3_7_1.BankOK (bankR_4544_6320_1386 u) :=
  bank_ok 4544 6320 1386 u 2842507046289408 44207931012786 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21482_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21482,29879,6554,u⟩,300147949332070400,22065592170957173⟩
theorem bankR_21482_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21482_29879_6554 u) :=
  bank_ok 21482 29879 6554 u 300147949332070400 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21484_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21484,29879,6554,u⟩,300210519753359360,22065592170957173⟩
theorem bankR_21484_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21484_29879_6554 u) :=
  bank_ok 21484 29879 6554 u 300210519753359360 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21487_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21487,29879,6554,u⟩,300304388272947200,22065592170957173⟩
theorem bankR_21487_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21487_29879_6554 u) :=
  bank_ok 21487 29879 6554 u 300304388272947200 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_5 (u : ℕ) : P1_7.Bank := ⟨⟨26000,36153,7930,u⟩,532003293522821120,47293188339362755⟩
theorem bankS3_5_ok (u : ℕ) : P3_7_1.BankOK (bankS3_5 u) :=
  bank_ok 26000 36153 7930 u 532003293522821120 47293188339362755 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankS3_0 (u : ℕ) : P1_7.Bank := ⟨⟨1200,1669,366,u⟩,52501327642624,215795999824⟩
theorem bankS3_0_ok (u : ℕ) : P3_7_1.BankOK (bankS3_0 u) :=
  bank_ok 1200 1669 366 u 52501327642624 215795999824 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_2066_2873_630 (u : ℕ) : P1_7.Bank := ⟨⟨2066,2873,630,u⟩,267443819249664,1890743776856⟩
theorem bankR_2066_2873_630_ok (u : ℕ) : P3_7_1.BankOK (bankR_2066_2873_630 u) :=
  bank_ok 2066 2873 630 u 267443819249664 1890743776856 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_4131_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4131,5745,1260,u⟩,2135945192669184,30190922234628⟩
theorem bankR_4131_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4131_5745_1260 u) :=
  bank_ok 4131 5745 1260 u 2135945192669184 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_8264_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8264,11492,2521,u⟩,17092192406601728,483122636685517⟩
theorem bankR_8264_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankR_8264_11492_2521 u) :=
  bank_ok 8264 11492 2521 u 17092192406601728 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_14874_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14874,20685,4537,u⟩,99624937888940032,5068815110180087⟩
theorem bankR_14874_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14874_20685_4537 u) :=
  bank_ok 14874 20685 4537 u 99624937888940032 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21486_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21486,29879,6554,u⟩,300273097048064000,22065592170957173⟩
theorem bankR_21486_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21486_29879_6554 u) :=
  bank_ok 21486 29879 6554 u 300273097048064000 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21490_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21490,29879,6554,u⟩,300398272257720320,22065592170957173⟩
theorem bankR_21490_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21490_29879_6554 u) :=
  bank_ok 21490 29879 6554 u 300398272257720320 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_8232_11446_2562 (u : ℕ) : P1_7.Bank := ⟨⟨8232,11446,2562,u⟩,17153112353800192,482946474432907⟩
theorem bankR_8232_11446_2562_ok (u : ℕ) : P3_7_1.BankOK (bankR_8232_11446_2562 u) :=
  bank_ok 8232 11446 2562 u 17153112353800192 482946474432907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_8233_11446_2562 (u : ℕ) : P1_7.Bank := ⟨⟨8233,11446,2562,u⟩,17157783229300736,482946474432907⟩
theorem bankR_8233_11446_2562_ok (u : ℕ) : P3_7_1.BankOK (bankR_8233_11446_2562 u) :=
  bank_ok 8233 11446 2562 u 17157783229300736 482946474432907 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_13211_18367_3967 (u : ℕ) : P1_7.Bank := ⟨⟨13211,18367,3967,u⟩,68979199951503360,3113448292953796⟩
theorem bankR_13211_18367_3967_ok (u : ℕ) : P3_7_1.BankOK (bankR_13211_18367_3967 u) :=
  bank_ok 13211 18367 3967 u 68979199951503360 3113448292953796 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_4132_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4132,5745,1260,u⟩,2137102826340352,30190922234628⟩
theorem bankR_4132_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4132_5745_1260 u) :=
  bank_ok 4132 5745 1260 u 2137102826340352 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_8265_11492_2521 (u : ℕ) : P1_7.Bank := ⟨⟨8265,11492,2521,u⟩,17096823271849984,483122636685517⟩
theorem bankR_8265_11492_2521_ok (u : ℕ) : P3_7_1.BankOK (bankR_8265_11492_2521 u) :=
  bank_ok 8265 11492 2521 u 17096823271849984 483122636685517 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_14878_20685_4537 (u : ℕ) : P1_7.Bank := ⟨⟨14878,20685,4537,u⟩,99684932273831936,5068815110180087⟩
theorem bankR_14878_20685_4537_ok (u : ℕ) : P3_7_1.BankOK (bankR_14878_20685_4537 u) :=
  bank_ok 14878 20685 4537 u 99684932273831936 5068815110180087 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_4133_5745_1260 (u : ℕ) : P1_7.Bank := ⟨⟨4133,5745,1260,u⟩,2138260790575104,30190922234628⟩
theorem bankR_4133_5745_1260_ok (u : ℕ) : P3_7_1.BankOK (bankR_4133_5745_1260 u) :=
  bank_ok 4133 5745 1260 u 2138260790575104 30190922234628 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21443_29807_6538 (u : ℕ) : P1_7.Bank := ⟨⟨21443,29807,6538,u⟩,298373907939328000,21853148538536044⟩
theorem bankR_21443_29807_6538_ok (u : ℕ) : P3_7_1.BankOK (bankR_21443_29807_6538 u) :=
  bank_ok 21443 29807 6538 u 298373907939328000 21853148538536044 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21787_30285_6643 (u : ℕ) : P1_7.Bank := ⟨⟨21787,30285,6643,u⟩,312968522174038016,23289338119682095⟩
theorem bankR_21787_30285_6643_ok (u : ℕ) : P3_7_1.BankOK (bankR_21787_30285_6643 u) :=
  bank_ok 21787 30285 6643 u 312968522174038016 23289338119682095 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21496_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21496,29879,6554,u⟩,300586086622822400,22065592170957173⟩
theorem bankR_21496_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21496_29879_6554 u) :=
  bank_ok 21496 29879 6554 u 300586086622822400 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

abbrev bankR_21492_29879_6554 (u : ℕ) : P1_7.Bank := ⟨⟨21492,29879,6554,u⟩,300460870172672000,22065592170957173⟩
theorem bankR_21492_29879_6554_ok (u : ℕ) : P3_7_1.BankOK (bankR_21492_29879_6554 u) :=
  bank_ok 21492 29879 6554 u 300460870172672000 22065592170957173 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def req_av_S2_0_s31 : Request := ⟨bankR_2127_2959_664 29415, 0, 2, 1, 299924, 31⟩
theorem av_S2_0_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2127_2959_664 29415).shape (Lower6960.HelperSource.cutoffCount (bankR_2127_2959_664 29415).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_0_s31 [2298, 2322, 2395, 2618, 2645] (bankR_2127_2959_664_ok 29415) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_1_s31 : Request := ⟨bankR_3269_4547_1021 41727, 6, 2, 1, 299924, 31⟩
theorem av_S2_1_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_3269_4547_1021 41727).shape (Lower6960.HelperSource.cutoffCount (bankR_3269_4547_1021 41727).shape 179691 h 6 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_1_s31 [2292, 2298, 2316, 2370, 2532, 2645] (bankR_3269_4547_1021_ok 41727) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_2_s31 : Request := ⟨bankR_6647_9246_2076 93436, 25, 2, 1, 299924, 31⟩
theorem av_S2_2_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_6647_9246_2076 93436).shape (Lower6960.HelperSource.cutoffCount (bankR_6647_9246_2076 93436).shape 179691 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_2_s31 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_6647_9246_2076_ok 93436) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_3_s31 : Request := ⟨bankR_13297_18494_4153 203044, 62, 2, 1, 299924, 31⟩
theorem av_S2_3_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_13297_18494_4153 203044).shape (Lower6960.HelperSource.cutoffCount (bankR_13297_18494_4153 203044).shape 179691 h 62 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_3_s31 [2291, 2294, 2303, 2329, 2406, 2632, 2645] (bankR_13297_18494_4153_ok 203044) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_4_s31 : Request := ⟨bankR_19945_27741_6229 250361, 90, 2, 1, 299924, 31⟩
theorem av_S2_4_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_19945_27741_6229 250361).shape (Lower6960.HelperSource.cutoffCount (bankR_19945_27741_6229 250361).shape 179691 h 90 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_4_s31 [2291, 2294, 2303, 2329, 2406, 2632, 2645] (bankR_19945_27741_6229_ok 250361) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a3_s24 : Request := ⟨bankR_1757_2444_536 57099, 0, 3, 1, 385277, 24⟩
theorem av_S3_0_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_1757_2444_536 57099).shape (Lower6960.HelperSource.cutoffCount (bankR_1757_2444_536 57099).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a3_s24 [2294, 2307, 2347, 2472, 2645] (bankR_1757_2444_536_ok 57099) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a3_s24 : Request := ⟨bankR_3024_4206_922 89842, 7, 3, 1, 385277, 24⟩
theorem av_S3_1_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_3024_4206_922 89842).shape (Lower6960.HelperSource.cutoffCount (bankR_3024_4206_922 89842).shape 179691 h 7 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a3_s24 [2293, 2303, 2333, 2425, 2645] (bankR_3024_4206_922_ok 89842) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a3_s24 : Request := ⟨bankR_6048_8412_1845 177023, 25, 3, 1, 385277, 24⟩
theorem av_S3_2_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_6048_8412_1845 177023).shape (Lower6960.HelperSource.cutoffCount (bankR_6048_8412_1845 177023).shape 179691 h 25 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a3_s24 [2291, 2294, 2303, 2331, 2415, 2645] (bankR_6048_8412_1845_ok 177023) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a3_s24 : Request := ⟨bankR_8263_11492_2521 338057, 45, 3, 1, 385277, 24⟩
theorem av_S3_3_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8263_11492_2521 338057).shape (Lower6960.HelperSource.cutoffCount (bankR_8263_11492_2521 338057).shape 179691 h 45 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a3_s24 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_8263_11492_2521_ok 338057) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a3_s24 : Request := ⟨bankR_14872_20685_4537 413636, 75, 3, 1, 385277, 24⟩
theorem av_S3_4_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14872_20685_4537 413636).shape (Lower6960.HelperSource.cutoffCount (bankR_14872_20685_4537 413636).shape 179691 h 75 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a3_s24 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_14872_20685_4537_ok 413636) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s24 : Request := ⟨bankR_21481_29879_6554 344628, 46, 3, 1, 385277, 24⟩
theorem av_S3_5_a3_s24 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 24 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21481_29879_6554 344628).shape (Lower6960.HelperSource.cutoffCount (bankR_21481_29879_6554 344628).shape 179691 h 46 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s24 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21481_29879_6554_ok 344628) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a3_s26 : Request := ⟨bankR_1757_2444_536 37041, 0, 3, 1, 385277, 26⟩
theorem av_S3_0_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_1757_2444_536 37041).shape (Lower6960.HelperSource.cutoffCount (bankR_1757_2444_536 37041).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a3_s26 [2295, 2311, 2361, 2517, 2645] (bankR_1757_2444_536_ok 37041) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a3_s26 : Request := ⟨bankR_2750_3824_838 60885, 7, 3, 1, 385277, 26⟩
theorem av_S3_1_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2750_3824_838 60885).shape (Lower6960.HelperSource.cutoffCount (bankR_2750_3824_838 60885).shape 179691 h 7 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a3_s26 [2292, 2298, 2316, 2371, 2540, 2645] (bankR_2750_3824_838_ok 60885) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a3_s26 : Request := ⟨bankR_4544_6320_1386 114136, 20, 3, 1, 385277, 26⟩
theorem av_S3_2_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4544_6320_1386 114136).shape (Lower6960.HelperSource.cutoffCount (bankR_4544_6320_1386 114136).shape 179691 h 20 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a3_s26 [2293, 2302, 2329, 2411, 2645] (bankR_4544_6320_1386_ok 114136) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a3_s26 : Request := ⟨bankR_8263_11492_2521 225371, 47, 3, 1, 385277, 26⟩
theorem av_S3_3_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8263_11492_2521 225371).shape (Lower6960.HelperSource.cutoffCount (bankR_8263_11492_2521 225371).shape 179691 h 47 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a3_s26 [2292, 2298, 2316, 2370, 2533, 2645] (bankR_8263_11492_2521_ok 225371) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a3_s26 : Request := ⟨bankR_14872_20685_4537 290909, 77, 3, 1, 385277, 26⟩
theorem av_S3_4_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14872_20685_4537 290909).shape (Lower6960.HelperSource.cutoffCount (bankR_14872_20685_4537 290909).shape 179691 h 77 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a3_s26 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_14872_20685_4537_ok 290909) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s26 : Request := ⟨bankR_21482_29879_6554 297520, 64, 3, 1, 385277, 26⟩
theorem av_S3_5_a3_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21482_29879_6554 297520).shape (Lower6960.HelperSource.cutoffCount (bankR_21482_29879_6554 297520).shape 179691 h 64 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s26 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_21482_29879_6554_ok 297520) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s29 : Request := ⟨bankR_21484_29879_6554 379338, 166, 3, 1, 385277, 29⟩
theorem av_S3_5_a3_s29 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 29 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21484_29879_6554 379338).shape (Lower6960.HelperSource.cutoffCount (bankR_21484_29879_6554 379338).shape 179691 h 166 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s29 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21484_29879_6554_ok 379338) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a4_s16 : Request := ⟨bankS3_0 29250, 0, 4, 1, 513703, 16⟩
theorem av_S3_0_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 29250).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 29250).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a4_s16 [2298, 2323, 2404, 2645] (bankS3_0_ok 29250) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a4_s16 : Request := ⟨bankR_2066_2873_630 63223, 13, 4, 1, 513703, 16⟩
theorem av_S3_1_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2873_630 63223).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2873_630 63223).shape 179691 h 13 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a4_s16 [2294, 2306, 2344, 2461, 2645] (bankR_2066_2873_630_ok 63223) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a4_s16 : Request := ⟨bankR_4131_5745_1260 133471, 39, 4, 1, 513703, 16⟩
theorem av_S3_2_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4131_5745_1260 133471).shape (Lower6960.HelperSource.cutoffCount (bankR_4131_5745_1260 133471).shape 179691 h 39 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a4_s16 [2292, 2298, 2316, 2371, 2538, 2645] (bankR_4131_5745_1260_ok 133471) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a4_s16 : Request := ⟨bankR_8264_11492_2521 354545, 107, 4, 1, 513703, 16⟩
theorem av_S3_3_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8264_11492_2521 354545).shape (Lower6960.HelperSource.cutoffCount (bankR_8264_11492_2521 354545).shape 179691 h 107 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a4_s16 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_8264_11492_2521_ok 354545) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a4_s16 : Request := ⟨bankR_14874_20685_4537 373760, 131, 4, 1, 513703, 16⟩
theorem av_S3_4_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14874_20685_4537 373760).shape (Lower6960.HelperSource.cutoffCount (bankR_14874_20685_4537 373760).shape 179691 h 131 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a4_s16 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_14874_20685_4537_ok 373760) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s16 : Request := ⟨bankR_21486_29879_6554 616735, 225, 4, 1, 513703, 16⟩
theorem av_S3_5_a4_s16 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 16 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21486_29879_6554 616735).shape (Lower6960.HelperSource.cutoffCount (bankR_21486_29879_6554 616735).shape 179691 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s16 [2291, 2294, 2303, 2329, 2407, 2640, 2645] (bankR_21486_29879_6554_ok 616735) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s20 : Request := ⟨bankR_21486_29879_6554 529958, 245, 4, 1, 513703, 20⟩
theorem av_S3_5_a4_s20 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 20 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21486_29879_6554 529958).shape (Lower6960.HelperSource.cutoffCount (bankR_21486_29879_6554 529958).shape 179691 h 245 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s20 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21486_29879_6554_ok 529958) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a5_s13 : Request := ⟨bankS3_0 18975, 0, 5, 1, 642129, 13⟩
theorem av_S3_0_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 18975).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 18975).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a5_s13 [2299, 2328, 2421, 2645] (bankS3_0_ok 18975) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a5_s13 : Request := ⟨bankR_2066_2873_630 37376, 14, 5, 1, 642129, 13⟩
theorem av_S3_1_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2873_630 37376).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2873_630 37376).shape 179691 h 14 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a5_s13 [2298, 2323, 2401, 2643, 2645] (bankR_2066_2873_630_ok 37376) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a5_s13 : Request := ⟨bankR_4132_5745_1260 96942, 60, 5, 1, 642129, 13⟩
theorem av_S3_2_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4132_5745_1260 96942).shape (Lower6960.HelperSource.cutoffCount (bankR_4132_5745_1260 96942).shape 179691 h 60 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a5_s13 [2292, 2298, 2316, 2370, 2534, 2645] (bankR_4132_5745_1260_ok 96942) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a5_s13 : Request := ⟨bankR_8265_11492_2521 254545, 162, 5, 1, 642129, 13⟩
theorem av_S3_3_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8265_11492_2521 254545).shape (Lower6960.HelperSource.cutoffCount (bankR_8265_11492_2521 254545).shape 179691 h 162 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a5_s13 [2292, 2298, 2316, 2370, 2533, 2645] (bankR_8265_11492_2521_ok 254545) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a5_s13 : Request := ⟨bankR_14878_20685_4537 447272, 297, 5, 1, 642129, 13⟩
theorem av_S3_4_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_14878_20685_4537 447272).shape (Lower6960.HelperSource.cutoffCount (bankR_14878_20685_4537 447272).shape 179691 h 297 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a5_s13 [2291, 2293, 2299, 2317, 2371, 2533, 2645] (bankR_14878_20685_4537_ok 447272) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a5_s13 : Request := ⟨bankR_21487_29879_6554 401652, 268, 5, 1, 642129, 13⟩
theorem av_S3_5_a5_s13 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 13 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21487_29879_6554 401652).shape (Lower6960.HelperSource.cutoffCount (bankR_21487_29879_6554 401652).shape 179691 h 268 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a5_s13 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21487_29879_6554_ok 401652) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_0_a6_s9 : Request := ⟨bankS3_0 16099, 0, 6, 1, 770555, 9⟩
theorem av_S3_0_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_0 16099).shape (Lower6960.HelperSource.cutoffCount (bankS3_0 16099).shape 179691 h 0 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_0_a6_s9 [2322, 2426, 2645] (bankS3_0_ok 16099) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_1_a6_s9 : Request := ⟨bankR_2066_2873_630 34028, 24, 6, 1, 770555, 9⟩
theorem av_S3_1_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_2066_2873_630 34028).shape (Lower6960.HelperSource.cutoffCount (bankR_2066_2873_630 34028).shape 179691 h 24 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_1_a6_s9 [2291, 2295, 2307, 2344, 2459, 2645] (bankR_2066_2873_630_ok 34028) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_2_a6_s9 : Request := ⟨bankR_4133_5745_1260 108181, 101, 6, 1, 770555, 9⟩
theorem av_S3_2_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_4133_5745_1260 108181).shape (Lower6960.HelperSource.cutoffCount (bankR_4133_5745_1260 108181).shape 179691 h 101 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_2_a6_s9 [2292, 2298, 2316, 2371, 2538, 2645] (bankR_4133_5745_1260_ok 108181) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_3_a6_s9 : Request := ⟨bankR_21443_29807_6538 561191, 569, 6, 1, 770555, 9⟩
theorem av_S3_3_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21443_29807_6538 561191).shape (Lower6960.HelperSource.cutoffCount (bankR_21443_29807_6538 561191).shape 179691 h 569 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_3_a6_s9 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21443_29807_6538_ok 561191) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_4_a6_s9 : Request := ⟨bankR_21787_30285_6643 561682, 573, 6, 1, 770555, 9⟩
theorem av_S3_4_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21787_30285_6643 561682).shape (Lower6960.HelperSource.cutoffCount (bankR_21787_30285_6643 561682).shape 179691 h 573 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_4_a6_s9 [2291, 2294, 2303, 2329, 2407, 2640, 2645] (bankR_21787_30285_6643_ok 561682) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a6_s9 : Request := ⟨bankR_21496_29879_6554 635950, 614, 6, 1, 770555, 9⟩
theorem av_S3_5_a6_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21496_29879_6554 635950).shape (Lower6960.HelperSource.cutoffCount (bankR_21496_29879_6554 635950).shape 179691 h 614 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a6_s9 [2291, 2294, 2303, 2329, 2407, 2640, 2645] (bankR_21496_29879_6554_ok 635950) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s31 : Request := ⟨bankR_34678_48231_10830 518801, 186, 2, 1, 304303, 31⟩
theorem av_S2_6_s31 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 304303 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 31 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_34678_48231_10830 518801).shape (Lower6960.HelperSource.cutoffCount (bankR_34678_48231_10830 518801).shape 179691 h 186 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s31 [2291, 2294, 2303, 2329, 2405, 2628, 2645] (bankR_34678_48231_10830_ok 518801) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s36 : Request := ⟨bankR_34683_48231_10830 426198, 377, 2, 1, 302953, 36⟩
theorem av_S2_6_s36 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 302953 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 36 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_34683_48231_10830 426198).shape (Lower6960.HelperSource.cutoffCount (bankR_34683_48231_10830 426198).shape 179691 h 377 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s36 [2291, 2294, 2303, 2329, 2406, 2631, 2645] (bankR_34683_48231_10830_ok 426198) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s42 : Request := ⟨bankR_34688_48231_10830 390495, 589, 2, 1, 301108, 42⟩
theorem av_S2_6_s42 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 301108 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 42 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_34688_48231_10830 390495).shape (Lower6960.HelperSource.cutoffCount (bankR_34688_48231_10830 390495).shape 179691 h 589 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s42 [2291, 2294, 2303, 2329, 2406, 2632, 2645] (bankR_34688_48231_10830_ok 390495) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S2_6_s49 : Request := ⟨bankR_34693_48231_10830 373760, 799, 2, 1, 299924, 49⟩
theorem av_S2_6_s49 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 2 ≤ jetDegree G) (hw : 299924 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 49 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_34693_48231_10830 373760).shape (Lower6960.HelperSource.cutoffCount (bankR_34693_48231_10830 373760).shape 179691 h 799 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S2_6_s49 [2291, 2294, 2303, 2329, 2406, 2632, 2645] (bankR_34693_48231_10830_ok 373760) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_M16_a4_s39 : Request := ⟨bankR_13211_18367_3967 182231, 259, 4, 1, 513703, 39⟩
theorem av_M16_a4_s39 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 39 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_13211_18367_3967 182231).shape (Lower6960.HelperSource.cutoffCount (bankR_13211_18367_3967 182231).shape 179691 h 259 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_M16_a4_s39 [2292, 2298, 2317, 2374, 2546, 2645] (bankR_13211_18367_3967_ok 182231) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s37 : Request := ⟨bankR_8232_11446_2562 101900, 150, 4, 1, 513703, 37⟩
theorem av_P5_a4_s37 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 37 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8232_11446_2562 101900).shape (Lower6960.HelperSource.cutoffCount (bankR_8232_11446_2562 101900).shape 179691 h 150 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s37 [2292, 2298, 2316, 2369, 2528, 2645] (bankR_8232_11446_2562_ok 101900) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s38 : Request := ⟨bankR_8233_11446_2562 113636, 166, 4, 1, 513703, 38⟩
theorem av_P5_a4_s38 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 38 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8233_11446_2562 113636).shape (Lower6960.HelperSource.cutoffCount (bankR_8233_11446_2562 113636).shape 179691 h 166 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s38 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_8233_11446_2562_ok 113636) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a4_s44 : Request := ⟨bankR_8233_11446_2562 97272, 194, 4, 1, 513703, 44⟩
theorem av_P5_a4_s44 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 44 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8233_11446_2562 97272).shape (Lower6960.HelperSource.cutoffCount (bankR_8233_11446_2562 97272).shape 179691 h 194 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a4_s44 [2292, 2298, 2316, 2369, 2528, 2645] (bankR_8233_11446_2562_ok 97272) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s35 : Request := ⟨bankR_21487_29879_6554 266528, 258, 3, 1, 385277, 35⟩
theorem av_S3_5_a3_s35 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21487_29879_6554 266528).shape (Lower6960.HelperSource.cutoffCount (bankR_21487_29879_6554 266528).shape 179691 h 258 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s35 [2292, 2298, 2315, 2366, 2518, 2645] (bankR_21487_29879_6554_ok 266528) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s40 : Request := ⟨bankS3_5 370000, 450, 3, 1, 385277, 40⟩
theorem av_S3_5_a3_s40 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 40 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 370000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 370000).shape 179691 h 450 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s40 [2297, 2318, 2381, 2569, 2645] (bankS3_5_ok 370000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s26 : Request := ⟨bankR_21487_29879_6554 404545, 282, 4, 1, 513703, 26⟩
theorem av_S3_5_a4_s26 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 26 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21487_29879_6554 404545).shape (Lower6960.HelperSource.cutoffCount (bankR_21487_29879_6554 404545).shape 179691 h 282 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s26 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_21487_29879_6554_ok 404545) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a4_s34 : Request := ⟨bankR_21490_29879_6554 318181, 377, 4, 1, 513703, 34⟩
theorem av_S3_5_a4_s34 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 4 ≤ jetDegree G) (hw : 513703 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 34 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21490_29879_6554 318181).shape (Lower6960.HelperSource.cutoffCount (bankR_21490_29879_6554 318181).shape 179691 h 377 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a4_s34 [2291, 2294, 2303, 2330, 2410, 2645] (bankR_21490_29879_6554_ok 318181) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a5_s9 : Request := ⟨bankS3_5 550000, 225, 5, 1, 642129, 9⟩
theorem av_S3_5_a5_s9 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 9 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179691 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a5_s9 [2361, 2579, 2645] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a6_s7 : Request := ⟨bankS3_5 550000, 225, 6, 1, 770555, 7⟩
theorem av_S3_5_a6_s7 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 6 ≤ jetDegree G) (hw : 770555 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 7 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179691 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a6_s7 [2545, 2645] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a7_s6 : Request := ⟨bankS3_5 550000, 225, 7, 1, 898981, 6⟩
theorem av_S3_5_a7_s6 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 7 ≤ jetDegree G) (hw : 898981 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 6 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankS3_5 550000).shape (Lower6960.HelperSource.cutoffCount (bankS3_5 550000).shape 179691 h 225 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a7_s6 [2645] (bankS3_5_ok 550000) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s43 : Request := ⟨bankR_21490_29879_6554 230578, 398, 3, 1, 385277, 43⟩
theorem av_S3_5_a3_s43 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 43 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21490_29879_6554 230578).shape (Lower6960.HelperSource.cutoffCount (bankR_21490_29879_6554 230578).shape 179691 h 398 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s43 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_21490_29879_6554_ok 230578) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_S3_5_a3_s45 : Request := ⟨bankR_21492_29879_6554 263636, 462, 3, 1, 385277, 45⟩
theorem av_S3_5_a3_s45 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 3 ≤ jetDegree G) (hw : 385277 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 45 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_21492_29879_6554 263636).shape (Lower6960.HelperSource.cutoffCount (bankR_21492_29879_6554 263636).shape 179691 h 462 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_S3_5_a3_s45 [2292, 2298, 2316, 2369, 2527, 2645] (bankR_21492_29879_6554_ok 263636) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a5_s25 : Request := ⟨bankR_8233_11446_2562 163636, 172, 5, 1, 642129, 25⟩
theorem av_P5_a5_s25 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 25 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8233_11446_2562 163636).shape (Lower6960.HelperSource.cutoffCount (bankR_8233_11446_2562 163636).shape 179691 h 172 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a5_s25 [2291, 2294, 2303, 2330, 2411, 2645] (bankR_8233_11446_2562_ok 163636) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

private def req_av_P5_a5_s35 : Request := ⟨bankR_8233_11446_2562 126446, 199, 5, 1, 642129, 35⟩
theorem av_P5_a5_s35 {h : ℕ} (lo : 2291 ≤ h) (hi : h ≤ 2645) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    {G : Jet} (M : HelperPhysicalModel.Model Crt G) (irr : Irreducible G) (sl : 0 < G.natDegree) (us : UsesSeed G)
    (hd : 5 ≤ jetDegree G) (hw : 642129 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) M.raw)
    (hs : 35 ≤ seedDegree G) :
    ∃ Q ∈ evaluated Crt word (bankR_8233_11446_2562 126446).shape (Lower6960.HelperSource.cutoffCount (bankR_8233_11446_2562 126446).shape 179691 h 199 - 1), ¬ G ∣ Q :=
  avoiding_of_tri_cover req_av_P5_a5_s35 [2292, 2298, 2316, 2370, 2531, 2645] (bankR_8233_11446_2562_ok 126446) rfl (by decide) (by decide) (by decide)
    (by unfold Lower6960.HelperSource.WidthGuard; decide +kernel)
    (_root_.Opt6972FastCover.triangleCover (by decide +kernel)) lo hi Crt word M irr sl us hd hw hs

end
end Koala6974.Band74U.RescueSrc

end Band74U
