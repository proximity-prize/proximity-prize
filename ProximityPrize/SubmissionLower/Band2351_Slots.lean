import ProximityPrize.SubmissionLower.Band2351_HelperForbid2
import ProximityPrize.SubmissionLower.Band2351_RescueSpecs
import ProximityPrize.SubmissionLower.Band2351_RescueTablesCore
import ProximityPrize.SubmissionLower.Band2351_WideProfiles0
import ProximityPrize.SubmissionLower.Band2351_WideProfiles1
import ProximityPrize.SubmissionLower.Band2351_WideProfiles2
import ProximityPrize.SubmissionLower.Band2351_WideProfiles3
import ProximityPrize.SubmissionLower.Band2351_WideProfiles4
import ProximityPrize.SubmissionLower.Band2351_WideProfiles5
import ProximityPrize.SubmissionLower.Band2351_WideProfiles6
import ProximityPrize.SubmissionLower.Band2351_WideProfiles7

section Merged_Band2351_ProfBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000

namespace Koala6976.Band2351.ProfBridge
open B2351

open Koala6976.Band2351.WideShrink (Profile Rows)
open Koala6976.Band2351.WideProfiles
open Koala6976.Band2351.RescueTables (ProfId profParams)
open Koala6976.Band2351.RescueSpecs (fitsAnyBook count_of_fitsAnyBook)

noncomputable def profOf : ProfId → Profile
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0
  | .p_3_3_3_0_0 => WideProfiles.p_3_3_3_0_0
  | .p_7_7_1_0_0 => WideProfiles.p_7_7_1_0_0
  | .p_7_7_2_0_0 => WideProfiles.p_7_7_2_0_0
  | .p_5_5_5_0_0 => WideProfiles.p_5_5_5_0_0
  | .p_7_7_4_0_0 => WideProfiles.p_7_7_4_0_0
  | .p_6_6_6_0_0 => WideProfiles.p_6_6_6_0_0
  | .p_15_1_0_0_0 => WideProfiles.p_15_1_0_0_0
  | .p_15_2_0_0_0 => WideProfiles.p_15_2_0_0_0
  | .p_15_4_0_0_0 => WideProfiles.p_15_4_0_0_0
  | .p_11_11_1_0_0 => WideProfiles.p_11_11_1_0_0
  | .p_11_11_2_0_0 => WideProfiles.p_11_11_2_0_0
  | .p_15_8_0_0_0 => WideProfiles.p_15_8_0_0_0
  | .p_13_13_1_0_0 => WideProfiles.p_13_13_1_0_0
  | .p_14_14_2_0_0 => WideProfiles.p_14_14_2_0_0
  | .p_13_13_4_0_0 => WideProfiles.p_13_13_4_0_0
  | .p_14_14_4_0_0 => WideProfiles.p_14_14_4_0_0
  | .p_9_9_9_0_0 => WideProfiles.p_9_9_9_0_0
  | .p_11_11_8_0_0 => WideProfiles.p_11_11_8_0_0
  | .p_10_10_10_0_0 => WideProfiles.p_10_10_10_0_0
  | .p_13_13_8_0_0 => WideProfiles.p_13_13_8_0_0
  | .p_14_14_8_0_0 => WideProfiles.p_14_14_8_0_0
  | .p_12_12_12_0_0 => WideProfiles.p_12_12_12_0_0
  | .p_13_12_12_0_0 => WideProfiles.p_13_12_12_0_0
  | .p_14_12_12_0_0 => WideProfiles.p_14_12_12_0_0
  | .p_15_15_15_0_0 => WideProfiles.p_15_15_15_0_0
  | .p_19_3_1_0_0 => WideProfiles.p_19_3_1_0_0
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0
  | .p_23_1_0_0_0 => WideProfiles.p_23_1_0_0_0
  | .p_23_2_0_0_0 => WideProfiles.p_23_2_0_0_0
  | .p_21_5_1_0_0 => WideProfiles.p_21_5_1_0_0
  | .p_23_4_0_0_0 => WideProfiles.p_23_4_0_0_0
  | .p_22_6_2_0_0 => WideProfiles.p_22_6_2_0_0
  | .p_21_5_4_0_0 => WideProfiles.p_21_5_4_0_0
  | .p_22_6_4_0_0 => WideProfiles.p_22_6_4_0_0
  | .p_27_1_0_0_0 => WideProfiles.p_27_1_0_0_0
  | .p_27_2_0_0_0 => WideProfiles.p_27_2_0_0_0
  | .p_29_1_0_0_0 => WideProfiles.p_29_1_0_0_0
  | .p_29_1_1_0_0 => WideProfiles.p_29_1_1_0_0
  | .p_31_0_0_0_0 => WideProfiles.p_31_0_0_0_0
  | .p_30_2_0_0_0 => WideProfiles.p_30_2_0_0_0
  | .p_29_4_0_0_0 => WideProfiles.p_29_4_0_0_0
  | .p_30_4_0_0_0 => WideProfiles.p_30_4_0_0_0
  | .p_29_4_4_0_0 => WideProfiles.p_29_4_4_0_0
  | .p_25_9_1_0_0 => WideProfiles.p_25_9_1_0_0
  | .p_27_8_0_0_0 => WideProfiles.p_27_8_0_0_0
  | .p_26_10_2_0_0 => WideProfiles.p_26_10_2_0_0
  | .p_29_8_0_0_0 => WideProfiles.p_29_8_0_0_0
  | .p_30_8_0_0_0 => WideProfiles.p_30_8_0_0_0
  | .p_28_12_4_0_0 => WideProfiles.p_28_12_4_0_0
  | .p_25_9_8_0_0 => WideProfiles.p_25_9_8_0_0
  | .p_26_10_8_0_0 => WideProfiles.p_26_10_8_0_0
  | .p_28_12_8_0_0 => WideProfiles.p_28_12_8_0_0
  | .p_31_15_15_0_0 => WideProfiles.p_31_15_15_0_0
  | .p_19_17_1_0_0 => WideProfiles.p_19_17_1_0_0
  | .p_19_19_0_0_0 => WideProfiles.p_19_19_0_0_0
  | .p_19_18_2_0_0 => WideProfiles.p_19_18_2_0_0
  | .p_21_17_1_0_0 => WideProfiles.p_21_17_1_0_0
  | .p_23_16_0_0_0 => WideProfiles.p_23_16_0_0_0
  | .p_22_18_2_0_0 => WideProfiles.p_22_18_2_0_0
  | .p_21_21_0_0_0 => WideProfiles.p_21_21_0_0_0
  | .p_22_22_0_0_0 => WideProfiles.p_22_22_0_0_0
  | .p_21_20_4_0_0 => WideProfiles.p_21_20_4_0_0
  | .p_22_20_4_0_0 => WideProfiles.p_22_20_4_0_0
  | .p_25_17_1_0_0 => WideProfiles.p_25_17_1_0_0
  | .p_27_16_0_0_0 => WideProfiles.p_27_16_0_0_0
  | .p_26_18_2_0_0 => WideProfiles.p_26_18_2_0_0
  | .p_29_16_0_0_0 => WideProfiles.p_29_16_0_0_0
  | .p_30_16_0_0_0 => WideProfiles.p_30_16_0_0_0
  | .p_28_20_4_0_0 => WideProfiles.p_28_20_4_0_0
  | .p_25_24_0_0_0 => WideProfiles.p_25_24_0_0_0
  | .p_26_24_0_0_0 => WideProfiles.p_26_24_0_0_0
  | .p_26_26_0_0_0 => WideProfiles.p_26_26_0_0_0
  | .p_28_24_0_0_0 => WideProfiles.p_28_24_0_0_0
  | .p_28_28_0_0_0 => WideProfiles.p_28_28_0_0_0
  | .p_29_29_0_0_0 => WideProfiles.p_29_29_0_0_0
  | .p_31_29_0_0_0 => WideProfiles.p_31_29_0_0_0
  | .p_30_30_0_0_0 => WideProfiles.p_30_30_0_0_0
  | .p_31_31_3_0_0 => WideProfiles.p_31_31_3_0_0
  | .p_31_29_4_0_0 => WideProfiles.p_31_29_4_0_0
  | .p_31_31_7_0_0 => WideProfiles.p_31_31_7_0_0
  | .p_26_24_8_0_0 => WideProfiles.p_26_24_8_0_0
  | .p_28_24_8_0_0 => WideProfiles.p_28_24_8_0_0
  | .p_31_29_8_0_0 => WideProfiles.p_31_29_8_0_0
  | .p_31_31_15_0_0 => WideProfiles.p_31_31_15_0_0
  | .p_17_17_16_0_0 => WideProfiles.p_17_17_16_0_0
  | .p_19_16_16_0_0 => WideProfiles.p_19_16_16_0_0
  | .p_18_18_18_0_0 => WideProfiles.p_18_18_18_0_0
  | .p_21_16_16_0_0 => WideProfiles.p_21_16_16_0_0
  | .p_22_16_16_0_0 => WideProfiles.p_22_16_16_0_0
  | .p_20_20_20_0_0 => WideProfiles.p_20_20_20_0_0
  | .p_25_16_16_0_0 => WideProfiles.p_25_16_16_0_0
  | .p_26_16_16_0_0 => WideProfiles.p_26_16_16_0_0
  | .p_28_16_16_0_0 => WideProfiles.p_28_16_16_0_0
  | .p_31_31_23_0_0 => WideProfiles.p_31_31_23_0_0
  | .p_24_24_24_0_0 => WideProfiles.p_24_24_24_0_0
  | .p_31_31_27_0_0 => WideProfiles.p_31_31_27_0_0
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0
  | .p_31_29_29_0_0 => WideProfiles.p_31_29_29_0_0
  | .p_31_31_28_0_0 => WideProfiles.p_31_31_28_0_0
  | .p_31_31_29_0_0 => WideProfiles.p_31_31_29_0_0
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0
  | .pk1_30_30_30 => WideProfiles.pk1_30_30_30
  | .pk1_12_12_12 => WideProfiles.pk1_12_12_12
  | .pk1_14_14_12 => WideProfiles.pk1_14_14_12
  | .pk1_14_14_14 => WideProfiles.pk1_14_14_14
  | .pk1_28_28_28 => WideProfiles.pk1_28_28_28
  | .pk1_30_28_28 => WideProfiles.pk1_30_28_28
  | .pk1_30_30_28 => WideProfiles.pk1_30_30_28
  | .pk1_28_28_0 => WideProfiles.pk1_28_28_0
  | .pk1_30_30_0 => WideProfiles.pk1_30_30_0
  | .pk1_12_12_0 => WideProfiles.pk1_12_12_0
  | .pk1_24_24_24 => WideProfiles.pk1_24_24_24
  | .pk1_26_26_24 => WideProfiles.pk1_26_26_24
  | .pk1_26_26_26 => WideProfiles.pk1_26_26_26
  | .p_13_13_13_0_0 => WideProfiles.p_13_13_13_0_0
  | .p_14_14_14_0_0 => WideProfiles.p_14_14_14_0_0
  | .p_11_11_11_0_0 => WideProfiles.p_11_11_11_0_0
  | .p_7_7_7_0_0 => WideProfiles.p_7_7_7_0_0
  | .p_30_30_30_0_0 => WideProfiles.p_30_30_30_0_0
  | .h1p_k0_dp => WideProfiles.h1p_k0_dp
  | .h1p_raw_hvy => WideProfiles.h1p_raw_hvy
  | .h1p_na_hvy => WideProfiles.h1p_na_hvy
  | .h1p_hvy_hvy => WideProfiles.h1p_hvy_hvy
  | .h1p_dp_hvy => WideProfiles.h1p_dp_hvy

theorem profValid (pid : ProfId) : (profOf pid).Valid := by
  cases pid
  · exact WideProfiles.p_0_0_0_0_0_valid
  · exact WideProfiles.p_3_3_3_0_0_valid
  · exact WideProfiles.p_7_7_1_0_0_valid
  · exact WideProfiles.p_7_7_2_0_0_valid
  · exact WideProfiles.p_5_5_5_0_0_valid
  · exact WideProfiles.p_7_7_4_0_0_valid
  · exact WideProfiles.p_6_6_6_0_0_valid
  · exact WideProfiles.p_15_1_0_0_0_valid
  · exact WideProfiles.p_15_2_0_0_0_valid
  · exact WideProfiles.p_15_4_0_0_0_valid
  · exact WideProfiles.p_11_11_1_0_0_valid
  · exact WideProfiles.p_11_11_2_0_0_valid
  · exact WideProfiles.p_15_8_0_0_0_valid
  · exact WideProfiles.p_13_13_1_0_0_valid
  · exact WideProfiles.p_14_14_2_0_0_valid
  · exact WideProfiles.p_13_13_4_0_0_valid
  · exact WideProfiles.p_14_14_4_0_0_valid
  · exact WideProfiles.p_9_9_9_0_0_valid
  · exact WideProfiles.p_11_11_8_0_0_valid
  · exact WideProfiles.p_10_10_10_0_0_valid
  · exact WideProfiles.p_13_13_8_0_0_valid
  · exact WideProfiles.p_14_14_8_0_0_valid
  · exact WideProfiles.p_12_12_12_0_0_valid
  · exact WideProfiles.p_13_12_12_0_0_valid
  · exact WideProfiles.p_14_12_12_0_0_valid
  · exact WideProfiles.p_15_15_15_0_0_valid
  · exact WideProfiles.p_19_3_1_0_0_valid
  · exact WideProfiles.p_19_3_2_0_0_valid
  · exact WideProfiles.p_23_1_0_0_0_valid
  · exact WideProfiles.p_23_2_0_0_0_valid
  · exact WideProfiles.p_21_5_1_0_0_valid
  · exact WideProfiles.p_23_4_0_0_0_valid
  · exact WideProfiles.p_22_6_2_0_0_valid
  · exact WideProfiles.p_21_5_4_0_0_valid
  · exact WideProfiles.p_22_6_4_0_0_valid
  · exact WideProfiles.p_27_1_0_0_0_valid
  · exact WideProfiles.p_27_2_0_0_0_valid
  · exact WideProfiles.p_29_1_0_0_0_valid
  · exact WideProfiles.p_29_1_1_0_0_valid
  · exact WideProfiles.p_31_0_0_0_0_valid
  · exact WideProfiles.p_30_2_0_0_0_valid
  · exact WideProfiles.p_29_4_0_0_0_valid
  · exact WideProfiles.p_30_4_0_0_0_valid
  · exact WideProfiles.p_29_4_4_0_0_valid
  · exact WideProfiles.p_25_9_1_0_0_valid
  · exact WideProfiles.p_27_8_0_0_0_valid
  · exact WideProfiles.p_26_10_2_0_0_valid
  · exact WideProfiles.p_29_8_0_0_0_valid
  · exact WideProfiles.p_30_8_0_0_0_valid
  · exact WideProfiles.p_28_12_4_0_0_valid
  · exact WideProfiles.p_25_9_8_0_0_valid
  · exact WideProfiles.p_26_10_8_0_0_valid
  · exact WideProfiles.p_28_12_8_0_0_valid
  · exact WideProfiles.p_31_15_15_0_0_valid
  · exact WideProfiles.p_19_17_1_0_0_valid
  · exact WideProfiles.p_19_19_0_0_0_valid
  · exact WideProfiles.p_19_18_2_0_0_valid
  · exact WideProfiles.p_21_17_1_0_0_valid
  · exact WideProfiles.p_23_16_0_0_0_valid
  · exact WideProfiles.p_22_18_2_0_0_valid
  · exact WideProfiles.p_21_21_0_0_0_valid
  · exact WideProfiles.p_22_22_0_0_0_valid
  · exact WideProfiles.p_21_20_4_0_0_valid
  · exact WideProfiles.p_22_20_4_0_0_valid
  · exact WideProfiles.p_25_17_1_0_0_valid
  · exact WideProfiles.p_27_16_0_0_0_valid
  · exact WideProfiles.p_26_18_2_0_0_valid
  · exact WideProfiles.p_29_16_0_0_0_valid
  · exact WideProfiles.p_30_16_0_0_0_valid
  · exact WideProfiles.p_28_20_4_0_0_valid
  · exact WideProfiles.p_25_24_0_0_0_valid
  · exact WideProfiles.p_26_24_0_0_0_valid
  · exact WideProfiles.p_26_26_0_0_0_valid
  · exact WideProfiles.p_28_24_0_0_0_valid
  · exact WideProfiles.p_28_28_0_0_0_valid
  · exact WideProfiles.p_29_29_0_0_0_valid
  · exact WideProfiles.p_31_29_0_0_0_valid
  · exact WideProfiles.p_30_30_0_0_0_valid
  · exact WideProfiles.p_31_31_3_0_0_valid
  · exact WideProfiles.p_31_29_4_0_0_valid
  · exact WideProfiles.p_31_31_7_0_0_valid
  · exact WideProfiles.p_26_24_8_0_0_valid
  · exact WideProfiles.p_28_24_8_0_0_valid
  · exact WideProfiles.p_31_29_8_0_0_valid
  · exact WideProfiles.p_31_31_15_0_0_valid
  · exact WideProfiles.p_17_17_16_0_0_valid
  · exact WideProfiles.p_19_16_16_0_0_valid
  · exact WideProfiles.p_18_18_18_0_0_valid
  · exact WideProfiles.p_21_16_16_0_0_valid
  · exact WideProfiles.p_22_16_16_0_0_valid
  · exact WideProfiles.p_20_20_20_0_0_valid
  · exact WideProfiles.p_25_16_16_0_0_valid
  · exact WideProfiles.p_26_16_16_0_0_valid
  · exact WideProfiles.p_28_16_16_0_0_valid
  · exact WideProfiles.p_31_31_23_0_0_valid
  · exact WideProfiles.p_24_24_24_0_0_valid
  · exact WideProfiles.p_31_31_27_0_0_valid
  · exact WideProfiles.p_29_29_29_0_0_valid
  · exact WideProfiles.p_31_29_29_0_0_valid
  · exact WideProfiles.p_31_31_28_0_0_valid
  · exact WideProfiles.p_31_31_29_0_0_valid
  · exact WideProfiles.p_31_31_31_0_0_valid
  · exact WideProfiles.pk1_30_30_30_valid
  · exact WideProfiles.pk1_12_12_12_valid
  · exact WideProfiles.pk1_14_14_12_valid
  · exact WideProfiles.pk1_14_14_14_valid
  · exact WideProfiles.pk1_28_28_28_valid
  · exact WideProfiles.pk1_30_28_28_valid
  · exact WideProfiles.pk1_30_30_28_valid
  · exact WideProfiles.pk1_28_28_0_valid
  · exact WideProfiles.pk1_30_30_0_valid
  · exact WideProfiles.pk1_12_12_0_valid
  · exact WideProfiles.pk1_24_24_24_valid
  · exact WideProfiles.pk1_26_26_24_valid
  · exact WideProfiles.pk1_26_26_26_valid
  · exact WideProfiles.p_13_13_13_0_0_valid
  · exact WideProfiles.p_14_14_14_0_0_valid
  · exact WideProfiles.p_11_11_11_0_0_valid
  · exact WideProfiles.p_7_7_7_0_0_valid
  · exact WideProfiles.p_30_30_30_0_0_valid
  · exact WideProfiles.h1p_k0_dp_valid
  · exact WideProfiles.h1p_raw_hvy_valid
  · exact WideProfiles.h1p_na_hvy_valid
  · exact WideProfiles.h1p_hvy_hvy_valid
  · exact WideProfiles.h1p_dp_hvy_valid

theorem profParams_eq (pid : ProfId) :
    profParams pid = ((profOf pid).prefixCap, (profOf pid).degCap, (profOf pid).widCap,
      (profOf pid).retainedCredit 0, (profOf pid).retainedCredit 1 + (profOf pid).retainedCredit 2) := by
  cases pid
  · simp [profParams, profOf, WideProfiles.p_0_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_3_3_0_0]
  · simp [profParams, profOf, WideProfiles.p_7_7_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_7_7_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_5_5_5_0_0]
  · simp [profParams, profOf, WideProfiles.p_7_7_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_6_6_6_0_0]
  · simp [profParams, profOf, WideProfiles.p_15_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_15_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_15_4_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_11_11_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_11_11_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_15_8_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_13_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_14_14_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_13_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_14_14_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_9_9_9_0_0]
  · simp [profParams, profOf, WideProfiles.p_11_11_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_10_10_10_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_13_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_14_14_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_12_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_14_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_15_15_15_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_23_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_23_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_5_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_23_4_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_6_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_5_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_6_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_27_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_27_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_1_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_4_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_4_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_4_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_25_9_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_27_8_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_10_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_8_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_8_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_12_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_25_9_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_10_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_12_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_15_15_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_17_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_18_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_17_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_23_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_18_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_21_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_22_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_20_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_20_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_25_17_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_27_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_18_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_20_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_25_24_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_24_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_26_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_24_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_28_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_29_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_29_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_30_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_3_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_29_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_7_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_24_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_24_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_29_8_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_15_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_17_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_18_18_0_0]
  · simp [profParams, profOf, WideProfiles.p_21_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_22_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_20_20_20_0_0]
  · simp [profParams, profOf, WideProfiles.p_25_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_26_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_23_0_0]
  · simp [profParams, profOf, WideProfiles.p_24_24_24_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_27_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_29_29_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_29_29_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_28_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_29_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_31_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_30_30]
  · simp [profParams, profOf, WideProfiles.pk1_12_12_12]
  · simp [profParams, profOf, WideProfiles.pk1_14_14_12]
  · simp [profParams, profOf, WideProfiles.pk1_14_14_14]
  · simp [profParams, profOf, WideProfiles.pk1_28_28_28]
  · simp [profParams, profOf, WideProfiles.pk1_30_28_28]
  · simp [profParams, profOf, WideProfiles.pk1_30_30_28]
  · simp [profParams, profOf, WideProfiles.pk1_28_28_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_30_0]
  · simp [profParams, profOf, WideProfiles.pk1_12_12_0]
  · simp [profParams, profOf, WideProfiles.pk1_24_24_24]
  · simp [profParams, profOf, WideProfiles.pk1_26_26_24]
  · simp [profParams, profOf, WideProfiles.pk1_26_26_26]
  · simp [profParams, profOf, WideProfiles.p_13_13_13_0_0]
  · simp [profParams, profOf, WideProfiles.p_14_14_14_0_0]
  · simp [profParams, profOf, WideProfiles.p_11_11_11_0_0]
  · simp [profParams, profOf, WideProfiles.p_7_7_7_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_30_30_0_0]
  · simp [profParams, profOf, WideProfiles.h1p_k0_dp]
  · simp [profParams, profOf, WideProfiles.h1p_raw_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_na_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_hvy_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_dp_hvy]

section CountPid
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Koala6976.Band2351.NormalMerge (NormalPiece)
open scoped Classical

theorem count_of_fitsAnyBook_pid {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBook pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274800650880719608 := by
  rw [profParams_eq pid] at hok
  dsimp only at hok
  exact count_of_fitsAnyBook R lo hi noPoleBlock noPoleProd residues P hok

end
end CountPid

end Koala6976.Band2351.ProfBridge

end Merged_Band2351_ProfBridge


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-!
# Helper Classification, `HelperSlot.widen`, & Uniform Row Builders (`Band2351_Slots`)

Bridges any family `F : Family M Γ` on `[2371, 2428]` to:
1. Canonical 5-helper classification (`HelperKind`: `.unit | .aff | .nonaff`) using
   `HelperForbid.forbid_a1_k` (`seedDegree G ≤ affineCap k`) and `forbid_helper`.
2. `HelperSlot.widen`: 8-line monotonicity constructor handling ALL `killMask ∈ {1, 2}` and
   `h1p_k0_*` slots cleanly with ZERO pencil casework!
3. Uniform `buildRows_general` covering ALL 96 general profiles in one clean construction!
4. `buildRows_h1p_k0` (`h1p_k0_hvy` / `h1p_k0_dp`) and `buildRows_h1p_two`
   (`h1p_raw_hvy` / `h1p_na_hvy` / `h1p_hvy_hvy` / `h1p_dp_hvy`) for `H1'` Subcase 2!
-/

namespace Koala6976.Band2351.Slots
open B2351
noncomputable section

open Finset Polynomial
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969 Research6966 PhysicalWindow
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape evaluated_mono MarkResidues nodeL)
open K1_14_2 (toJet UsesSeed jetMarkHom eval_toJet)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open B2351.Lower6960.Far6969RescueGeometry (Model Family word contact_at_mark)
open DifferentialContact (Native)
open PrefixRows (Common)
open Koala6976.Band2351.Helper5
  (bankAt helperBank helperReserve helperU helperCutoff helper_nonzero helper_not_two
   helper_cutoff_fit helper_common_caps)
open Koala6976.Band2351.WideData (freeShape copies)
open Koala6976.Band2351.WideShrink
  (Profile HelperSlot Rows free_rows_with_contact native_mono)
open Koala6976.Band2351.HelperForbid (forbidCutoff affineCap forbid_a1_k forbid_helper naU shr_na)
open Koala6976.Band2351.HelperForbid2
  (IsHeavy IsDeep hvyU dpU shr_heavy shr_deep shr_aux1_hvy shr_aux1_dp auxBank1 auxBank1At aux1Reserve aux1Cutoff aux1_cutoff_fit)
open Koala6976.Band2351.RescueTables
  (ProfId profNaMask profHvyMask profDpMask profKillMask profIsH1p)
open Koala6976.Band2351.ProfBridge (profOf profValid)
open scoped Classical BigOperators

/-! ### 1. Helper Classification & Associated-Prime Algebra -/

/-- Exact trichotomy for helper bank `k : Fin 5` at height `h ∈ [2371, 2428]`. -/
inductive HelperKind {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) where
  | unit
      (hno : ∀ Q : Jet, ¬ Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) Q)
  | aff (G : Jet)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1) (jd1 : jetDegree G = 1)
      (sdCap : seedDegree G ≤ affineCap k)
  | nonaff (G : Jet) (phys : HelperPhysicalModel.Model Crt G)
      (com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G)
      (prime : Prime G) (slope : G.natDegree = 1)
      (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7)
      (sd1 : 1 ≤ seedDegree G) (sdLt : seedDegree G < forbidCutoff k (jetDegree G))
      (wtConst : jetDegree G * 128643 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw)

/-- Classify helper `k` unconditionally on `2371 ≤ h ≤ 2428`. -/
def classifyHelper {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5) : HelperKind Crt word k :=
  if hex : ∃ G : Jet, Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G then
    let G := Classical.choose hex
    let com : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G :=
      Classical.choose_spec hex
    have hiAll : h ≤ 33911 := hi.trans (by decide)
    have hcaps := helper_common_caps k Crt word lo hiAll com.1 com.2.2.1 com.2.1 com.2.2.2
    have hprime : Prime G := Prefix6969MiddleTransfer.prime_of_irred com.1
    let phys : HelperPhysicalModel.Model Crt G :=
      Classical.choice (HelperPhysicalModel.exists_model Crt com.1 com.2.1)
    have hraw : 0 < 131071 - h := by omega
    have hlower := HelperWeightCap.weight_lower phys com.1.ne_zero (131071 - h) hraw
    have hwtConst : jetDegree G * 128643 - 1 ≤
        RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
      rw [hcaps.1] at hlower
      have hend : 128643 ≤ 131071 - h := by omega
      have hm := Nat.mul_le_mul_left (jetDegree G) hend
      rw [Nat.mul_comm (jetDegree G) (131071 - h)] at hm
      omega
    if hjd1 : jetDegree G = 1 then
      have hw1 : 128642 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw := by
        rw [hjd1] at hwtConst; omega
      have hsdCap : seedDegree G ≤ affineCap k :=
        forbid_a1_k lo hi Crt word phys k com (by omega) hw1
      .aff G com hprime hcaps.1 hjd1 hsdCap
    else
      have hjd2 : 2 ≤ jetDegree G := by omega
      have hjd7 : jetDegree G ≤ 7 := hcaps.2.2.1
      have hsd1 : 1 ≤ seedDegree G := hcaps.2.2.2.1
      have hsdLt : seedDegree G < forbidCutoff k (jetDegree G) :=
        forbid_helper lo hi Crt word phys k com hjd2 hjd7 hwtConst
      .nonaff G phys com hprime hcaps.1 hjd2 hjd7 hsd1 hsdLt hwtConst
  else
    .unit (fun Q hQ => hex ⟨Q, hQ⟩)

def HelperKind.isNonaff {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5} :
    HelperKind Crt word k → Prop
  | .nonaff .. => True
  | _ => False

def HelperKind.CanonProp {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {word : K1.I → L} {k : Fin 5}
    (canonEx : Jet) : HelperKind Crt word k → Prop
  | .unit _ => canonEx = 1
  | .aff G .. => canonEx = G
  | .nonaff .. => Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) canonEx

theorem associated_jetAt_zero {G₁ G₂ : Jet} (h : Associated G₁ G₂) (z : K) (R : Polynomial K) :
    jetAt G₁ z R = 0 ↔ jetAt G₂ z R = 0 := by
  obtain ⟨u, rfl⟩ := h
  rw [← eval_toJet z R G₁, ← eval_toJet z R (G₁ * ↑u)]
  simp only [map_mul, mul_eq_zero]
  have hu : jetMarkHom z R (toJet (↑u : Jet)) ≠ 0 := by
    intro h0
    have h1 : jetMarkHom z R (toJet ((↑u : Jet) * ↑u⁻¹)) = 1 := by simp
    rw [map_mul, map_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  simp [hu]

theorem common_of_associated {V : Submodule K1_14.FX Jet} {G₁ G₂ : Jet}
    (h : Associated G₁ G₂) (h1 : Common V G₁) : Common V G₂ := by
  obtain ⟨u, rfl⟩ := h
  have hirr : Irreducible (G₁ * (↑u : Jet)) := by
    refine ⟨fun hu => h1.1.not_isUnit (isUnit_of_mul_isUnit_left hu), fun a b hab => ?_⟩
    have hmul : G₁ = a * (b * (↑u⁻¹ : Jet)) := by
      calc G₁ = (G₁ * ↑u) * ↑u⁻¹ := by simp
        _ = (a * b) * ↑u⁻¹ := by rw [hab]
        _ = a * (b * ↑u⁻¹) := mul_assoc _ _ _
    rcases h1.1.isUnit_or_isUnit hmul with ha | hb
    · exact Or.inl ha
    · exact Or.inr (isUnit_of_mul_isUnit_left hb)
  have hu0 : (↑u : Jet) ≠ 0 := u.ne_zero
  have hdvd21 : G₁ * (↑u : Jet) ∣ G₁ := ⟨↑u⁻¹, by simp⟩
  refine ⟨hirr, ?_, ?_, fun Q hQ => hdvd21.trans (h1.2.2.2 Q hQ)⟩
  · have hdeg := Polynomial.natDegree_mul h1.1.ne_zero hu0
    have := h1.2.1
    omega
  · obtain ⟨j, i, hij⟩ := h1.2.2.1
    by_contra hno
    have h0 : seedDegree (G₁ * (u : Jet)) = 0 :=
      Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le (G₁ * (u : Jet)) 0).2 fun j' i' => by
        by_contra hpos
        exact hno ⟨j', i', by omega⟩)
    have h0' : seedDegree G₁ = 0 := by
      have hmul := K1_14_2_2_2_1.seedDegree_mul h1.1.ne_zero hu0
      rw [h0] at hmul
      omega
    have hge := (K1_14_2_2_2_1.seedDegree_le G₁ 0).1 (le_of_eq h0') j i
    omega

theorem isRelPrime_of_not_associated {G₁ G₂ : Jet} (p1 : Prime G₁) (p2 : Prime G₂)
    (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  rw [p1.irreducible.isRelPrime_iff_not_dvd]
  intro hdvd
  obtain ⟨c, rfl⟩ := hdvd
  rcases p2.irreducible.isUnit_or_isUnit rfl with h1 | hc
  · exact p1.not_isUnit h1
  · exact hna ⟨hc.unit, rfl⟩

theorem avoids_helper_of_not_associated {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (k : Fin 5)
    (hk : HelperKind Crt word k) {G : Jet} (hprime : Prime G) (hsl : 0 < G.natDegree)
    (hus : UsesSeed G) (hjd2 : 2 ≤ jetDegree G)
    (hdiff : ∀ G' phys com p' sl' j2 j7 s1 sL wC,
      hk = .nonaff G' phys com p' sl' j2 j7 s1 sL wC → ¬ Associated G G') :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q := by
  have hiAll : h ≤ 33911 := hi.trans (by decide)
  by_contra! hall
  have hcomG : Common (evaluated Crt word (helperBank k).shape (helperCutoff k h)) G :=
    ⟨hprime.irreducible, hsl, hus, hall⟩
  cases hk with
  | unit hno => exact hno G hcomG
  | aff G' com' p' _ jd1 _ =>
    have hna : ¬ Associated G G' := by
      intro ha
      have hG1 : jetDegree G = jetDegree G' := by
        obtain ⟨u, rfl⟩ := ha
        have h1 : jetDegree G ≤ jetDegree (G * ↑u) := by
          rw [K1_14_2_2_2_1.jetDegree_mul hprime.ne_zero u.ne_zero]; omega
        have h2 : jetDegree (G * ↑u) ≤ jetDegree G := by
          have hinv : G = (G * ↑u) * ↑u⁻¹ := by simp
          conv_rhs => rw [hinv]
          rw [K1_14_2_2_2_1.jetDegree_mul (mul_ne_zero hprime.ne_zero u.ne_zero) u⁻¹.ne_zero]; omega
        omega
      omega
    exact helper_not_two k Crt word lo hiAll hprime.irreducible com'.1
      (isRelPrime_of_not_associated hprime p' hna) hsl com'.2.1 hus com'.2.2.1 hall com'.2.2.2
  | nonaff G' phys com' p' sl' j2 j7 s1 sL wC =>
    have hna := hdiff G' phys com' p' sl' j2 j7 s1 sL wC rfl
    exact helper_not_two k Crt word lo hiAll hprime.irreducible com'.1
      (isRelPrime_of_not_associated hprime p' hna) hsl com'.2.1 hus com'.2.2.1 hall com'.2.2.2

theorem exists_atMostOne_fail {α : Type*} (L : List α) (hne : L ≠ []) (P : α → Prop)
    (hpair : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → P x ∨ P y) :
    ∃ f ∈ L, ∀ x ∈ L, x ≠ f → P x := by
  by_cases hall : ∀ x ∈ L, P x
  · cases L with
    | nil => exact (hne rfl).elim
    | cons a _ => exact ⟨a, List.mem_cons_self .., fun x hx _ => hall x hx⟩
  · push_neg at hall
    obtain ⟨f, hf, hnf⟩ := hall
    refine ⟨f, hf, fun x hx hne' => ?_⟩
    rcases hpair x hx f hf hne' with hxP | hfP
    · exact hxP
    · exact (hnf hfP).elim

/-! ### 2. `HelperSlot.widen` + Uniform `buildRows_general` (ALL 96 General Profiles!) -/

/-- Widen a `HelperSlot` to a larger shape `s₂` (`B₁ ≤ B₂, J₁ ≤ J₂, U₁ ≤ U₂`) and smaller reserve
`r₂ ≤ r₁`, preserving `out.exception` identically! -/
def widenHelperSlot {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {P : Fin 21 → Jet} {s₁ s₂ : Shape} {r₁ r₂ : ℕ}
    (sl : HelperSlot F P s₁ r₁)
    (hB : s₁.B ≤ s₂.B) (hJ : s₁.J ≤ s₂.J) (hU : s₁.U ≤ s₂.U) (hr : r₂ ≤ r₁) :
    HelperSlot F P s₂ r₂ where
  V := sl.V
  out := { sl.out with
    moving_caps := fun i j k hne => by
      have ⟨hb, hj, hu⟩ := sl.out.moving_caps i j k hne
      exact ⟨hb.trans (Nat.mul_le_mul_left _ hB), hj.trans (Nat.mul_le_mul_left _ hJ),
             hu.trans (Nat.mul_le_mul_left _ hU)⟩ }
  contact := fun γ hγ H hH => native_mono (Nat.add_le_add_right hr 1) (sl.contact γ hγ H hH)

theorem slotOfRaw {u del} {M : Model u del} {Γ : Finset K} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (P : Fin 21 → Jet) (nz : ∀ i, P i ≠ 0) (pcaps : ∀ i, RowCaps (P i) (freeShape i))
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (k : Fin 5) (hk : HelperKind Crt (word M) k)
    (canonEx : Jet) (hcanon : hk.CanonProp canonEx) :
    ∃ sl : HelperSlot F P (helperBank k).shape (helperReserve k), sl.out.exception = canonEx := by
  cases hk with
  | unit hno =>
    dsimp [HelperKind.CanonProp] at hcanon; rw [hcanon]
    exact HelperSlot.ofRawUnit P nz pcaps k lo hi noPole residues hno
  | aff G com _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon; rw [hcanon]
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues com
  | nonaff _ _ _ _ _ _ _ _ _ _ =>
    dsimp [HelperKind.CanonProp] at hcanon
    exact HelperSlot.ofRawKnown P nz pcaps k lo hi noPole residues hcanon

structure SlotData {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) where
  hk : ∀ k : Fin 5, HelperKind Crt word k
  canon : Fin 5 → Jet
  hcanon : ∀ k : Fin 5, (hk k).CanonProp (canon k)
  nonaffPhys : ∀ k : Fin 5, (hk k).isNonaff →
    ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
      Prime (canon k) ∧ (canon k).natDegree = 1 ∧ 2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
      1 ≤ seedDegree (canon k) ∧
      jetDegree (canon k) * 128643 - 1 ≤ RawPhysicalDegree.weight (131071 - h) (131071 - h - 1) phys.raw

def baseSlotShape (na hv dp : ℕ) (j : Fin 5) : Shape :=
  if ((dp >>> j.val) &&& 1) == 1 then (bankAt j (dpU j)).shape
  else if ((hv >>> j.val) &&& 1) == 1 then (bankAt j (hvyU j)).shape
  else if ((na >>> j.val) &&& 1) == 1 then (bankAt j (naU j)).shape
  else (helperBank j).shape

def expectedShape (na hv dp km : ℕ) (k : Fin 5) : Shape :=
  if km == 1 && k.val == 0 then baseSlotShape na hv dp 1
  else baseSlotShape na hv dp k

theorem general_helperShape_eq (pid : ProfId) (hgen : profIsH1p pid = false) (k : Fin 5) :
    (profOf pid).helperShape k =
      expectedShape (profNaMask pid) (profHvyMask pid) (profDpMask pid) (profKillMask pid) k := by
  cases pid <;>
    first
    | (simp [profIsH1p] at hgen; done)
    | (fin_cases k <;> decide)

theorem general_km_le_one (pid : ProfId) (hgen : profIsH1p pid = false) :
    profKillMask pid = 0 ∨ profKillMask pid = 1 := by
  cases pid <;>
    first
    | (simp [profIsH1p] at hgen; done)
    | decide

/-- **UNIFORM ROW BUILDER FOR ALL 96 GENERAL PROFILES!**
Handles `km ∈ {0, 1, 2}` and all 4 shrink tiers (`raw, na, heavy, deep`) in ONE uniform theorem! -/
theorem buildRows_general {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M))
    (pid : ProfId) (hgen : profIsH1p pid = false)
    (hNa : ∀ k : Fin 5, ((profNaMask pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff)
    (hHv : ∀ k : Fin 5, ((profHvyMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsHeavy (sd.canon k))
    (hDp : ∀ k : Fin 5, ((profDpMask pid >>> k.val) &&& 1) = 1 →
      (sd.hk k).isNonaff ∧ IsDeep (sd.canon k)) :
    ∃ R : Rows (profOf pid) F Crt,
      ∀ k : Fin 5, ∃ j : Fin 5,
        ((profKillMask pid >>> j.val) &&& 1) = 0 ∧
        (R.slot k).out.exception = sd.canon j := by
  obtain ⟨P, nz, pcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have comOf (k : Fin 5) (hna : (sd.hk k).isNonaff) :
      Common (evaluated Crt (word M) (helperBank k).shape (helperCutoff k M.overhead.toNat)) (sd.canon k) := by
    have hc := sd.hcanon k
    cases h : sd.hk k <;> rw [h] at hc hna
    · exact False.elim hna
    · exact False.elim hna
    · exact hc
  let na := profNaMask pid
  let hv := profHvyMask pid
  let dp := profDpMask pid
  let km := profKillMask pid
  have mkBase : ∀ j : Fin 5,
      ∃ sl : HelperSlot F P (baseSlotShape na hv dp j) (helperReserve j),
        sl.out.exception = sd.canon j := by
    intro j
    dsimp only [baseSlotShape]
    by_cases hdp : (((dp >>> j.val) &&& 1) == 1) = true
    · rw [if_pos hdp]
      have ⟨hna, hdpG⟩ := hDp j (by simpa using hdp)
      obtain ⟨phys, _, sl1, _, _, _, _⟩ := sd.nonaffPhys j hna
      have hU : dpU j ≤ (helperBank j).shape.U := by fin_cases j <;> decide
      exact HelperSlot.ofShrunk P nz pcaps j (dpU j) hU lo hi noPole residues
        (shr_deep j lo hi Crt (word M) phys (comOf j hna) sl1 hdpG)
    · rw [if_neg hdp]
      by_cases hhv : (((hv >>> j.val) &&& 1) == 1) = true
      · rw [if_pos hhv]
        have ⟨hna, hhvG⟩ := hHv j (by simpa using hhv)
        obtain ⟨phys, _, sl1, _, _, _, _⟩ := sd.nonaffPhys j hna
        have hU : hvyU j ≤ (helperBank j).shape.U := by fin_cases j <;> decide
        exact HelperSlot.ofShrunk P nz pcaps j (hvyU j) hU lo hi noPole residues
          (shr_heavy j lo hi Crt (word M) phys (comOf j hna) sl1 hhvG)
      · rw [if_neg hhv]
        by_cases hnaB : (((na >>> j.val) &&& 1) == 1) = true
        · rw [if_pos hnaB]
          have hna := hNa j (by simpa using hnaB)
          obtain ⟨phys, _, _, jd2, _, sd1, wt⟩ := sd.nonaffPhys j hna
          have hw2 : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
              (131071 - M.overhead.toNat - 1) phys.raw := by
            have := Nat.mul_le_mul_right 128643 jd2; omega
          have hU : naU j ≤ (helperBank j).shape.U := by fin_cases j <;> decide
          exact HelperSlot.ofShrunk P nz pcaps j (naU j) hU lo hi noPole residues
            (shr_na j lo hi Crt (word M) phys (comOf j hna) jd2 hw2 sd1)
        · rw [if_neg hnaB]
          exact slotOfRaw P nz pcaps lo hi noPole residues j (sd.hk j) (sd.canon j) (sd.hcanon j)
  choose baseSl hbaseEx using mkBase
  have hkm := general_km_le_one pid hgen
  have mkSlot : ∀ k : Fin 5,
      ∃ sl : HelperSlot F P ((profOf pid).helperShape k) (helperReserve k),
        ∃ j : Fin 5, ((km >>> j.val) &&& 1) = 0 ∧ sl.out.exception = sd.canon j := by
    intro k
    rw [general_helperShape_eq pid hgen k]
    dsimp only [expectedShape]
    by_cases hk1 : (km == 1 && k.val == 0) = true
    · rw [if_pos hk1]
      have hkm1 : km = 1 := by simp at hk1; exact hk1.1
      have hr : helperReserve 0 ≤ helperReserve 1 := by decide
      have hk0 : k = 0 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hk1
        exact Fin.ext hk1.2
      subst hk0
      refine ⟨widenHelperSlot (baseSl 1) le_rfl le_rfl le_rfl hr, 1, ?_, hbaseEx 1⟩
      rw [hkm1]; decide
    · rw [if_neg hk1]
      refine ⟨baseSl k, k, ?_, hbaseEx k⟩
      rcases hkm with h0 | h1
      · dsimp only [km]; rw [h0]; fin_cases k <;> decide
      · have hk0 : k.val ≠ 0 := by intro h; simp [km, h1, h] at hk1
        dsimp only [km]; rw [h1]; fin_cases k <;> first | (exfalso; exact hk0 rfl) | decide
  choose sl hsl using mkSlot
  exact ⟨Rows.ofSlots (profOf pid) (profValid pid) P hPcon sl, hsl⟩

/-! ### 3. `H1'` Subcase 2 Row Builders (`h1p_k0_*`, `h1p_raw/na/hvy/dp_hvy`) -/

private theorem aux1_fit_at (u : ℕ) {h : ℕ} (lo : 2371 ≤ h) (hi : h ≤ 2428) :
    aux1Cutoff h + 2 * h * aux1Reserve < (auxBank1At u).shape.m * 179662 := by
  have hm : (auxBank1At u).shape.m = auxBank1.shape.m := rfl
  rw [hm]
  exact aux1_cutoff_fit lo (hi.trans (by decide))

/-- Builds `Rows (profOf .h1p_k0_hvy)` or `Rows (profOf .h1p_k0_dp)` where ALL 5 slots have
exception `G` (unconditional — requires NOTHING about `H0` or `H1`!). -/
theorem buildRows_h1p_k0_dp {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (sl1 : G.natDegree = 1)
    (comAux1 : Common (evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat)) G)
    (com2 : Common (evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat)) G)
    (com3 : Common (evaluated Crt (word M) (helperBank 3).shape (helperCutoff 3 M.overhead.toNat)) G)
    (com4 : Common (evaluated Crt (word M) (helperBank 4).shape (helperCutoff 4 M.overhead.toNat)) G)
    (hDp : IsDeep G) :
    ∃ R : Rows (profOf .h1p_k0_dp) F Crt, ∀ k : Fin 5, (R.slot k).out.exception = G := by
  obtain ⟨P, nz, pcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  obtain ⟨sl1', hsl1⟩ := HelperSlot.ofShrunkBank P nz pcaps 1 (auxBank1At 5603).shape aux1Reserve
    (aux1Cutoff M.overhead.toNat) (by decide) (aux1_fit_at 5603 lo hi) noPole residues
    (shr_aux1_dp lo hi Crt (word M) phys comAux1 sl1 hDp)
  let sl0 : HelperSlot F P ((profOf .h1p_k0_dp).helperShape 0) (helperReserve 0) :=
    widenHelperSlot sl1' le_rfl le_rfl le_rfl (by decide)
  obtain ⟨sl2, hsl2⟩ := HelperSlot.ofShrunk P nz pcaps 2 (dpU 2) (by decide) lo hi noPole residues
    (shr_deep 2 lo hi Crt (word M) phys com2 sl1 hDp)
  obtain ⟨sl3, hsl3⟩ := HelperSlot.ofShrunk P nz pcaps 3 (dpU 3) (by decide) lo hi noPole residues
    (shr_deep 3 lo hi Crt (word M) phys com3 sl1 hDp)
  obtain ⟨sl4, hsl4⟩ := HelperSlot.ofShrunk P nz pcaps 4 (dpU 4) (by decide) lo hi noPole residues
    (shr_deep 4 lo hi Crt (word M) phys com4 sl1 hDp)
  let slots : ∀ k : Fin 5, HelperSlot F P ((profOf .h1p_k0_dp).helperShape k) (helperReserve k) :=
    fun k => match k with
    | ⟨0, _⟩ => sl0
    | ⟨1, _⟩ => sl1'
    | ⟨2, _⟩ => sl2
    | ⟨3, _⟩ => sl3
    | ⟨4, _⟩ => sl4
  refine ⟨Rows.ofSlots (profOf .h1p_k0_dp) (profValid .h1p_k0_dp) P hPcon slots, ?_⟩
  intro k; fin_cases k
  · exact hsl1
  · exact hsl1
  · exact hsl2
  · exact hsl3
  · exact hsl4

/-- Builds `Rows (profOf pid)` for `pid ∈ {h1p_raw_hvy, h1p_na_hvy, h1p_hvy_hvy, h1p_dp_hvy}` where
slot 0 has exception `sd.canon 0` and slots `1..4` have exception `G`! -/
theorem buildRows_h1p_two {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (sl1 : G.natDegree = 1) (hvyG : IsHeavy G)
    (comAux1 : Common (evaluated Crt (word M) auxBank1.shape (aux1Cutoff M.overhead.toNat)) G)
    (com2 : Common (evaluated Crt (word M) (helperBank 2).shape (helperCutoff 2 M.overhead.toNat)) G)
    (com3 : Common (evaluated Crt (word M) (helperBank 3).shape (helperCutoff 3 M.overhead.toNat)) G)
    (com4 : Common (evaluated Crt (word M) (helperBank 4).shape (helperCutoff 4 M.overhead.toNat)) G)
    (tier0 : Fin 4)
    (h0_na : tier0.val ≥ 1 → (sd.hk 0).isNonaff)
    (h0_hv : tier0.val ≥ 2 → IsHeavy (sd.canon 0))
    (h0_dp : tier0.val = 3 → IsDeep (sd.canon 0)) :
    let pid : ProfId := match tier0.val with
      | 0 => .h1p_raw_hvy
      | 1 => .h1p_na_hvy
      | 2 => .h1p_hvy_hvy
      | _ => .h1p_dp_hvy
    ∃ R : Rows (profOf pid) F Crt,
      (R.slot 0).out.exception = sd.canon 0 ∧
      ∀ k : Fin 5, k ≠ 0 → (R.slot k).out.exception = G := by
  obtain ⟨P, nz, pcaps, hPcon⟩ := free_rows_with_contact F Crt lo hi noPole residues
  have com0 (hna : (sd.hk 0).isNonaff) :
      Common (evaluated Crt (word M) (helperBank 0).shape (helperCutoff 0 M.overhead.toNat)) (sd.canon 0) := by
    have hc := sd.hcanon 0
    cases h : sd.hk 0 <;> rw [h] at hc hna
    · exact False.elim hna
    · exact False.elim hna
    · exact hc
  obtain ⟨sl1', hsl1⟩ := HelperSlot.ofShrunkBank P nz pcaps 1 (auxBank1At 6501).shape aux1Reserve
    (aux1Cutoff M.overhead.toNat) (by decide) (aux1_fit_at 6501 lo hi) noPole residues
    (shr_aux1_hvy lo hi Crt (word M) phys comAux1 sl1 hvyG)
  obtain ⟨sl2, hsl2⟩ := HelperSlot.ofShrunk P nz pcaps 2 (hvyU 2) (by decide) lo hi noPole residues
    (shr_heavy 2 lo hi Crt (word M) phys com2 sl1 hvyG)
  obtain ⟨sl3, hsl3⟩ := HelperSlot.ofShrunk P nz pcaps 3 (hvyU 3) (by decide) lo hi noPole residues
    (shr_heavy 3 lo hi Crt (word M) phys com3 sl1 hvyG)
  obtain ⟨sl4, hsl4⟩ := HelperSlot.ofShrunk P nz pcaps 4 (hvyU 4) (by decide) lo hi noPole residues
    (shr_heavy 4 lo hi Crt (word M) phys com4 sl1 hvyG)
  rcases tier0 with ⟨t, ht⟩
  interval_cases t
  · obtain ⟨sl0, hsl0⟩ := slotOfRaw P nz pcaps lo hi noPole residues 0 (sd.hk 0) (sd.canon 0) (sd.hcanon 0)
    let slots : ∀ k : Fin 5, HelperSlot F P ((profOf .h1p_raw_hvy).helperShape k) (helperReserve k) :=
      fun k => match k with | ⟨0,_⟩ => sl0 | ⟨1,_⟩ => sl1' | ⟨2,_⟩ => sl2 | ⟨3,_⟩ => sl3 | ⟨4,_⟩ => sl4
    refine ⟨Rows.ofSlots (profOf .h1p_raw_hvy) (profValid .h1p_raw_hvy) P hPcon slots, hsl0, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact hsl1
    · exact hsl2
    · exact hsl3
    · exact hsl4
  · have hna := h0_na (by simp)
    obtain ⟨phys0, _, _, jd2, _, sd1, wt⟩ := sd.nonaffPhys 0 hna
    have hw2 : 257285 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat)
        (131071 - M.overhead.toNat - 1) phys0.raw := by
      have := Nat.mul_le_mul_right 128643 jd2; omega
    obtain ⟨sl0, hsl0⟩ := HelperSlot.ofShrunk P nz pcaps 0 (naU 0) (by decide) lo hi noPole residues
      (shr_na 0 lo hi Crt (word M) phys0 (com0 hna) jd2 hw2 sd1)
    let slots : ∀ k : Fin 5, HelperSlot F P ((profOf .h1p_na_hvy).helperShape k) (helperReserve k) :=
      fun k => match k with | ⟨0,_⟩ => sl0 | ⟨1,_⟩ => sl1' | ⟨2,_⟩ => sl2 | ⟨3,_⟩ => sl3 | ⟨4,_⟩ => sl4
    refine ⟨Rows.ofSlots (profOf .h1p_na_hvy) (profValid .h1p_na_hvy) P hPcon slots, hsl0, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact hsl1
    · exact hsl2
    · exact hsl3
    · exact hsl4
  · have hna := h0_na (by simp)
    obtain ⟨phys0, _, sl10, _, _, _, _⟩ := sd.nonaffPhys 0 hna
    obtain ⟨sl0, hsl0⟩ := HelperSlot.ofShrunk P nz pcaps 0 (hvyU 0) (by decide) lo hi noPole residues
      (shr_heavy 0 lo hi Crt (word M) phys0 (com0 hna) sl10 (h0_hv (by simp)))
    let slots : ∀ k : Fin 5, HelperSlot F P ((profOf .h1p_hvy_hvy).helperShape k) (helperReserve k) :=
      fun k => match k with | ⟨0,_⟩ => sl0 | ⟨1,_⟩ => sl1' | ⟨2,_⟩ => sl2 | ⟨3,_⟩ => sl3 | ⟨4,_⟩ => sl4
    refine ⟨Rows.ofSlots (profOf .h1p_hvy_hvy) (profValid .h1p_hvy_hvy) P hPcon slots, hsl0, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact hsl1
    · exact hsl2
    · exact hsl3
    · exact hsl4
  · have hna := h0_na (by simp)
    obtain ⟨phys0, _, sl10, _, _, _, _⟩ := sd.nonaffPhys 0 hna
    obtain ⟨sl0, hsl0⟩ := HelperSlot.ofShrunk P nz pcaps 0 (dpU 0) (by decide) lo hi noPole residues
      (shr_deep 0 lo hi Crt (word M) phys0 (com0 hna) sl10 (h0_dp rfl))
    let slots : ∀ k : Fin 5, HelperSlot F P ((profOf .h1p_dp_hvy).helperShape k) (helperReserve k) :=
      fun k => match k with | ⟨0,_⟩ => sl0 | ⟨1,_⟩ => sl1' | ⟨2,_⟩ => sl2 | ⟨3,_⟩ => sl3 | ⟨4,_⟩ => sl4
    refine ⟨Rows.ofSlots (profOf .h1p_dp_hvy) (profValid .h1p_dp_hvy) P hPcon slots, hsl0, fun k hk => ?_⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact hsl1
    · exact hsl2
    · exact hsl3
    · exact hsl4

end
end Koala6976.Band2351.Slots
