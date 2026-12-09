import ProximityPrize.SubmissionLower.Band2351_RescueTablesCore
import ProximityPrize.SubmissionLower.Band2351_RescueSpecs
import ProximityPrize.SubmissionLower.Band2351_WideProfiles0
import ProximityPrize.SubmissionLower.Band2351_WideProfiles1
import ProximityPrize.SubmissionLower.Band2351_WideProfiles2
import ProximityPrize.SubmissionLower.Band2351_WideProfiles3
import ProximityPrize.SubmissionLower.Band2351_WideProfiles4
import ProximityPrize.SubmissionLower.Band2351_WideProfiles5
import ProximityPrize.SubmissionLower.Band2351_WideProfiles6
import ProximityPrize.SubmissionLower.Band2351_WideProfiles7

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
    (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2370)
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
