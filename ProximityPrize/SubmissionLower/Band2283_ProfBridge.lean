import ProximityPrize.SubmissionLower.Band2283_RescueTablesCore
import ProximityPrize.SubmissionLower.Band2283_WideProfiles0
import ProximityPrize.SubmissionLower.Band2283_WideProfiles1
import ProximityPrize.SubmissionLower.Band2283_WideProfiles2
import ProximityPrize.SubmissionLower.Band2283_WideProfiles3
import ProximityPrize.SubmissionLower.Band2283_WideProfiles4
import ProximityPrize.SubmissionLower.Band2283_WideProfiles5
import ProximityPrize.SubmissionLower.Band2283_WideProfiles6
import ProximityPrize.SubmissionLower.Band2283_WideProfiles7
import ProximityPrize.SubmissionLower.Band2283_WideProfiles8
import ProximityPrize.SubmissionLower.Band2283_WideProfiles9

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000

namespace Koala6972.Band2283.ProfBridge

open Koala6972.Band2283.WideShrink (Profile Rows)
open Koala6972.Band2283.WideProfiles
open Koala6972.Band2283.RescueTables (ProfId profParams)
open Koala6972.Band2283.RescueSpecs (fitsAnyBook count_of_fitsAnyBook)

noncomputable def profOf : ProfId → Profile
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0
  | .p_1_0_0_0_0 => WideProfiles.p_1_0_0_0_0
  | .p_1_1_0_0_0 => WideProfiles.p_1_1_0_0_0
  | .p_1_1_1_0_0 => WideProfiles.p_1_1_1_0_0
  | .p_2_0_0_0_0 => WideProfiles.p_2_0_0_0_0
  | .p_2_2_0_0_0 => WideProfiles.p_2_2_0_0_0
  | .p_2_2_2_0_0 => WideProfiles.p_2_2_2_0_0
  | .p_3_0_0_0_0 => WideProfiles.p_3_0_0_0_0
  | .p_3_1_0_0_0 => WideProfiles.p_3_1_0_0_0
  | .p_3_1_1_0_0 => WideProfiles.p_3_1_1_0_0
  | .p_3_2_0_0_0 => WideProfiles.p_3_2_0_0_0
  | .p_3_2_2_0_0 => WideProfiles.p_3_2_2_0_0
  | .p_3_3_0_0_0 => WideProfiles.p_3_3_0_0_0
  | .p_3_3_1_0_0 => WideProfiles.p_3_3_1_0_0
  | .p_3_3_2_0_0 => WideProfiles.p_3_3_2_0_0
  | .p_3_3_3_0_0 => WideProfiles.p_3_3_3_0_0
  | .p_12_12_12_0_0 => WideProfiles.p_12_12_12_0_0
  | .p_13_12_12_0_0 => WideProfiles.p_13_12_12_0_0
  | .p_13_13_13_0_0 => WideProfiles.p_13_13_13_0_0
  | .p_16_0_0_0_0 => WideProfiles.p_16_0_0_0_0
  | .p_16_16_0_0_0 => WideProfiles.p_16_16_0_0_0
  | .p_16_16_16_0_0 => WideProfiles.p_16_16_16_0_0
  | .p_17_0_0_0_0 => WideProfiles.p_17_0_0_0_0
  | .p_17_1_0_0_0 => WideProfiles.p_17_1_0_0_0
  | .p_17_1_1_0_0 => WideProfiles.p_17_1_1_0_0
  | .p_17_16_0_0_0 => WideProfiles.p_17_16_0_0_0
  | .p_17_16_16_0_0 => WideProfiles.p_17_16_16_0_0
  | .p_17_17_0_0_0 => WideProfiles.p_17_17_0_0_0
  | .p_17_17_1_0_0 => WideProfiles.p_17_17_1_0_0
  | .p_17_17_16_0_0 => WideProfiles.p_17_17_16_0_0
  | .p_17_17_17_0_0 => WideProfiles.p_17_17_17_0_0
  | .p_18_0_0_0_0 => WideProfiles.p_18_0_0_0_0
  | .p_18_2_0_0_0 => WideProfiles.p_18_2_0_0_0
  | .p_18_2_2_0_0 => WideProfiles.p_18_2_2_0_0
  | .p_18_16_0_0_0 => WideProfiles.p_18_16_0_0_0
  | .p_18_16_16_0_0 => WideProfiles.p_18_16_16_0_0
  | .p_18_18_0_0_0 => WideProfiles.p_18_18_0_0_0
  | .p_18_18_2_0_0 => WideProfiles.p_18_18_2_0_0
  | .p_18_18_16_0_0 => WideProfiles.p_18_18_16_0_0
  | .p_18_18_18_0_0 => WideProfiles.p_18_18_18_0_0
  | .p_19_0_0_0_0 => WideProfiles.p_19_0_0_0_0
  | .p_19_1_0_0_0 => WideProfiles.p_19_1_0_0_0
  | .p_19_1_1_0_0 => WideProfiles.p_19_1_1_0_0
  | .p_19_2_0_0_0 => WideProfiles.p_19_2_0_0_0
  | .p_19_2_2_0_0 => WideProfiles.p_19_2_2_0_0
  | .p_19_3_0_0_0 => WideProfiles.p_19_3_0_0_0
  | .p_19_3_1_0_0 => WideProfiles.p_19_3_1_0_0
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0
  | .p_19_3_3_0_0 => WideProfiles.p_19_3_3_0_0
  | .p_19_16_0_0_0 => WideProfiles.p_19_16_0_0_0
  | .p_19_16_16_0_0 => WideProfiles.p_19_16_16_0_0
  | .p_19_17_0_0_0 => WideProfiles.p_19_17_0_0_0
  | .p_19_17_1_0_0 => WideProfiles.p_19_17_1_0_0
  | .p_19_17_16_0_0 => WideProfiles.p_19_17_16_0_0
  | .p_19_17_17_0_0 => WideProfiles.p_19_17_17_0_0
  | .p_19_18_0_0_0 => WideProfiles.p_19_18_0_0_0
  | .p_19_18_2_0_0 => WideProfiles.p_19_18_2_0_0
  | .p_19_18_16_0_0 => WideProfiles.p_19_18_16_0_0
  | .p_19_18_18_0_0 => WideProfiles.p_19_18_18_0_0
  | .p_19_19_0_0_0 => WideProfiles.p_19_19_0_0_0
  | .p_19_19_1_0_0 => WideProfiles.p_19_19_1_0_0
  | .p_19_19_2_0_0 => WideProfiles.p_19_19_2_0_0
  | .p_19_19_3_0_0 => WideProfiles.p_19_19_3_0_0
  | .p_19_19_16_0_0 => WideProfiles.p_19_19_16_0_0
  | .p_19_19_17_0_0 => WideProfiles.p_19_19_17_0_0
  | .p_19_19_18_0_0 => WideProfiles.p_19_19_18_0_0
  | .p_19_19_19_0_0 => WideProfiles.p_19_19_19_0_0
  | .p_28_12_12_0_0 => WideProfiles.p_28_12_12_0_0
  | .p_29_12_12_0_0 => WideProfiles.p_29_12_12_0_0
  | .p_30_12_12_0_0 => WideProfiles.p_30_12_12_0_0
  | .p_31_12_12_0_0 => WideProfiles.p_31_12_12_0_0
  | .p_28_4_4_0_0 => WideProfiles.p_28_4_4_0_0
  | .p_28_28_12_0_0 => WideProfiles.p_28_28_12_0_0
  | .p_28_28_28_0_0 => WideProfiles.p_28_28_28_0_0
  | .p_29_4_4_0_0 => WideProfiles.p_29_4_4_0_0
  | .p_29_28_12_0_0 => WideProfiles.p_29_28_12_0_0
  | .p_29_28_28_0_0 => WideProfiles.p_29_28_28_0_0
  | .p_29_29_13_0_0 => WideProfiles.p_29_29_13_0_0
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0
  | .pk1_2_0_0_0 => WideProfiles.pk1_2_0_0_0
  | .pk1_2_2_0_0 => WideProfiles.pk1_2_2_0_0
  | .pk1_2_2_2_0 => WideProfiles.pk1_2_2_2_0
  | .pk1_18_0_0_0 => WideProfiles.pk1_18_0_0_0
  | .pk1_18_18_16_0 => WideProfiles.pk1_18_18_16_0
  | .pk1_18_18_18_0 => WideProfiles.pk1_18_18_18_0
  | .pk1_18_16_16_0 => WideProfiles.pk1_18_16_16_0
  | .pk1_30_0_0_0 => WideProfiles.pk1_30_0_0_0
  | .pk1_30_30_16_0 => WideProfiles.pk1_30_30_16_0
  | .pk1_30_30_30_0 => WideProfiles.pk1_30_30_30_0
  | .pk1_30_28_16_0 => WideProfiles.pk1_30_28_16_0
  | .pk1_30_28_28_0 => WideProfiles.pk1_30_28_28_0
  | .pk1_30_16_16_0 => WideProfiles.pk1_30_16_16_0
  | .pk2_29_29_0_0 => WideProfiles.pk2_29_29_0_0
  | .pk2_29_29_16_0 => WideProfiles.pk2_29_29_16_0
  | .pk2_29_29_29_0 => WideProfiles.pk2_29_29_29_0
  | .h1p_raw_hvy => WideProfiles.h1p_raw_hvy
  | .h1p_raw_dp => WideProfiles.h1p_raw_dp
  | .h1p_na_hvy => WideProfiles.h1p_na_hvy
  | .h1p_na_dp => WideProfiles.h1p_na_dp
  | .h1p_hvy_hvy => WideProfiles.h1p_hvy_hvy
  | .h1p_hvy_dp => WideProfiles.h1p_hvy_dp
  | .h1p_dp_hvy => WideProfiles.h1p_dp_hvy
  | .h1p_dp_dp => WideProfiles.h1p_dp_dp
  | .h1p_k0_hvy => WideProfiles.h1p_k0_hvy
  | .h1p_k0_dp => WideProfiles.h1p_k0_dp

theorem profValid (pid : ProfId) : (profOf pid).Valid := by
  cases pid
  · exact WideProfiles.p_0_0_0_0_0_valid
  · exact WideProfiles.p_1_0_0_0_0_valid
  · exact WideProfiles.p_1_1_0_0_0_valid
  · exact WideProfiles.p_1_1_1_0_0_valid
  · exact WideProfiles.p_2_0_0_0_0_valid
  · exact WideProfiles.p_2_2_0_0_0_valid
  · exact WideProfiles.p_2_2_2_0_0_valid
  · exact WideProfiles.p_3_0_0_0_0_valid
  · exact WideProfiles.p_3_1_0_0_0_valid
  · exact WideProfiles.p_3_1_1_0_0_valid
  · exact WideProfiles.p_3_2_0_0_0_valid
  · exact WideProfiles.p_3_2_2_0_0_valid
  · exact WideProfiles.p_3_3_0_0_0_valid
  · exact WideProfiles.p_3_3_1_0_0_valid
  · exact WideProfiles.p_3_3_2_0_0_valid
  · exact WideProfiles.p_3_3_3_0_0_valid
  · exact WideProfiles.p_12_12_12_0_0_valid
  · exact WideProfiles.p_13_12_12_0_0_valid
  · exact WideProfiles.p_13_13_13_0_0_valid
  · exact WideProfiles.p_16_0_0_0_0_valid
  · exact WideProfiles.p_16_16_0_0_0_valid
  · exact WideProfiles.p_16_16_16_0_0_valid
  · exact WideProfiles.p_17_0_0_0_0_valid
  · exact WideProfiles.p_17_1_0_0_0_valid
  · exact WideProfiles.p_17_1_1_0_0_valid
  · exact WideProfiles.p_17_16_0_0_0_valid
  · exact WideProfiles.p_17_16_16_0_0_valid
  · exact WideProfiles.p_17_17_0_0_0_valid
  · exact WideProfiles.p_17_17_1_0_0_valid
  · exact WideProfiles.p_17_17_16_0_0_valid
  · exact WideProfiles.p_17_17_17_0_0_valid
  · exact WideProfiles.p_18_0_0_0_0_valid
  · exact WideProfiles.p_18_2_0_0_0_valid
  · exact WideProfiles.p_18_2_2_0_0_valid
  · exact WideProfiles.p_18_16_0_0_0_valid
  · exact WideProfiles.p_18_16_16_0_0_valid
  · exact WideProfiles.p_18_18_0_0_0_valid
  · exact WideProfiles.p_18_18_2_0_0_valid
  · exact WideProfiles.p_18_18_16_0_0_valid
  · exact WideProfiles.p_18_18_18_0_0_valid
  · exact WideProfiles.p_19_0_0_0_0_valid
  · exact WideProfiles.p_19_1_0_0_0_valid
  · exact WideProfiles.p_19_1_1_0_0_valid
  · exact WideProfiles.p_19_2_0_0_0_valid
  · exact WideProfiles.p_19_2_2_0_0_valid
  · exact WideProfiles.p_19_3_0_0_0_valid
  · exact WideProfiles.p_19_3_1_0_0_valid
  · exact WideProfiles.p_19_3_2_0_0_valid
  · exact WideProfiles.p_19_3_3_0_0_valid
  · exact WideProfiles.p_19_16_0_0_0_valid
  · exact WideProfiles.p_19_16_16_0_0_valid
  · exact WideProfiles.p_19_17_0_0_0_valid
  · exact WideProfiles.p_19_17_1_0_0_valid
  · exact WideProfiles.p_19_17_16_0_0_valid
  · exact WideProfiles.p_19_17_17_0_0_valid
  · exact WideProfiles.p_19_18_0_0_0_valid
  · exact WideProfiles.p_19_18_2_0_0_valid
  · exact WideProfiles.p_19_18_16_0_0_valid
  · exact WideProfiles.p_19_18_18_0_0_valid
  · exact WideProfiles.p_19_19_0_0_0_valid
  · exact WideProfiles.p_19_19_1_0_0_valid
  · exact WideProfiles.p_19_19_2_0_0_valid
  · exact WideProfiles.p_19_19_3_0_0_valid
  · exact WideProfiles.p_19_19_16_0_0_valid
  · exact WideProfiles.p_19_19_17_0_0_valid
  · exact WideProfiles.p_19_19_18_0_0_valid
  · exact WideProfiles.p_19_19_19_0_0_valid
  · exact WideProfiles.p_28_12_12_0_0_valid
  · exact WideProfiles.p_29_12_12_0_0_valid
  · exact WideProfiles.p_30_12_12_0_0_valid
  · exact WideProfiles.p_31_12_12_0_0_valid
  · exact WideProfiles.p_28_4_4_0_0_valid
  · exact WideProfiles.p_28_28_12_0_0_valid
  · exact WideProfiles.p_28_28_28_0_0_valid
  · exact WideProfiles.p_29_4_4_0_0_valid
  · exact WideProfiles.p_29_28_12_0_0_valid
  · exact WideProfiles.p_29_28_28_0_0_valid
  · exact WideProfiles.p_29_29_13_0_0_valid
  · exact WideProfiles.p_29_29_29_0_0_valid
  · exact WideProfiles.p_31_31_31_0_0_valid
  · exact WideProfiles.pk1_2_0_0_0_valid
  · exact WideProfiles.pk1_2_2_0_0_valid
  · exact WideProfiles.pk1_2_2_2_0_valid
  · exact WideProfiles.pk1_18_0_0_0_valid
  · exact WideProfiles.pk1_18_18_16_0_valid
  · exact WideProfiles.pk1_18_18_18_0_valid
  · exact WideProfiles.pk1_18_16_16_0_valid
  · exact WideProfiles.pk1_30_0_0_0_valid
  · exact WideProfiles.pk1_30_30_16_0_valid
  · exact WideProfiles.pk1_30_30_30_0_valid
  · exact WideProfiles.pk1_30_28_16_0_valid
  · exact WideProfiles.pk1_30_28_28_0_valid
  · exact WideProfiles.pk1_30_16_16_0_valid
  · exact WideProfiles.pk2_29_29_0_0_valid
  · exact WideProfiles.pk2_29_29_16_0_valid
  · exact WideProfiles.pk2_29_29_29_0_valid
  · exact WideProfiles.h1p_raw_hvy_valid
  · exact WideProfiles.h1p_raw_dp_valid
  · exact WideProfiles.h1p_na_hvy_valid
  · exact WideProfiles.h1p_na_dp_valid
  · exact WideProfiles.h1p_hvy_hvy_valid
  · exact WideProfiles.h1p_hvy_dp_valid
  · exact WideProfiles.h1p_dp_hvy_valid
  · exact WideProfiles.h1p_dp_dp_valid
  · exact WideProfiles.h1p_k0_hvy_valid
  · exact WideProfiles.h1p_k0_dp_valid

theorem profParams_eq (pid : ProfId) :
    profParams pid = ((profOf pid).prefixCap, (profOf pid).degCap, (profOf pid).widCap,
      (profOf pid).retainedCredit 0, (profOf pid).retainedCredit 1 + (profOf pid).retainedCredit 2) := by
  cases pid
  · simp [profParams, profOf, WideProfiles.p_0_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_1_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_1_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_1_1_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_2_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_2_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_2_2_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_1_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_2_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_3_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_3_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_3_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_3_3_3_0_0]
  · simp [profParams, profOf, WideProfiles.p_12_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_13_13_13_0_0]
  · simp [profParams, profOf, WideProfiles.p_16_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_16_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_16_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_1_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_17_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_17_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_17_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_17_17_17_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_2_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_18_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_18_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_18_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_18_18_18_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_0_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_1_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_1_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_2_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_3_3_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_16_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_16_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_17_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_17_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_17_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_17_17_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_18_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_18_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_18_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_18_18_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_0_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_1_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_2_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_3_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_16_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_17_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_18_0_0]
  · simp [profParams, profOf, WideProfiles.p_19_19_19_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_30_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_12_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_4_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_28_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_28_28_28_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_4_4_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_28_12_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_28_28_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_29_13_0_0]
  · simp [profParams, profOf, WideProfiles.p_29_29_29_0_0]
  · simp [profParams, profOf, WideProfiles.p_31_31_31_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_2_0_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_2_2_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_2_2_2_0]
  · simp [profParams, profOf, WideProfiles.pk1_18_0_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_18_18_16_0]
  · simp [profParams, profOf, WideProfiles.pk1_18_18_18_0]
  · simp [profParams, profOf, WideProfiles.pk1_18_16_16_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_0_0_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_30_16_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_30_30_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_28_16_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_28_28_0]
  · simp [profParams, profOf, WideProfiles.pk1_30_16_16_0]
  · simp [profParams, profOf, WideProfiles.pk2_29_29_0_0]
  · simp [profParams, profOf, WideProfiles.pk2_29_29_16_0]
  · simp [profParams, profOf, WideProfiles.pk2_29_29_29_0]
  · simp [profParams, profOf, WideProfiles.h1p_raw_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_raw_dp]
  · simp [profParams, profOf, WideProfiles.h1p_na_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_na_dp]
  · simp [profParams, profOf, WideProfiles.h1p_hvy_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_hvy_dp]
  · simp [profParams, profOf, WideProfiles.h1p_dp_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_dp_dp]
  · simp [profParams, profOf, WideProfiles.h1p_k0_hvy]
  · simp [profParams, profOf, WideProfiles.h1p_k0_dp]

section CountPid
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open Far6969RescueGeometry (Model Family)
open Koala6972.Band2283.NormalMerge (NormalPiece)
open scoped Classical

theorem count_of_fitsAnyBook_pid {pid : ProfId} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt)
    (lo : 2283 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2315)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBook pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274812220161490044 := by
  rw [profParams_eq pid] at hok
  dsimp only at hok
  exact count_of_fitsAnyBook R lo hi noPoleBlock noPoleProd residues P hok

end
end CountPid

end Koala6972.Band2283.ProfBridge
