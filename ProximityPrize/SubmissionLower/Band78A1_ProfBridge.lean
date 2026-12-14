import ProximityPrize.SubmissionLower.Band78A1_RescueTablesP9
import ProximityPrize.SubmissionLower.Band78A1_WideProfiles
import ProximityPrize.SubmissionLower.Band78A1_RootBundle
import ProximityPrize.SubmissionLower.Band78A1_RootAll0
import ProximityPrize.SubmissionLower.Band78A1_RootAll1
import ProximityPrize.SubmissionLower.Band78A1_RootAll2
import ProximityPrize.SubmissionLower.Band78A1_RootAll3
import ProximityPrize.SubmissionLower.Band78A1_RootAll4
import ProximityPrize.SubmissionLower.Band78A1_RootAll5
import ProximityPrize.SubmissionLower.Band78A1_RootAll6
import ProximityPrize.SubmissionLower.Band78A1_RootAll7

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.ProfBridge
noncomputable section

open Finset Polynomial
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family)
open Koala6978.Band78.PacketS2 (Packet)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core (fitsAnyBookS2)
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.WideShrink (Profile Rows)
open Koala6978.Band78A1.WideProfiles
open Koala6978.Band78A1.RescueSpecs (booksS2 packet_split_s2 count_of_fitsAnyBookS2)
open Koala6978.Band78A1.RescueTables (ProfId profParams)
open _root_.Band78A1
open scoped Classical

def profOf : ProfId → Profile
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0
  | .p_10_10_10_0_0 => WideProfiles.p_10_10_10_0_0
  | .p_11_11_11_0_0 => WideProfiles.p_11_11_11_0_0
  | .p_14_12_12_0_0 => WideProfiles.p_14_12_12_0_0
  | .p_14_14_0_0_0 => WideProfiles.p_14_14_0_0_0
  | .p_14_14_14_0_0 => WideProfiles.p_14_14_14_0_0
  | .p_15_12_12_0_0 => WideProfiles.p_15_12_12_0_0
  | .p_15_15_0_0_0 => WideProfiles.p_15_15_0_0_0
  | .p_15_15_15_0_0 => WideProfiles.p_15_15_15_0_0
  | .p_16_16_16_0_0 => WideProfiles.p_16_16_16_0_0
  | .p_17_0_0_0_0 => WideProfiles.p_17_0_0_0_0
  | .p_19_0_0_0_0 => WideProfiles.p_19_0_0_0_0
  | .p_19_17_16_0_0 => WideProfiles.p_19_17_16_0_0
  | .p_19_18_18_0_0 => WideProfiles.p_19_18_18_0_0
  | .p_19_18_2_0_0 => WideProfiles.p_19_18_2_0_0
  | .p_19_19_0_0_0 => WideProfiles.p_19_19_0_0_0
  | .p_19_19_16_0_0 => WideProfiles.p_19_19_16_0_0
  | .p_19_19_17_0_0 => WideProfiles.p_19_19_17_0_0
  | .p_19_19_18_0_0 => WideProfiles.p_19_19_18_0_0
  | .p_19_19_19_0_0 => WideProfiles.p_19_19_19_0_0
  | .p_19_19_1_0_0 => WideProfiles.p_19_19_1_0_0
  | .p_19_19_2_0_0 => WideProfiles.p_19_19_2_0_0
  | .p_19_19_3_0_0 => WideProfiles.p_19_19_3_0_0
  | .p_19_3_0_0_0 => WideProfiles.p_19_3_0_0_0
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0
  | .p_22_20_20_0_0 => WideProfiles.p_22_20_20_0_0
  | .p_22_22_0_0_0 => WideProfiles.p_22_22_0_0_0
  | .p_22_22_22_0_0 => WideProfiles.p_22_22_22_0_0
  | .p_23_23_23_0_0 => WideProfiles.p_23_23_23_0_0
  | .p_25_25_25_0_0 => WideProfiles.p_25_25_25_0_0
  | .p_26_24_24_0_0 => WideProfiles.p_26_24_24_0_0
  | .p_26_26_0_0_0 => WideProfiles.p_26_26_0_0_0
  | .p_26_26_26_0_0 => WideProfiles.p_26_26_26_0_0
  | .p_27_27_0_0_0 => WideProfiles.p_27_27_0_0_0
  | .p_27_27_27_0_0 => WideProfiles.p_27_27_27_0_0
  | .p_28_12_12_0_0 => WideProfiles.p_28_12_12_0_0
  | .p_28_20_0_0_0 => WideProfiles.p_28_20_0_0_0
  | .p_28_20_20_0_0 => WideProfiles.p_28_20_20_0_0
  | .p_28_24_24_0_0 => WideProfiles.p_28_24_24_0_0
  | .p_28_28_12_0_0 => WideProfiles.p_28_28_12_0_0
  | .p_28_28_20_0_0 => WideProfiles.p_28_28_20_0_0
  | .p_28_28_28_0_0 => WideProfiles.p_28_28_28_0_0
  | .p_28_4_4_0_0 => WideProfiles.p_28_4_4_0_0
  | .p_29_12_12_0_0 => WideProfiles.p_29_12_12_0_0
  | .p_29_16_16_0_0 => WideProfiles.p_29_16_16_0_0
  | .p_29_20_20_0_0 => WideProfiles.p_29_20_20_0_0
  | .p_29_28_12_0_0 => WideProfiles.p_29_28_12_0_0
  | .p_29_28_28_0_0 => WideProfiles.p_29_28_28_0_0
  | .p_29_29_0_0_0 => WideProfiles.p_29_29_0_0_0
  | .p_29_29_13_0_0 => WideProfiles.p_29_29_13_0_0
  | .p_29_29_16_0_0 => WideProfiles.p_29_29_16_0_0
  | .p_29_29_24_0_0 => WideProfiles.p_29_29_24_0_0
  | .p_29_29_28_0_0 => WideProfiles.p_29_29_28_0_0
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0
  | .p_29_5_1_0_0 => WideProfiles.p_29_5_1_0_0
  | .p_30_2_2_0_0 => WideProfiles.p_30_2_2_0_0
  | .p_30_6_2_0_0 => WideProfiles.p_30_6_2_0_0
  | .p_31_12_0_0_0 => WideProfiles.p_31_12_0_0_0
  | .p_31_12_12_0_0 => WideProfiles.p_31_12_12_0_0
  | .p_31_16_16_0_0 => WideProfiles.p_31_16_16_0_0
  | .p_31_20_0_0_0 => WideProfiles.p_31_20_0_0_0
  | .p_31_20_20_0_0 => WideProfiles.p_31_20_20_0_0
  | .p_31_24_24_0_0 => WideProfiles.p_31_24_24_0_0
  | .p_31_28_0_0_0 => WideProfiles.p_31_28_0_0_0
  | .p_31_28_28_0_0 => WideProfiles.p_31_28_28_0_0
  | .p_31_2_2_0_0 => WideProfiles.p_31_2_2_0_0
  | .p_31_31_0_0_0 => WideProfiles.p_31_31_0_0_0
  | .p_31_31_16_0_0 => WideProfiles.p_31_31_16_0_0
  | .p_31_31_24_0_0 => WideProfiles.p_31_31_24_0_0
  | .p_31_31_28_0_0 => WideProfiles.p_31_31_28_0_0
  | .p_31_31_29_0_0 => WideProfiles.p_31_31_29_0_0
  | .p_31_31_30_0_0 => WideProfiles.p_31_31_30_0_0
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0
  | .p_31_3_3_0_0 => WideProfiles.p_31_3_3_0_0
  | .p_31_4_4_0_0 => WideProfiles.p_31_4_4_0_0
  | .p_31_8_8_0_0 => WideProfiles.p_31_8_8_0_0
  | .p_3_3_2_0_0 => WideProfiles.p_3_3_2_0_0
  | .p_6_6_6_0_0 => WideProfiles.p_6_6_6_0_0
  | .p_7_7_7_0_0 => WideProfiles.p_7_7_7_0_0
  | .pk1_12_0_0_0 => WideProfiles.pk1_12_0_0_0
  | .pk1_18_0_0_0 => WideProfiles.pk1_18_0_0_0
  | .pk1_18_16_16_0 => WideProfiles.pk1_18_16_16_0
  | .pk1_18_18_16_0 => WideProfiles.pk1_18_18_16_0
  | .pk1_18_18_18_0 => WideProfiles.pk1_18_18_18_0
  | .pk1_20_0_0_0 => WideProfiles.pk1_20_0_0_0
  | .pk1_20_16_16_0 => WideProfiles.pk1_20_16_16_0
  | .pk1_20_20_0_0 => WideProfiles.pk1_20_20_0_0
  | .pk1_20_20_20_0 => WideProfiles.pk1_20_20_20_0
  | .pk1_24_0_0_0 => WideProfiles.pk1_24_0_0_0
  | .pk1_24_16_16_0 => WideProfiles.pk1_24_16_16_0
  | .pk1_24_24_0_0 => WideProfiles.pk1_24_24_0_0
  | .pk1_24_24_24_0 => WideProfiles.pk1_24_24_24_0
  | .pk1_28_12_0_0 => WideProfiles.pk1_28_12_0_0
  | .pk1_28_12_12_0 => WideProfiles.pk1_28_12_12_0
  | .pk1_28_20_0_0 => WideProfiles.pk1_28_20_0_0
  | .pk1_28_20_20_0 => WideProfiles.pk1_28_20_20_0
  | .pk1_28_24_24_0 => WideProfiles.pk1_28_24_24_0
  | .pk1_28_28_0_0 => WideProfiles.pk1_28_28_0_0
  | .pk1_28_28_28_0 => WideProfiles.pk1_28_28_28_0
  | .pk1_28_4_4_0 => WideProfiles.pk1_28_4_4_0
  | .pk1_28_8_8_0 => WideProfiles.pk1_28_8_8_0
  | .pk1_2_0_0_0 => WideProfiles.pk1_2_0_0_0
  | .pk1_2_2_0_0 => WideProfiles.pk1_2_2_0_0
  | .pk1_2_2_2_0 => WideProfiles.pk1_2_2_2_0
  | .pk1_30_0_0_0 => WideProfiles.pk1_30_0_0_0
  | .pk1_30_12_0_0 => WideProfiles.pk1_30_12_0_0
  | .pk1_30_12_12_0 => WideProfiles.pk1_30_12_12_0
  | .pk1_30_16_0_0 => WideProfiles.pk1_30_16_0_0
  | .pk1_30_16_16_0 => WideProfiles.pk1_30_16_16_0
  | .pk1_30_20_0_0 => WideProfiles.pk1_30_20_0_0
  | .pk1_30_20_20_0 => WideProfiles.pk1_30_20_20_0
  | .pk1_30_24_0_0 => WideProfiles.pk1_30_24_0_0
  | .pk1_30_24_24_0 => WideProfiles.pk1_30_24_24_0
  | .pk1_30_28_0_0 => WideProfiles.pk1_30_28_0_0
  | .pk1_30_28_16_0 => WideProfiles.pk1_30_28_16_0
  | .pk1_30_28_28_0 => WideProfiles.pk1_30_28_28_0
  | .pk1_30_30_0_0 => WideProfiles.pk1_30_30_0_0
  | .pk1_30_30_16_0 => WideProfiles.pk1_30_30_16_0
  | .pk1_30_30_28_0 => WideProfiles.pk1_30_30_28_0
  | .pk1_30_30_30_0 => WideProfiles.pk1_30_30_30_0
  | .pk1_30_4_4_0 => WideProfiles.pk1_30_4_4_0
  | .pk1_30_8_8_0 => WideProfiles.pk1_30_8_8_0
  | .pk2_12_12_0_0 => WideProfiles.pk2_12_12_0_0
  | .pk2_12_4_0_0 => WideProfiles.pk2_12_4_0_0
  | .pk2_20_20_0_0 => WideProfiles.pk2_20_20_0_0
  | .pk2_20_20_20_0 => WideProfiles.pk2_20_20_20_0
  | .pk2_28_12_0_0 => WideProfiles.pk2_28_12_0_0
  | .pk2_29_29_0_0 => WideProfiles.pk2_29_29_0_0
  | .pk2_29_29_16_0 => WideProfiles.pk2_29_29_16_0
  | .pk2_29_29_29_0 => WideProfiles.pk2_29_29_29_0
  | .pk2_29_4_0_0 => WideProfiles.pk2_29_4_0_0
  | .pk2_29_5_1_0 => WideProfiles.pk2_29_5_1_0

theorem profValid : ∀ pid : ProfId, (profOf pid).Valid
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0_valid
  | .p_10_10_10_0_0 => WideProfiles.p_10_10_10_0_0_valid
  | .p_11_11_11_0_0 => WideProfiles.p_11_11_11_0_0_valid
  | .p_14_12_12_0_0 => WideProfiles.p_14_12_12_0_0_valid
  | .p_14_14_0_0_0 => WideProfiles.p_14_14_0_0_0_valid
  | .p_14_14_14_0_0 => WideProfiles.p_14_14_14_0_0_valid
  | .p_15_12_12_0_0 => WideProfiles.p_15_12_12_0_0_valid
  | .p_15_15_0_0_0 => WideProfiles.p_15_15_0_0_0_valid
  | .p_15_15_15_0_0 => WideProfiles.p_15_15_15_0_0_valid
  | .p_16_16_16_0_0 => WideProfiles.p_16_16_16_0_0_valid
  | .p_17_0_0_0_0 => WideProfiles.p_17_0_0_0_0_valid
  | .p_19_0_0_0_0 => WideProfiles.p_19_0_0_0_0_valid
  | .p_19_17_16_0_0 => WideProfiles.p_19_17_16_0_0_valid
  | .p_19_18_18_0_0 => WideProfiles.p_19_18_18_0_0_valid
  | .p_19_18_2_0_0 => WideProfiles.p_19_18_2_0_0_valid
  | .p_19_19_0_0_0 => WideProfiles.p_19_19_0_0_0_valid
  | .p_19_19_16_0_0 => WideProfiles.p_19_19_16_0_0_valid
  | .p_19_19_17_0_0 => WideProfiles.p_19_19_17_0_0_valid
  | .p_19_19_18_0_0 => WideProfiles.p_19_19_18_0_0_valid
  | .p_19_19_19_0_0 => WideProfiles.p_19_19_19_0_0_valid
  | .p_19_19_1_0_0 => WideProfiles.p_19_19_1_0_0_valid
  | .p_19_19_2_0_0 => WideProfiles.p_19_19_2_0_0_valid
  | .p_19_19_3_0_0 => WideProfiles.p_19_19_3_0_0_valid
  | .p_19_3_0_0_0 => WideProfiles.p_19_3_0_0_0_valid
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0_valid
  | .p_22_20_20_0_0 => WideProfiles.p_22_20_20_0_0_valid
  | .p_22_22_0_0_0 => WideProfiles.p_22_22_0_0_0_valid
  | .p_22_22_22_0_0 => WideProfiles.p_22_22_22_0_0_valid
  | .p_23_23_23_0_0 => WideProfiles.p_23_23_23_0_0_valid
  | .p_25_25_25_0_0 => WideProfiles.p_25_25_25_0_0_valid
  | .p_26_24_24_0_0 => WideProfiles.p_26_24_24_0_0_valid
  | .p_26_26_0_0_0 => WideProfiles.p_26_26_0_0_0_valid
  | .p_26_26_26_0_0 => WideProfiles.p_26_26_26_0_0_valid
  | .p_27_27_0_0_0 => WideProfiles.p_27_27_0_0_0_valid
  | .p_27_27_27_0_0 => WideProfiles.p_27_27_27_0_0_valid
  | .p_28_12_12_0_0 => WideProfiles.p_28_12_12_0_0_valid
  | .p_28_20_0_0_0 => WideProfiles.p_28_20_0_0_0_valid
  | .p_28_20_20_0_0 => WideProfiles.p_28_20_20_0_0_valid
  | .p_28_24_24_0_0 => WideProfiles.p_28_24_24_0_0_valid
  | .p_28_28_12_0_0 => WideProfiles.p_28_28_12_0_0_valid
  | .p_28_28_20_0_0 => WideProfiles.p_28_28_20_0_0_valid
  | .p_28_28_28_0_0 => WideProfiles.p_28_28_28_0_0_valid
  | .p_28_4_4_0_0 => WideProfiles.p_28_4_4_0_0_valid
  | .p_29_12_12_0_0 => WideProfiles.p_29_12_12_0_0_valid
  | .p_29_16_16_0_0 => WideProfiles.p_29_16_16_0_0_valid
  | .p_29_20_20_0_0 => WideProfiles.p_29_20_20_0_0_valid
  | .p_29_28_12_0_0 => WideProfiles.p_29_28_12_0_0_valid
  | .p_29_28_28_0_0 => WideProfiles.p_29_28_28_0_0_valid
  | .p_29_29_0_0_0 => WideProfiles.p_29_29_0_0_0_valid
  | .p_29_29_13_0_0 => WideProfiles.p_29_29_13_0_0_valid
  | .p_29_29_16_0_0 => WideProfiles.p_29_29_16_0_0_valid
  | .p_29_29_24_0_0 => WideProfiles.p_29_29_24_0_0_valid
  | .p_29_29_28_0_0 => WideProfiles.p_29_29_28_0_0_valid
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0_valid
  | .p_29_5_1_0_0 => WideProfiles.p_29_5_1_0_0_valid
  | .p_30_2_2_0_0 => WideProfiles.p_30_2_2_0_0_valid
  | .p_30_6_2_0_0 => WideProfiles.p_30_6_2_0_0_valid
  | .p_31_12_0_0_0 => WideProfiles.p_31_12_0_0_0_valid
  | .p_31_12_12_0_0 => WideProfiles.p_31_12_12_0_0_valid
  | .p_31_16_16_0_0 => WideProfiles.p_31_16_16_0_0_valid
  | .p_31_20_0_0_0 => WideProfiles.p_31_20_0_0_0_valid
  | .p_31_20_20_0_0 => WideProfiles.p_31_20_20_0_0_valid
  | .p_31_24_24_0_0 => WideProfiles.p_31_24_24_0_0_valid
  | .p_31_28_0_0_0 => WideProfiles.p_31_28_0_0_0_valid
  | .p_31_28_28_0_0 => WideProfiles.p_31_28_28_0_0_valid
  | .p_31_2_2_0_0 => WideProfiles.p_31_2_2_0_0_valid
  | .p_31_31_0_0_0 => WideProfiles.p_31_31_0_0_0_valid
  | .p_31_31_16_0_0 => WideProfiles.p_31_31_16_0_0_valid
  | .p_31_31_24_0_0 => WideProfiles.p_31_31_24_0_0_valid
  | .p_31_31_28_0_0 => WideProfiles.p_31_31_28_0_0_valid
  | .p_31_31_29_0_0 => WideProfiles.p_31_31_29_0_0_valid
  | .p_31_31_30_0_0 => WideProfiles.p_31_31_30_0_0_valid
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0_valid
  | .p_31_3_3_0_0 => WideProfiles.p_31_3_3_0_0_valid
  | .p_31_4_4_0_0 => WideProfiles.p_31_4_4_0_0_valid
  | .p_31_8_8_0_0 => WideProfiles.p_31_8_8_0_0_valid
  | .p_3_3_2_0_0 => WideProfiles.p_3_3_2_0_0_valid
  | .p_6_6_6_0_0 => WideProfiles.p_6_6_6_0_0_valid
  | .p_7_7_7_0_0 => WideProfiles.p_7_7_7_0_0_valid
  | .pk1_12_0_0_0 => WideProfiles.pk1_12_0_0_0_valid
  | .pk1_18_0_0_0 => WideProfiles.pk1_18_0_0_0_valid
  | .pk1_18_16_16_0 => WideProfiles.pk1_18_16_16_0_valid
  | .pk1_18_18_16_0 => WideProfiles.pk1_18_18_16_0_valid
  | .pk1_18_18_18_0 => WideProfiles.pk1_18_18_18_0_valid
  | .pk1_20_0_0_0 => WideProfiles.pk1_20_0_0_0_valid
  | .pk1_20_16_16_0 => WideProfiles.pk1_20_16_16_0_valid
  | .pk1_20_20_0_0 => WideProfiles.pk1_20_20_0_0_valid
  | .pk1_20_20_20_0 => WideProfiles.pk1_20_20_20_0_valid
  | .pk1_24_0_0_0 => WideProfiles.pk1_24_0_0_0_valid
  | .pk1_24_16_16_0 => WideProfiles.pk1_24_16_16_0_valid
  | .pk1_24_24_0_0 => WideProfiles.pk1_24_24_0_0_valid
  | .pk1_24_24_24_0 => WideProfiles.pk1_24_24_24_0_valid
  | .pk1_28_12_0_0 => WideProfiles.pk1_28_12_0_0_valid
  | .pk1_28_12_12_0 => WideProfiles.pk1_28_12_12_0_valid
  | .pk1_28_20_0_0 => WideProfiles.pk1_28_20_0_0_valid
  | .pk1_28_20_20_0 => WideProfiles.pk1_28_20_20_0_valid
  | .pk1_28_24_24_0 => WideProfiles.pk1_28_24_24_0_valid
  | .pk1_28_28_0_0 => WideProfiles.pk1_28_28_0_0_valid
  | .pk1_28_28_28_0 => WideProfiles.pk1_28_28_28_0_valid
  | .pk1_28_4_4_0 => WideProfiles.pk1_28_4_4_0_valid
  | .pk1_28_8_8_0 => WideProfiles.pk1_28_8_8_0_valid
  | .pk1_2_0_0_0 => WideProfiles.pk1_2_0_0_0_valid
  | .pk1_2_2_0_0 => WideProfiles.pk1_2_2_0_0_valid
  | .pk1_2_2_2_0 => WideProfiles.pk1_2_2_2_0_valid
  | .pk1_30_0_0_0 => WideProfiles.pk1_30_0_0_0_valid
  | .pk1_30_12_0_0 => WideProfiles.pk1_30_12_0_0_valid
  | .pk1_30_12_12_0 => WideProfiles.pk1_30_12_12_0_valid
  | .pk1_30_16_0_0 => WideProfiles.pk1_30_16_0_0_valid
  | .pk1_30_16_16_0 => WideProfiles.pk1_30_16_16_0_valid
  | .pk1_30_20_0_0 => WideProfiles.pk1_30_20_0_0_valid
  | .pk1_30_20_20_0 => WideProfiles.pk1_30_20_20_0_valid
  | .pk1_30_24_0_0 => WideProfiles.pk1_30_24_0_0_valid
  | .pk1_30_24_24_0 => WideProfiles.pk1_30_24_24_0_valid
  | .pk1_30_28_0_0 => WideProfiles.pk1_30_28_0_0_valid
  | .pk1_30_28_16_0 => WideProfiles.pk1_30_28_16_0_valid
  | .pk1_30_28_28_0 => WideProfiles.pk1_30_28_28_0_valid
  | .pk1_30_30_0_0 => WideProfiles.pk1_30_30_0_0_valid
  | .pk1_30_30_16_0 => WideProfiles.pk1_30_30_16_0_valid
  | .pk1_30_30_28_0 => WideProfiles.pk1_30_30_28_0_valid
  | .pk1_30_30_30_0 => WideProfiles.pk1_30_30_30_0_valid
  | .pk1_30_4_4_0 => WideProfiles.pk1_30_4_4_0_valid
  | .pk1_30_8_8_0 => WideProfiles.pk1_30_8_8_0_valid
  | .pk2_12_12_0_0 => WideProfiles.pk2_12_12_0_0_valid
  | .pk2_12_4_0_0 => WideProfiles.pk2_12_4_0_0_valid
  | .pk2_20_20_0_0 => WideProfiles.pk2_20_20_0_0_valid
  | .pk2_20_20_20_0 => WideProfiles.pk2_20_20_20_0_valid
  | .pk2_28_12_0_0 => WideProfiles.pk2_28_12_0_0_valid
  | .pk2_29_29_0_0 => WideProfiles.pk2_29_29_0_0_valid
  | .pk2_29_29_16_0 => WideProfiles.pk2_29_29_16_0_valid
  | .pk2_29_29_29_0 => WideProfiles.pk2_29_29_29_0_valid
  | .pk2_29_4_0_0 => WideProfiles.pk2_29_4_0_0_valid
  | .pk2_29_5_1_0 => WideProfiles.pk2_29_5_1_0_valid

theorem split_cert (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (hi : M.overhead.toNat ≤ 2448)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    let (pc, dc, wc, oC, sC) := profParams pid
    Nonempty (Packet F Crt terminalShape (pc + feeP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)) := by
  cases pid
  · exact packet_split_s2 R hi noPole residues C18.p_0_0_0_0_0_cert C18.p_0_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_10_10_10_0_0_cert C18.p_10_10_10_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_11_11_11_0_0_cert C18.p_11_11_11_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_14_12_12_0_0_cert C18.p_14_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_14_14_0_0_0_cert C18.p_14_14_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_14_14_14_0_0_cert C18.p_14_14_14_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_15_12_12_0_0_cert C18.p_15_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_15_15_0_0_0_cert C18.p_15_15_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_15_15_15_0_0_cert C18.p_15_15_15_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_16_16_16_0_0_cert C18.p_16_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_17_0_0_0_0_cert C18.p_17_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_0_0_0_0_cert C18.p_19_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_17_16_0_0_cert C18.p_19_17_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_18_18_0_0_cert C18.p_19_18_18_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_18_2_0_0_cert C18.p_19_18_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_0_0_0_cert C18.p_19_19_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_16_0_0_cert C18.p_19_19_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_17_0_0_cert C18.p_19_19_17_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_18_0_0_cert C18.p_19_19_18_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_19_0_0_cert C18.p_19_19_19_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_1_0_0_cert C18.p_19_19_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_2_0_0_cert C18.p_19_19_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_19_3_0_0_cert C18.p_19_19_3_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_3_0_0_0_cert C18.p_19_3_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_19_3_2_0_0_cert C18.p_19_3_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_22_20_20_0_0_cert C18.p_22_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_22_22_0_0_0_cert C18.p_22_22_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_22_22_22_0_0_cert C18.p_22_22_22_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_23_23_23_0_0_cert C18.p_23_23_23_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_25_25_25_0_0_cert C18.p_25_25_25_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_26_24_24_0_0_cert C18.p_26_24_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_26_26_0_0_0_cert C18.p_26_26_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_26_26_26_0_0_cert C18.p_26_26_26_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_27_27_0_0_0_cert C18.p_27_27_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_27_27_27_0_0_cert C18.p_27_27_27_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_12_12_0_0_cert C18.p_28_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_20_0_0_0_cert C18.p_28_20_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_20_20_0_0_cert C18.p_28_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_24_24_0_0_cert C18.p_28_24_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_28_12_0_0_cert C18.p_28_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_28_20_0_0_cert C18.p_28_28_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_28_28_0_0_cert C18.p_28_28_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_28_4_4_0_0_cert C18.p_28_4_4_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_12_12_0_0_cert C18.p_29_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_16_16_0_0_cert C18.p_29_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_20_20_0_0_cert C18.p_29_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_28_12_0_0_cert C18.p_29_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_28_28_0_0_cert C18.p_29_28_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_0_0_0_cert C18.p_29_29_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_13_0_0_cert C18.p_29_29_13_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_16_0_0_cert C18.p_29_29_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_24_0_0_cert C18.p_29_29_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_28_0_0_cert C18.p_29_29_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_29_29_0_0_cert C18.p_29_29_29_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_29_5_1_0_0_cert C18.p_29_5_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_30_2_2_0_0_cert C18.p_30_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_30_6_2_0_0_cert C18.p_30_6_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_12_0_0_0_cert C18.p_31_12_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_12_12_0_0_cert C18.p_31_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_16_16_0_0_cert C18.p_31_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_20_0_0_0_cert C18.p_31_20_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_20_20_0_0_cert C18.p_31_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_24_24_0_0_cert C18.p_31_24_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_28_0_0_0_cert C18.p_31_28_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_28_28_0_0_cert C18.p_31_28_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_2_2_0_0_cert C18.p_31_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_0_0_0_cert C18.p_31_31_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_16_0_0_cert C18.p_31_31_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_24_0_0_cert C18.p_31_31_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_28_0_0_cert C18.p_31_31_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_29_0_0_cert C18.p_31_31_29_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_30_0_0_cert C18.p_31_31_30_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_31_31_0_0_cert C18.p_31_31_31_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_3_3_0_0_cert C18.p_31_3_3_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_4_4_0_0_cert C18.p_31_4_4_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_31_8_8_0_0_cert C18.p_31_8_8_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_3_3_2_0_0_cert C18.p_3_3_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_6_6_6_0_0_cert C18.p_6_6_6_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.p_7_7_7_0_0_cert C18.p_7_7_7_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_12_0_0_0_cert C18.pk1_12_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_18_0_0_0_cert C18.pk1_18_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_18_16_16_0_cert C18.pk1_18_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_18_18_16_0_cert C18.pk1_18_18_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_18_18_18_0_cert C18.pk1_18_18_18_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_20_0_0_0_cert C18.pk1_20_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_20_16_16_0_cert C18.pk1_20_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_20_20_0_0_cert C18.pk1_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_20_20_20_0_cert C18.pk1_20_20_20_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_24_0_0_0_cert C18.pk1_24_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_24_16_16_0_cert C18.pk1_24_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_24_24_0_0_cert C18.pk1_24_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_24_24_24_0_cert C18.pk1_24_24_24_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_12_0_0_cert C18.pk1_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_12_12_0_cert C18.pk1_28_12_12_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_20_0_0_cert C18.pk1_28_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_20_20_0_cert C18.pk1_28_20_20_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_24_24_0_cert C18.pk1_28_24_24_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_28_0_0_cert C18.pk1_28_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_28_28_0_cert C18.pk1_28_28_28_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_4_4_0_cert C18.pk1_28_4_4_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_28_8_8_0_cert C18.pk1_28_8_8_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_2_0_0_0_cert C18.pk1_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_2_2_0_0_cert C18.pk1_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_2_2_2_0_cert C18.pk1_2_2_2_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_0_0_0_cert C18.pk1_30_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_12_0_0_cert C18.pk1_30_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_12_12_0_cert C18.pk1_30_12_12_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_16_0_0_cert C18.pk1_30_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_16_16_0_cert C18.pk1_30_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_20_0_0_cert C18.pk1_30_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_20_20_0_cert C18.pk1_30_20_20_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_24_0_0_cert C18.pk1_30_24_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_24_24_0_cert C18.pk1_30_24_24_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_28_0_0_cert C18.pk1_30_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_28_16_0_cert C18.pk1_30_28_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_28_28_0_cert C18.pk1_30_28_28_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_30_0_0_cert C18.pk1_30_30_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_30_16_0_cert C18.pk1_30_30_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_30_28_0_cert C18.pk1_30_30_28_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_30_30_0_cert C18.pk1_30_30_30_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_4_4_0_cert C18.pk1_30_4_4_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk1_30_8_8_0_cert C18.pk1_30_8_8_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_12_12_0_0_cert C18.pk2_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_12_4_0_0_cert C18.pk2_12_4_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_20_20_0_0_cert C18.pk2_20_20_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_20_20_20_0_cert C18.pk2_20_20_20_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_28_12_0_0_cert C18.pk2_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_29_29_0_0_cert C18.pk2_29_29_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_29_29_16_0_cert C18.pk2_29_29_16_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_29_29_29_0_cert C18.pk2_29_29_29_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_29_4_0_0_cert C18.pk2_29_4_0_0_fee P
  · exact packet_split_s2 R hi noPole residues C18.pk2_29_5_1_0_cert C18.pk2_29_5_1_0_fee P

theorem count_of_fitsAnyBookS2_pid (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (lo : 2345 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2448)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hfit : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBookS2 booksS2 pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274800565113948169 :=
  count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues (split_cert pid R hi noPoleBlock residues P) hfit

end
end Koala6978.Band78A1.ProfBridge
