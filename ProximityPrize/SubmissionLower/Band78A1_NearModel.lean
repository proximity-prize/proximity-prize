import ProximityPrize.SubmissionLower.Bridge136
import ProximityPrize.SubmissionLower.Boost88Apply
import ProximityPrize.SubmissionLower.After86
import ProximityPrize.SubmissionLower.Affine81
import ProximityPrize.SubmissionLower.Mid80_Replay0
import ProximityPrize.SubmissionLower.Mid80_Replay8
import ProximityPrize.SubmissionLower.Mid80_Replay6
import ProximityPrize.SubmissionLower.Mid80_Replay3
import ProximityPrize.SubmissionLower.Band78A1_Replay80_10
import ProximityPrize.SubmissionLower.Band78A1_Slots
import ProximityPrize.SubmissionLower.Band78A1_PieceBridge

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 26000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.NearModel
noncomputable section

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word)
open Koala6978.Band78.RescueCore (NormalPiece)
open Koala6978.Band78.CaseI2Core
open Koala6978.Band78A1.WideData (terminalShape)
open Koala6978.Band78A1.Affine81 (affineFeeOf affine_roots_k)
open Koala6978.Band78A1.Helper5 (helperBank helperCutoff helperSub)
open Koala6978.Band78A1.HelperForbid (forbidCutoff IsHeavy IsDeep)
open Koala6978.Band78A1.PairBanks (PairEdge5 PairEdge5D avoiding_W90 avoiding_D90 bankW90 bankD90 resWDeep resDDeep)
open Koala6978.Band78A1.CaseI2Data (allPartitions fastLight fastHeavy fastProfs slotsMaskOf nonaffMask partCur checkPartCerts)
open Koala6978.Band78A1.RescueTables
open Koala6978.Band78A1.ProfBridge (profOf count_of_fitsAnyBookS2_pid)
open Koala6978.Band78A1.Slots (HelperKind classifyHelper hkEx SlotData associated_jetAt_zero common_of_associated buildRows_general)
open Koala6978.Band78A1.PieceBridge
open Koala6978.Band78A1.LowWeight (lwSeed lwThresh lwFee)
open scoped Classical BigOperators

-- 1. Canonical RGS partition + allPartitions completeness
def isRGS (r0 r1 r2 r3 r4 : Fin 6) : Bool :=
  Nat.ble r0.val 1 &&
  Nat.ble r1.val (r0.val + 1) &&
  Nat.ble r2.val (max r0.val r1.val + 1) &&
  Nat.ble r3.val (max r0.val (max r1.val r2.val) + 1) &&
  Nat.ble r4.val (max r0.val (max r1.val (max r2.val r3.val)) + 1)

def rgsCount (r0 r1 r2 r3 r4 : Fin 6) : ℕ :=
  max r0.val (max r1.val (max r2.val (max r3.val r4.val)))

def classMaskOf (r : Fin 5 → Fin 6) (c : ℕ) : ℕ :=
  (if (r 0).val == c then 1 else 0) +
  (if (r 1).val == c then 2 else 0) +
  (if (r 2).val == c then 4 else 0) +
  (if (r 3).val == c then 8 else 0) +
  (if (r 4).val == c then 16 else 0)

def rgsPart (r0 r1 r2 r3 r4 : Fin 6) : List ℕ :=
  let r : Fin 5 → Fin 6 := fun k => match k.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
  (List.range (rgsCount r0 r1 r2 r3 r4)).map (fun i => classMaskOf r (i + 1))

private theorem rgs_all_in_allPartitions :
    (List.finRange 6).all (fun r0 =>
      (List.finRange 6).all (fun r1 =>
        (List.finRange 6).all (fun r2 =>
          (List.finRange 6).all (fun r3 =>
            (List.finRange 6).all (fun r4 =>
              if isRGS r0 r1 r2 r3 r4 && Nat.ble 2 (rgsCount r0 r1 r2 r3 r4) then
                allPartitions.contains (rgsPart r0 r1 r2 r3 r4)
              else true))))) = true := by decide +kernel

theorem rgs_mem_allPartitions (r0 r1 r2 r3 r4 : Fin 6) (h : isRGS r0 r1 r2 r3 r4 = true)
    (hm : 2 ≤ rgsCount r0 r1 r2 r3 r4) : rgsPart r0 r1 r2 r3 r4 ∈ allPartitions := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp rgs_all_in_allPartitions r0 (List.mem_finRange _)) r1 (List.mem_finRange _)) r2 (List.mem_finRange _)) r3 (List.mem_finRange _)) r4 (List.mem_finRange _)
  have hc : (isRGS r0 r1 r2 r3 r4 && Nat.ble 2 (rgsCount r0 r1 r2 r3 r4)) = true := by
    simp [h, Nat.ble_eq, hm]
  rw [if_pos hc] at h1
  exact List.elem_iff.mp h1

private theorem allPartitions_sm_bounds :
    allPartitions.all (fun p => p.all (fun sm => Nat.ble 1 sm && Nat.ble sm 30)) = true := by decide +kernel

-- O(N) term-mode Case I-2 certificate dispatcher over all 171 partitions (zero rcases overhead!)
private theorem forall_cons {α : Type*} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hl x)

private theorem part_cert_ok_all : ∀ part ∈ allPartitions, ∃ entries, checkPartCerts part entries = true :=
  forall_cons ⟨CaseI2Certs0.certList_0, CaseI2Certs0.part_0_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_1, CaseI2Certs0.part_1_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_2, CaseI2Certs0.part_2_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_3, CaseI2Certs0.part_3_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_4, CaseI2Certs0.part_4_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_5, CaseI2Certs0.part_5_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_6, CaseI2Certs0.part_6_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_7, CaseI2Certs0.part_7_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_8, CaseI2Certs0.part_8_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_9, CaseI2Certs0.part_9_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_10, CaseI2Certs0.part_10_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_11, CaseI2Certs0.part_11_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_12, CaseI2Certs0.part_12_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_13, CaseI2Certs0.part_13_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_14, CaseI2Certs0.part_14_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_15, CaseI2Certs0.part_15_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_16, CaseI2Certs0.part_16_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_17, CaseI2Certs0.part_17_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_18, CaseI2Certs0.part_18_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_19, CaseI2Certs0.part_19_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_20, CaseI2Certs0.part_20_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_21, CaseI2Certs0.part_21_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_22, CaseI2Certs0.part_22_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_23, CaseI2Certs0.part_23_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_24, CaseI2Certs0.part_24_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_25, CaseI2Certs0.part_25_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_26, CaseI2Certs0.part_26_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_27, CaseI2Certs0.part_27_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_28, CaseI2Certs0.part_28_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_29, CaseI2Certs0.part_29_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_30, CaseI2Certs0.part_30_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_31, CaseI2Certs0.part_31_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_32, CaseI2Certs0.part_32_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_33, CaseI2Certs0.part_33_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_34, CaseI2Certs0.part_34_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_35, CaseI2Certs0.part_35_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_36, CaseI2Certs0.part_36_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_37, CaseI2Certs0.part_37_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_38, CaseI2Certs0.part_38_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_39, CaseI2Certs0.part_39_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_40, CaseI2Certs0.part_40_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_41, CaseI2Certs0.part_41_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_42, CaseI2Certs0.part_42_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_43, CaseI2Certs0.part_43_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_44, CaseI2Certs0.part_44_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_45, CaseI2Certs0.part_45_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_46, CaseI2Certs0.part_46_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_47, CaseI2Certs0.part_47_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_48, CaseI2Certs0.part_48_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_49, CaseI2Certs0.part_49_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_50, CaseI2Certs0.part_50_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_51, CaseI2Certs0.part_51_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_52, CaseI2Certs0.part_52_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_53, CaseI2Certs0.part_53_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_54, CaseI2Certs0.part_54_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_55, CaseI2Certs0.part_55_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_56, CaseI2Certs0.part_56_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_57, CaseI2Certs0.part_57_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_58, CaseI2Certs0.part_58_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_59, CaseI2Certs0.part_59_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_60, CaseI2Certs0.part_60_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_61, CaseI2Certs0.part_61_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_62, CaseI2Certs0.part_62_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_63, CaseI2Certs0.part_63_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_64, CaseI2Certs0.part_64_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_65, CaseI2Certs0.part_65_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_66, CaseI2Certs0.part_66_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_67, CaseI2Certs0.part_67_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_68, CaseI2Certs0.part_68_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_69, CaseI2Certs0.part_69_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_70, CaseI2Certs0.part_70_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_71, CaseI2Certs0.part_71_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_72, CaseI2Certs0.part_72_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_73, CaseI2Certs0.part_73_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_74, CaseI2Certs0.part_74_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_75, CaseI2Certs0.part_75_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_76, CaseI2Certs0.part_76_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_77, CaseI2Certs0.part_77_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_78, CaseI2Certs0.part_78_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_79, CaseI2Certs0.part_79_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_80, CaseI2Certs0.part_80_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_81, CaseI2Certs0.part_81_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_82, CaseI2Certs0.part_82_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_83, CaseI2Certs0.part_83_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_84, CaseI2Certs0.part_84_ok⟩ (
  forall_cons ⟨CaseI2Certs0.certList_85, CaseI2Certs0.part_85_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_86, CaseI2Certs1.part_86_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_87, CaseI2Certs1.part_87_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_88, CaseI2Certs1.part_88_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_89, CaseI2Certs1.part_89_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_90, CaseI2Certs1.part_90_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_91, CaseI2Certs1.part_91_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_92, CaseI2Certs1.part_92_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_93, CaseI2Certs1.part_93_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_94, CaseI2Certs1.part_94_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_95, CaseI2Certs1.part_95_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_96, CaseI2Certs1.part_96_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_97, CaseI2Certs1.part_97_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_98, CaseI2Certs1.part_98_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_99, CaseI2Certs1.part_99_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_100, CaseI2Certs1.part_100_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_101, CaseI2Certs1.part_101_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_102, CaseI2Certs1.part_102_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_103, CaseI2Certs1.part_103_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_104, CaseI2Certs1.part_104_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_105, CaseI2Certs1.part_105_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_106, CaseI2Certs1.part_106_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_107, CaseI2Certs1.part_107_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_108, CaseI2Certs1.part_108_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_109, CaseI2Certs1.part_109_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_110, CaseI2Certs1.part_110_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_111, CaseI2Certs1.part_111_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_112, CaseI2Certs1.part_112_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_113, CaseI2Certs1.part_113_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_114, CaseI2Certs1.part_114_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_115, CaseI2Certs1.part_115_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_116, CaseI2Certs1.part_116_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_117, CaseI2Certs1.part_117_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_118, CaseI2Certs1.part_118_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_119, CaseI2Certs1.part_119_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_120, CaseI2Certs1.part_120_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_121, CaseI2Certs1.part_121_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_122, CaseI2Certs1.part_122_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_123, CaseI2Certs1.part_123_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_124, CaseI2Certs1.part_124_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_125, CaseI2Certs1.part_125_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_126, CaseI2Certs1.part_126_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_127, CaseI2Certs1.part_127_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_128, CaseI2Certs1.part_128_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_129, CaseI2Certs1.part_129_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_130, CaseI2Certs1.part_130_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_131, CaseI2Certs1.part_131_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_132, CaseI2Certs1.part_132_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_133, CaseI2Certs1.part_133_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_134, CaseI2Certs1.part_134_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_135, CaseI2Certs1.part_135_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_136, CaseI2Certs1.part_136_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_137, CaseI2Certs1.part_137_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_138, CaseI2Certs1.part_138_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_139, CaseI2Certs1.part_139_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_140, CaseI2Certs1.part_140_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_141, CaseI2Certs1.part_141_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_142, CaseI2Certs1.part_142_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_143, CaseI2Certs1.part_143_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_144, CaseI2Certs1.part_144_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_145, CaseI2Certs1.part_145_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_146, CaseI2Certs1.part_146_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_147, CaseI2Certs1.part_147_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_148, CaseI2Certs1.part_148_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_149, CaseI2Certs1.part_149_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_150, CaseI2Certs1.part_150_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_151, CaseI2Certs1.part_151_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_152, CaseI2Certs1.part_152_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_153, CaseI2Certs1.part_153_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_154, CaseI2Certs1.part_154_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_155, CaseI2Certs1.part_155_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_156, CaseI2Certs1.part_156_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_157, CaseI2Certs1.part_157_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_158, CaseI2Certs1.part_158_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_159, CaseI2Certs1.part_159_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_160, CaseI2Certs1.part_160_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_161, CaseI2Certs1.part_161_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_162, CaseI2Certs1.part_162_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_163, CaseI2Certs1.part_163_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_164, CaseI2Certs1.part_164_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_165, CaseI2Certs1.part_165_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_166, CaseI2Certs1.part_166_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_167, CaseI2Certs1.part_167_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_168, CaseI2Certs1.part_168_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_169, CaseI2Certs1.part_169_ok⟩ (
  forall_cons ⟨CaseI2Certs1.certList_170, CaseI2Certs1.part_170_ok⟩ (
  fun _ h => (List.not_mem_nil h).elim)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem part_cert_ok (part : List ℕ) (hmem : part ∈ allPartitions) :
    ∃ entries, checkPartCerts part entries = true :=
  part_cert_ok_all part hmem

private theorem mkRGS5 (na : Fin 5 → Prop) (eqv : Fin 5 → Fin 5 → Prop)
    (hrefl : ∀ i, eqv i i) (hsym : ∀ i j, eqv i j → eqv j i)
    (htrans : ∀ i j k, eqv i j → eqv j k → eqv i k) :
    ∃ r : Fin 5 → Fin 6,
      isRGS (r 0) (r 1) (r 2) (r 3) (r 4) = true ∧
      (∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k) ∧
      (∀ k₁ k₂ : Fin 5, na k₁ → na k₂ → (r k₁ = r k₂ ↔ eqv k₁ k₂)) := by
  let r0 : Fin 6 := if na 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hr0_le : r0.val ≤ 1 := by dsimp [r0]; split_ifs <;> simp
  let r1 : Fin 6 := if ¬ na 1 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 1 then r0 else ⟨r0.val + 1, by omega⟩
  have hr1_le : r1.val ≤ 2 := by dsimp [r1]; split_ifs <;> (try simp) <;> omega
  let m1 : ℕ := max r0.val r1.val
  have hm1_le : m1 ≤ 2 := by dsimp [m1]; omega
  let r2 : Fin 6 := if ¬ na 2 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 2 then r0 else if na 1 ∧ eqv 1 2 then r1 else ⟨m1 + 1, by omega⟩
  have hr2_le : r2.val ≤ 3 := by dsimp [r2]; split_ifs <;> (try simp) <;> omega
  let m2 : ℕ := max r0.val (max r1.val r2.val)
  have hm2_le : m2 ≤ 3 := by dsimp [m2]; omega
  let r3 : Fin 6 := if ¬ na 3 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 3 then r0 else if na 1 ∧ eqv 1 3 then r1 else if na 2 ∧ eqv 2 3 then r2 else ⟨m2 + 1, by omega⟩
  have hr3_le : r3.val ≤ 4 := by dsimp [r3]; split_ifs <;> (try simp) <;> omega
  let m3 : ℕ := max r0.val (max r1.val (max r2.val r3.val))
  have hm3_le : m3 ≤ 4 := by dsimp [m3]; omega
  let r4 : Fin 6 := if ¬ na 4 then ⟨0, by decide⟩ else if na 0 ∧ eqv 0 4 then r0 else if na 1 ∧ eqv 1 4 then r1 else if na 2 ∧ eqv 2 4 then r2 else if na 3 ∧ eqv 3 4 then r3 else ⟨m3 + 1, by omega⟩
  let r : Fin 5 → Fin 6 := fun k => match k.val with | 0 => r0 | 1 => r1 | 2 => r2 | 3 => r3 | _ => r4
  have hrgs : isRGS r0 r1 r2 r3 r4 = true := by
    unfold isRGS; simp only [Bool.and_eq_true, Nat.ble_eq]
    have h1 : r1.val ≤ r0.val + 1 := by dsimp [r1]; split_ifs <;> simp
    have h2 : r2.val ≤ max r0.val r1.val + 1 := by dsimp [r2, m1]; split_ifs <;> (try simp) <;> omega
    have h3 : r3.val ≤ max r0.val (max r1.val r2.val) + 1 := by dsimp [r3, m2]; split_ifs <;> (try simp) <;> omega
    have h4 : r4.val ≤ max r0.val (max r1.val (max r2.val r3.val)) + 1 := by dsimp [r4, m3]; split_ifs <;> (try simp) <;> omega
    exact ⟨⟨⟨⟨hr0_le, h1⟩, h2⟩, h3⟩, h4⟩
  have h0_pos : na 0 → 1 ≤ r0.val := fun h => by simp [r0, h]
  have h1_pos : na 1 → 1 ≤ r1.val := fun h => by
    dsimp [r1]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 1
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; exact Nat.succ_pos _
  have h2_pos : na 2 → 1 ≤ r2.val := fun h => by
    dsimp [r2]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 2
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 2
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; exact Nat.succ_pos _
  have h3_pos : na 3 → 1 ≤ r3.val := fun h => by
    dsimp [r3]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 3
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 3
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; by_cases h4 : na 2 ∧ eqv 2 3
        · rw [ite_eq_left h4]; exact h2_pos h4.1
        · rw [ite_eq_right h4]; exact Nat.succ_pos _
  have h4_pos : na 4 → 1 ≤ r4.val := fun h => by
    dsimp [r4]; rw [ite_eq_right (not_not.mpr h)]
    by_cases h2 : na 0 ∧ eqv 0 4
    · rw [ite_eq_left h2]; exact h0_pos h2.1
    · rw [ite_eq_right h2]; by_cases h3 : na 1 ∧ eqv 1 4
      · rw [ite_eq_left h3]; exact h1_pos h3.1
      · rw [ite_eq_right h3]; by_cases h4 : na 2 ∧ eqv 2 4
        · rw [ite_eq_left h4]; exact h2_pos h4.1
        · rw [ite_eq_right h4]; by_cases h5 : na 3 ∧ eqv 3 4
          · rw [ite_eq_left h5]; exact h3_pos h5.1
          · rw [ite_eq_right h5]; exact Nat.succ_pos _
  have hr0 : ∀ k : Fin 5, (r k).val = 0 ↔ ¬ na k := by
    intro k; fin_cases k
    · refine ⟨fun hz hna => by have := h0_pos hna; change r0.val = 0 at hz; omega, fun hna => by change r0.val = 0; simp [r0, show ¬ na 0 from hna]⟩
    · refine ⟨fun hz hna => by have := h1_pos hna; change r1.val = 0 at hz; omega, fun hna => by change r1.val = 0; simp [r1, show ¬ na 1 from hna]⟩
    · refine ⟨fun hz hna => by have := h2_pos hna; change r2.val = 0 at hz; omega, fun hna => by change r2.val = 0; simp [r2, show ¬ na 2 from hna]⟩
    · refine ⟨fun hz hna => by have := h3_pos hna; change r3.val = 0 at hz; omega, fun hna => by change r3.val = 0; simp [r3, show ¬ na 3 from hna]⟩
    · refine ⟨fun hz hna => by have := h4_pos hna; change r4.val = 0 at hz; omega, fun hna => by change r4.val = 0; simp [r4, show ¬ na 4 from hna]⟩
  have h01 : na 0 → na 1 → (r0 = r1 ↔ eqv 0 1) := by
    intro h0 h1; dsimp [r1]; rw [ite_eq_right (not_not.mpr h1)]; split_ifs with ha
    · exact ⟨fun _ => ha.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this, fun has => (ha ⟨h0, has⟩).elim⟩
  have h02 : na 0 → na 2 → (r0 = r2 ↔ eqv 0 2) := by
    intro h0 h2; dsimp [r2]; rw [ite_eq_right (not_not.mpr h2)]; split_ifs with ha0 ha1
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 2 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m1] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h12 : na 1 → na 2 → (r1 = r2 ↔ eqv 1 2) := by
    intro h1 h2; dsimp [r2]; rw [ite_eq_right (not_not.mpr h2)]; split_ifs with ha0 ha1
    · exact ⟨fun heq => htrans 1 0 2 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 2 1 ha0.2 (hsym 1 2 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m1] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h03 : na 0 → na 3 → (r0 = r3 ↔ eqv 0 3) := by
    intro h0 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 3 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 2 3 ((h02 h0 ha2.1).mp heq) ha2.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h13 : na 1 → na 3 → (r1 = r3 ↔ eqv 1 3) := by
    intro h1 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun heq => htrans 1 0 3 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 3 1 ha0.2 (hsym 1 3 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 3 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h23 : na 2 → na 3 → (r2 = r3 ↔ eqv 2 3) := by
    intro h2 h3; dsimp [r3]; rw [ite_eq_right (not_not.mpr h3)]; split_ifs with ha0 ha1 ha2
    · exact ⟨fun heq => htrans 2 0 3 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2, fun has => ((h02 ha0.1 h2).mpr (htrans 0 3 2 ha0.2 (hsym 2 3 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 3 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2, fun has => ((h12 ha1.1 h2).mpr (htrans 1 3 2 ha1.2 (hsym 2 3 has))).symm⟩
    · exact ⟨fun _ => ha2.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m2] at this; omega, fun has => (ha2 ⟨h2, has⟩).elim⟩
  have h04 : na 0 → na 4 → (r0 = r4 ↔ eqv 0 4) := by
    intro h0 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun _ => ha0.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 0 1 4 ((h01 h0 ha1.1).mp heq) ha1.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 2 4 ((h02 h0 ha2.1).mp heq) ha2.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => htrans 0 3 4 ((h03 h0 ha3.1).mp heq) ha3.2, fun has => (ha0 ⟨h0, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha0 ⟨h0, has⟩).elim⟩
  have h14 : na 1 → na 4 → (r1 = r4 ↔ eqv 1 4) := by
    intro h1 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 1 0 4 (hsym 0 1 ((h01 ha0.1 h1).mp heq.symm)) ha0.2, fun has => ((h01 ha0.1 h1).mpr (htrans 0 4 1 ha0.2 (hsym 1 4 has))).symm⟩
    · exact ⟨fun _ => ha1.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 1 2 4 ((h12 h1 ha2.1).mp heq) ha2.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => htrans 1 3 4 ((h13 h1 ha3.1).mp heq) ha3.2, fun has => (ha1 ⟨h1, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha1 ⟨h1, has⟩).elim⟩
  have h24 : na 2 → na 4 → (r2 = r4 ↔ eqv 2 4) := by
    intro h2 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 2 0 4 (hsym 0 2 ((h02 ha0.1 h2).mp heq.symm)) ha0.2, fun has => ((h02 ha0.1 h2).mpr (htrans 0 4 2 ha0.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun heq => htrans 2 1 4 (hsym 1 2 ((h12 ha1.1 h2).mp heq.symm)) ha1.2, fun has => ((h12 ha1.1 h2).mpr (htrans 1 4 2 ha1.2 (hsym 2 4 has))).symm⟩
    · exact ⟨fun _ => ha2.2, fun _ => rfl⟩
    · exact ⟨fun heq => htrans 2 3 4 ((h23 h2 ha3.1).mp heq) ha3.2, fun has => (ha2 ⟨h2, has⟩).elim⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha2 ⟨h2, has⟩).elim⟩
  have h34 : na 3 → na 4 → (r3 = r4 ↔ eqv 3 4) := by
    intro h3 h4; dsimp [r4]; rw [ite_eq_right (not_not.mpr h4)]; split_ifs with ha0 ha1 ha2 ha3
    · exact ⟨fun heq => htrans 3 0 4 (hsym 0 3 ((h03 ha0.1 h3).mp heq.symm)) ha0.2, fun has => ((h03 ha0.1 h3).mpr (htrans 0 4 3 ha0.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 1 4 (hsym 1 3 ((h13 ha1.1 h3).mp heq.symm)) ha1.2, fun has => ((h13 ha1.1 h3).mpr (htrans 1 4 3 ha1.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun heq => htrans 3 2 4 (hsym 2 3 ((h23 ha2.1 h3).mp heq.symm)) ha2.2, fun has => ((h23 ha2.1 h3).mpr (htrans 2 4 3 ha2.2 (hsym 3 4 has))).symm⟩
    · exact ⟨fun _ => ha3.2, fun _ => rfl⟩
    · exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [m3] at this; omega, fun has => (ha3 ⟨h3, has⟩).elim⟩
  refine ⟨r, hrgs, hr0, fun ⟨k1, hk1⟩ ⟨k2, hk2⟩ hna1 hna2 => ?_⟩
  interval_cases k1 <;> interval_cases k2
  · exact ⟨fun _ => hrefl 0, fun _ => rfl⟩
  · exact h01 hna1 hna2
  · exact h02 hna1 hna2
  · exact h03 hna1 hna2
  · exact h04 hna1 hna2
  · exact ⟨fun h => hsym 0 1 ((h01 hna2 hna1).mp h.symm), fun h => ((h01 hna2 hna1).mpr (hsym 1 0 h)).symm⟩
  · exact ⟨fun _ => hrefl 1, fun _ => rfl⟩
  · exact h12 hna1 hna2
  · exact h13 hna1 hna2
  · exact h14 hna1 hna2
  · exact ⟨fun h => hsym 0 2 ((h02 hna2 hna1).mp h.symm), fun h => ((h02 hna2 hna1).mpr (hsym 2 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 2 ((h12 hna2 hna1).mp h.symm), fun h => ((h12 hna2 hna1).mpr (hsym 2 1 h)).symm⟩
  · exact ⟨fun _ => hrefl 2, fun _ => rfl⟩
  · exact h23 hna1 hna2
  · exact h24 hna1 hna2
  · exact ⟨fun h => hsym 0 3 ((h03 hna2 hna1).mp h.symm), fun h => ((h03 hna2 hna1).mpr (hsym 3 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 3 ((h13 hna2 hna1).mp h.symm), fun h => ((h13 hna2 hna1).mpr (hsym 3 1 h)).symm⟩
  · exact ⟨fun h => hsym 2 3 ((h23 hna2 hna1).mp h.symm), fun h => ((h23 hna2 hna1).mpr (hsym 3 2 h)).symm⟩
  · exact ⟨fun _ => hrefl 3, fun _ => rfl⟩
  · exact h34 hna1 hna2
  · exact ⟨fun h => hsym 0 4 ((h04 hna2 hna1).mp h.symm), fun h => ((h04 hna2 hna1).mpr (hsym 4 0 h)).symm⟩
  · exact ⟨fun h => hsym 1 4 ((h14 hna2 hna1).mp h.symm), fun h => ((h14 hna2 hna1).mpr (hsym 4 1 h)).symm⟩
  · exact ⟨fun h => hsym 2 4 ((h24 hna2 hna1).mp h.symm), fun h => ((h24 hna2 hna1).mpr (hsym 4 2 h)).symm⟩
  · exact ⟨fun h => hsym 3 4 ((h34 hna2 hna1).mp h.symm), fun h => ((h34 hna2 hna1).mpr (hsym 4 3 h)).symm⟩
  · exact ⟨fun _ => hrefl 4, fun _ => rfl⟩

private theorem mkBitmask (m : ℕ) (P : ∀ i, i < m → Prop) :
    ∃ mask : ℕ, mask < 2 ^ m ∧ ∀ i (hi : i < m), (((mask >>> i) &&& 1) == 1) = true ↔ P i hi := by
  induction m with
  | zero => exact ⟨0, by decide, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m0, hm0, hiff⟩ := ih (fun i hi => P i (Nat.lt_succ_of_lt hi))
    let bit : ℕ := if P n (Nat.lt_succ_self n) then 1 else 0
    refine ⟨m0 + bit * 2 ^ n, ?_, ?_⟩
    · have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      dsimp [bit]; split_ifs <;> omega
    · intro i hi
      by_cases hin : i = n
      · subst hin
        have hdiv : (m0 + bit * 2 ^ i) / 2 ^ i = bit := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hm0, Nat.zero_add]
        change (((m0 + bit * 2 ^ i) >>> i) &&& 1 == 1) = true ↔ _
        rw [Nat.shiftRight_eq_div_pow, hdiv]
        dsimp [bit]; split_ifs with hp <;> simp [hp]
      · have hlt : i < n := by omega
        have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hlt.le]
        have hdiv : (m0 + bit * 2 ^ n) / 2 ^ i = m0 / 2 ^ i + bit * 2 ^ (n - i) := by
          rw [hpow, show bit * (2 ^ i * 2 ^ (n - i)) = bit * 2 ^ (n - i) * 2 ^ i by ring, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
        have heven : (bit * 2 ^ (n - i)) % 2 = 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
          rw [hk, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
        have hand : ((m0 + bit * 2 ^ n) >>> i) &&& 1 = (m0 >>> i) &&& 1 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
        rw [hand]; exact hiff i hlt

private theorem testBit_false_of_ge {mask m j : ℕ} (hlt : mask < 2 ^ m) (hj : m ≤ j) :
    mask.testBit j = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  rw [Nat.div_eq_of_lt (hlt.trans_le hle)]; rfl

private theorem testBit_eq_bit {mask i : ℕ} : mask.testBit i = (((mask >>> i) &&& 1) == 1) := by
  rw [Nat.testBit, Nat.one_and_eq_mod_two, Nat.and_one_is_mod]
  cases h : (mask >>> i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (mask >>> i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem land_pow2_eq_zero_iff (x j : ℕ) :
    (x &&& (1 <<< j) == 0) = true ↔ ((x >>> j) &&& 1) = 0 := by
  simp only [beq_iff_eq, Nat.shiftLeft_eq, one_mul]
  constructor
  · intro h
    have ht : x.testBit j = false := by
      have h0 := congrArg (fun n => n.testBit j) h
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_self, Bool.and_true] at h0; exact h0
    rw [testBit_eq_bit] at ht
    have hlt : ((x >>> j) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hne : ((x >>> j) &&& 1) ≠ 1 := fun h1 => by rw [h1] at ht; cases ht
    omega
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hij : j = i
    · subst hij; simp only [beq_self_eq_true, Bool.and_true, testBit_eq_bit, h]; rfl
    · simp [hij]

private theorem pairEdge5_of_B {a1 s1 a2 s2 : ℕ} (h : pairEdge5B a1 s1 a2 s2 = true) :
    PairEdge5 a1 s1 a2 s2 := by
  unfold pairEdge5B at h; unfold PairEdge5
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem pairEdge5_mono {a1 s1 s1' a2 s2 s2' : ℕ}
    (h1 : s1 ≤ s1') (h2 : s2 ≤ s2') (h : PairEdge5 a1 s1 a2 s2) : PairEdge5 a1 s1' a2 s2' := by
  rcases h with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · exact Or.inl ⟨ha, by omega⟩
  · exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))

private theorem pairEdge5D_of_B {a1 s1 a2 s2 : ℕ} (h : pairEdge5BD a1 s1 a2 s2 = true) :
    PairEdge5D a1 s1 a2 s2 := by
  unfold pairEdge5BD at h; unfold PairEdge5D
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rcases h with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

private theorem pairEdge5D_mono {a1 s1 s1' a2 s2 s2' : ℕ}
    (h1 : s1 ≤ s1') (h2 : s2 ≤ s2') (h : PairEdge5D a1 s1 a2 s2) : PairEdge5D a1 s1' a2 s2' := by
  rcases h with ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩ | ⟨ha, hs⟩
  · exact Or.inl ⟨ha, by omega⟩
  · exact Or.inr (Or.inl ⟨ha, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, by omega⟩))))

private theorem isRelPrime_of_not_associated {G₁ G₂ : Jet}
    (p1 : Prime G₁) (p2 : Prime G₂) (hna : ¬ Associated G₁ G₂) : IsRelPrime G₁ G₂ := by
  intro d hd1 hd2
  by_contra hnu
  have ha1 : Associated d G₁ := (p1.irreducible.isUnit_or_isUnit (exists_eq_mul_right_of_dvd hd1).choose_spec).resolve_left hnu |> fun hu => ⟨hu.unit, (exists_eq_mul_right_of_dvd hd1).choose_spec.symm⟩
  have ha2 : Associated d G₂ := (p2.irreducible.isUnit_or_isUnit (exists_eq_mul_right_of_dvd hd2).choose_spec).resolve_left hnu |> fun hu => ⟨hu.unit, (exists_eq_mul_right_of_dvd hd2).choose_spec.symm⟩
  exact hna (ha1.symm.trans ha2)

private theorem usesSeed_of_sd1 {G : Jet} (h : 1 ≤ seedDegree G) : UsesSeed G := by
  by_contra hno
  have h0 : seedDegree G = 0 :=
    Nat.le_zero.mp ((K1_14_2_2_2_1.seedDegree_le G 0).2 fun j' i' => by by_contra hpos; exact hno ⟨j', i', by omega⟩)
  omega

-- Affine-slot NormalPiece merger for any mask of non-affine/killed slots (keeps slots outside na0 ||| km)
private theorem affine_piece_of_mask {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M)) (na0 km : ℕ)
    (hAff : ∀ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 → ¬ (sd.hk k).isNonaff) :
    Nonempty (NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0))
      (affFeeMask na0 km) 0 0) := by
  have oneSlot : ∀ k : Fin 5, Nonempty (NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0))
      (if (((na0 ||| km) >>> k.val) &&& 1) = 0 then affineFeeOf k else 0) 0 0) := by
    intro k
    by_cases hk : (((na0 ||| km) >>> k.val) &&& 1) = 0
    · rw [if_pos hk]
      have hna := hAff k hk
      have hc := sd.hcanon k
      cases h : sd.hk k with
      | unit _ =>
        rw [h] at hc; change sd.canon k = 1 at hc; rw [hc]
        have hemp : Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (1 : Jet) (M.label γ) (F.scalar γ) = 0) = ∅ := by
          ext γ; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _ _
          rw [← K1_14_2.eval_toJet]; simp
        rw [hemp]; exact ⟨(NormalPiece.empty F Crt terminalShape).mono Subset.rfl (Nat.zero_le _) le_rfl le_rfl⟩
      | aff G _ hprime hslope hjd1 hsdCap =>
        rw [h] at hc; change sd.canon k = G at hc; rw [hc]
        have hcard := affine_roots_k k F (filter_subset (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt G (M.label γ) (F.scalar γ) = 0) Γ) hi hprime hslope hjd1 (hsdCap.trans (by fin_cases k <;> decide))
          (fun γ hγ => (mem_filter.mp hγ).2.2)
        exact ⟨NormalPiece.ofCard F Crt terminalShape hcard⟩
      | nonaff _ _ _ _ _ _ _ _ _ _ => rw [h] at hna; exact (hna trivial).elim
    · rw [if_neg hk]
      have hemp : Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) = ∅ := by
        ext γ; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro _ h0 _; exact hk h0
      rw [hemp]; exact ⟨NormalPiece.empty F Crt terminalShape⟩
  let P : ∀ k : Fin 5, NormalPiece F Crt terminalShape (Γ.filter (fun γ => (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0)) (if (((na0 ||| km) >>> k.val) &&& 1) = 0 then affineFeeOf k else 0) 0 0 := fun k => Classical.choice (oneSlot k)
  -- Merge the 5 Fin-5 slots via NormalPiece.union
  have hU := ((((P 0).union (P 1)).union (P 2)).union (P 3)).union (P 4)
  have hfee : (if (((na0 ||| km) >>> (0 : Fin 5).val) &&& 1) = 0 then affineFeeOf 0 else 0) +
      (if (((na0 ||| km) >>> (1 : Fin 5).val) &&& 1) = 0 then affineFeeOf 1 else 0) +
      (if (((na0 ||| km) >>> (2 : Fin 5).val) &&& 1) = 0 then affineFeeOf 2 else 0) +
      (if (((na0 ||| km) >>> (3 : Fin 5).val) &&& 1) = 0 then affineFeeOf 3 else 0) +
      (if (((na0 ||| km) >>> (4 : Fin 5).val) &&& 1) = 0 then affineFeeOf 4 else 0) = affFeeMask na0 km := by
    unfold affFeeMask affineFeeOf
    have h0 := land_pow2_eq_zero_iff (na0 ||| km) 0
    have h1 := land_pow2_eq_zero_iff (na0 ||| km) 1
    have h2 := land_pow2_eq_zero_iff (na0 ||| km) 2
    have h3 := land_pow2_eq_zero_iff (na0 ||| km) 3
    have h4 := land_pow2_eq_zero_iff (na0 ||| km) 4
    change ((na0 ||| km) &&& 1 == 0) = true ↔ _ at h0
    change ((na0 ||| km) &&& 2 == 0) = true ↔ _ at h1
    change ((na0 ||| km) &&& 4 == 0) = true ↔ _ at h2
    change ((na0 ||| km) &&& 8 == 0) = true ↔ _ at h3
    change ((na0 ||| km) &&& 16 == 0) = true ↔ _ at h4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, h0, h1, h2, h3, h4]
    rfl
  have hset : Γ.filter (fun γ => ∃ k : Fin 5, (((na0 ||| km) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) ⊆
      ((((Γ.filter (fun γ => (((na0 ||| km) >>> 0) &&& 1) = 0 ∧ jetAt (sd.canon 0) (M.label γ) (F.scalar γ) = 0) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 1) &&& 1) = 0 ∧ jetAt (sd.canon 1) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 2) &&& 1) = 0 ∧ jetAt (sd.canon 2) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 3) &&& 1) = 0 ∧ jetAt (sd.canon 3) (M.label γ) (F.scalar γ) = 0)) ∪
          Γ.filter (fun γ => (((na0 ||| km) >>> 4) &&& 1) = 0 ∧ jetAt (sd.canon 4) (M.label γ) (F.scalar γ) = 0)) := by
    intro γ hγ; obtain ⟨hΓ, ⟨k, hk, hz⟩⟩ := mem_filter.mp hγ
    fin_cases k
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩)))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hΓ, hk, hz⟩)
  exact ⟨hU.mono hset (le_of_eq hfee) (by decide) (by decide)⟩

-- Helper: extract member of dst achieving bestMatchBP when bestMatchBP != r.toBoxPair
private theorem bestMatchBP_spec (r : ChoiceRec) (dst : List ChoiceRec) :
    bestMatchBP r dst = r.toBoxPair ∨
    ∃ d ∈ dst, !d.isLW = true ∧ d.a = r.a ∧ d.slo ≤ r.slo ∧ r.shi ≤ d.shi ∧ bestMatchBP r dst = d.toBoxPair := by
  unfold bestMatchBP
  by_cases hlw : r.isLW = true
  · rw [if_pos hlw]; exact Or.inl rfl
  · rw [if_neg hlw]
    split
    · exact Or.inl rfl
    generalize hc : dst.filter (fun d => !d.isLW && d.a == r.a && Nat.ble d.slo r.slo && Nat.ble r.shi d.shi) = cands
    cases cands with
    | nil => exact Or.inl rfl
    | cons x xs =>
      right
      let score : ChoiceRec → ℕ := fun d => d.f1 + 62000000000000 * d.e1 + 15500000000000 * d.v1
      have hmem : ∀ (l : List ChoiceRec) (acc : ChoiceRec), acc ∈ x :: xs → (∀ y ∈ l, y ∈ x :: xs) →
          l.foldl (fun best d => if score d < score best then d else best) acc ∈ x :: xs := by
        intro l; induction l with
        | nil => intro acc ha _; exact ha
        | cons y ys ih =>
          intro acc ha hy
          simp only [List.foldl_cons]
          apply ih _ (by split_ifs; exact hy y (List.Mem.head _); exact ha) (fun z hz => hy z (List.Mem.tail _ hz))
      let d := xs.foldl (fun best d => if score d < score best then d else best) x
      have hd_in : d ∈ x :: xs := hmem xs x (List.Mem.head _) (fun y hy => List.Mem.tail _ hy)
      rw [← hc] at hd_in
      have ⟨hd_dst, hd_p⟩ := List.mem_filter.mp hd_in
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hd_p
      exact ⟨d, hd_dst, hd_p.1.1.1, hd_p.1.1.2, hd_p.1.2, hd_p.2, rfl⟩

-- Inductive bridge from CaseI2Core.ConcreteEval.go directly to NormalPiece + fitsAnyBookS2!
private theorem concreteEval_go_merge {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (fp : FastProf) (keep : ℕ)
    (part : List ℕ) (xs : List FastIvl) (Ts : List (Finset K))
    (hlen1 : part.length = xs.length) (hlen2 : Ts.length = xs.length)
    (fW fD cm : ℕ) (Tacc : Finset K) (fAcc eAcc vAcc : ℕ)
    (Pacc : NormalPiece F Crt terminalShape Tacc fAcc eAcc vAcc)
    (hPiece : ∀ i (hp : i < part.length) (hx : i < xs.length) (ht : i < Ts.length),
      Nat.land (part[i]'hp) keep ≠ 0 →
      let gw := Nat.beq (Nat.land (Nat.shiftRight fW i) 1) 0
      let gd := Nat.beq (Nat.land (Nat.shiftRight fD i) 1) 0
      let bp := pickIvl4 gw gd (xs[i]'hx)
      Nonempty (NormalPiece F Crt terminalShape (Ts[i]'ht) bp.b1.f bp.b1.e bp.b1.v) ∧
      (bp.h2 = true → Nonempty (NormalPiece F Crt terminalShape (Ts[i]'ht) bp.b2.f bp.b2.e bp.b2.v)))
    (heval : ConcreteEval.go booksS2 fp keep fW fD cm fAcc eAcc vAcc part xs) :
    ∃ (fTot eTot vTot : ℕ) (Ttot : Finset K),
      Tacc ⊆ Ttot ∧
      (∀ i (hp : i < part.length) (ht : i < Ts.length), Nat.land (part[i]'hp) keep ≠ 0 → Ts[i]'ht ⊆ Ttot) ∧
      Nonempty (NormalPiece F Crt terminalShape Ttot fTot eTot vTot) ∧
      fitsAnyBookS2 booksS2 fp.pc fp.dc fp.wc fp.oC fp.sC fTot eTot vTot = true := by
  induction part generalizing xs Ts fW fD cm Tacc fAcc eAcc vAcc with
  | nil =>
    cases xs with
    | nil =>
      cases Ts with
      | nil => exact ⟨fAcc, eAcc, vAcc, Tacc, Subset.rfl, fun i hp => by simp at hp, ⟨Pacc⟩, heval⟩
      | cons _ _ => simp at hlen2
    | cons _ _ => simp at hlen1
  | cons sm ps ih =>
    cases xs with
    | nil => simp at hlen1
    | cons x xrest =>
      cases Ts with
      | nil => simp at hlen2
      | cons T0 Trest =>
        have h1' : ps.length = xrest.length := Nat.succ.inj hlen1
        have h2' : Trest.length = xrest.length := Nat.succ.inj hlen2
        have hshift : ∀ (m i : ℕ), Nat.shiftRight (Nat.shiftRight m 1) i = Nat.shiftRight m (i + 1) := by
          intro m i; change (m >>> 1) >>> i = m >>> (i + 1)
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
        have hPiece' : ∀ i (hp : i < ps.length) (hx : i < xrest.length) (ht : i < Trest.length),
            Nat.land (ps[i]'hp) keep ≠ 0 →
            let gw := Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight fW 1) i) 1) 0
            let gd := Nat.beq (Nat.land (Nat.shiftRight (Nat.shiftRight fD 1) i) 1) 0
            let bp := pickIvl4 gw gd (xrest[i]'hx)
            Nonempty (NormalPiece F Crt terminalShape (Trest[i]'ht) bp.b1.f bp.b1.e bp.b1.v) ∧
            (bp.h2 = true → Nonempty (NormalPiece F Crt terminalShape (Trest[i]'ht) bp.b2.f bp.b2.e bp.b2.v)) := by
          intro i hp hx ht hne
          simp only [hshift]
          exact hPiece (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ ht) hne
        unfold ConcreteEval.go at heval
        by_cases hskip : Nat.land sm keep = 0
        · rw [if_pos hskip] at heval
          obtain ⟨fT, eT, vT, TT, hsubA, hsubR, hP, hfit⟩ := ih xrest Trest h1' h2' _ _ _ Tacc fAcc eAcc vAcc Pacc hPiece' heval
          refine ⟨fT, eT, vT, TT, hsubA, fun i hp ht hne => ?_, hP, hfit⟩
          cases i with
          | zero => exact (hne hskip).elim
          | succ j => exact hsubR j (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ ht) hne
        · rw [if_neg hskip] at heval
          have hP0 := hPiece 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hskip
          simp only [Nat.shiftRight_zero, List.getElem_cons_zero] at hP0
          by_cases hcm : Nat.land cm 1 = 1
          · rw [if_pos hcm] at heval
            obtain ⟨hh2, heval'⟩ := heval
            obtain ⟨P0⟩ := hP0.2 hh2
            obtain ⟨fT, eT, vT, TT, hsubA, hsubR, hP, hfit⟩ := ih xrest Trest h1' h2' _ _ _ (Tacc ∪ T0) _ _ _ (Pacc.union P0) hPiece' heval'
            refine ⟨fT, eT, vT, TT, subset_union_left.trans hsubA, fun i hp ht hne => ?_, hP, hfit⟩
            cases i with
            | zero => exact subset_union_right.trans hsubA
            | succ j => exact hsubR j (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ ht) hne
          · rw [if_neg hcm] at heval
            obtain ⟨P0⟩ := hP0.1
            obtain ⟨fT, eT, vT, TT, hsubA, hsubR, hP, hfit⟩ := ih xrest Trest h1' h2' _ _ _ (Tacc ∪ T0) _ _ _ (Pacc.union P0) hPiece' heval
            refine ⟨fT, eT, vT, TT, subset_union_left.trans hsubA, fun i hp ht hne => ?_, hP, hfit⟩
            cases i with
            | zero => exact subset_union_right.trans hsubA
            | succ j => exact hsubR j (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ ht) hne

private theorem classMask5_bit (b0 b1 b2 b3 b4 : Bool) (k : Fin 5) :
    ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0)) >>> k.val) &&& 1 = 1) ↔
    (match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) = true := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> fin_cases k <;> decide

private theorem rgs_has_class (r0 r1 r2 r3 r4 : Fin 6) (h : isRGS r0 r1 r2 r3 r4 = true)
    (c : ℕ) (hc1 : 1 ≤ c) (hcm : c ≤ rgsCount r0 r1 r2 r3 r4) :
    r0.val = c ∨ r1.val = c ∨ r2.val = c ∨ r3.val = c ∨ r4.val = c := by
  unfold isRGS at h; unfold rgsCount at hcm
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  omega

private theorem bit31_comp_zero (a : ℕ) (ha : a ≤ 31) (s : Fin 5)
    (hbit : (((31 - a) >>> s.val) &&& 1) = 1) : ((a >>> s.val) &&& 1) = 0 := by
  have hall : (List.range 32).all (fun a => (List.finRange 5).all (fun s =>
    !(((31 - a) >>> s.val &&& 1) == 1) || ((a >>> s.val &&& 1) == 0))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))) s (List.mem_finRange _)
  simp only [hbit, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  exact h1

private theorem forbidCutoff_le_100 (k : Fin 5) (a : ℕ) (ha2 : 2 ≤ a) (ha7 : a ≤ 7) :
    forbidCutoff k a ≤ 100 := by
  fin_cases k <;> interval_cases a <;> decide

private theorem profKillMask_le_15 (pid : ProfId) : profKillMask pid ≤ 15 := by
  cases pid <;> decide

private theorem km_testBit_false (km : ℕ) (hkm : km ≤ 15) (s : Fin 5)
    (hkeep : (((31 - km) >>> s.val) &&& 1 = 1)) : km.testBit s.val = false := by
  revert hkeep; interval_cases km <;> fin_cases s <;> decide

private theorem pickIvl4_mkFastIvl_lw (gw gd : Bool) (r : ChoiceRec) (d10 d01 d11 : List ChoiceRec)
    (hlw : r.isLW = true) : pickIvl4 gw gd (mkFastIvl r d10 d01 d11) = r.toBoxPair := by
  cases gw <;> cases gd <;> simp [pickIvl4, mkFastIvl, bestMatchBP, hlw]

private theorem rgsPart_getElem (r : Fin 5 → Fin 6) (i : ℕ) (hi : i < (rgsPart (r 0) (r 1) (r 2) (r 3) (r 4)).length) :
    (rgsPart (r 0) (r 1) (r 2) (r 3) (r 4))[i]'hi = classMaskOf r (i + 1) := by
  simp only [rgsPart, List.getElem_map, List.getElem_range]
  congr 1; funext k; fin_cases k <;> rfl

private theorem testBit_eq_true_iff (x i : ℕ) : x.testBit i = true ↔ ((x >>> i) &&& 1) = 1 := by
  rw [testBit_eq_bit, beq_iff_eq]

private theorem lor_bit_iff (a b i : ℕ) :
    (((a ||| b) >>> i) &&& 1 = 1) ↔ (((a >>> i) &&& 1 = 1) ∨ ((b >>> i) &&& 1 = 1)) := by
  rw [← testBit_eq_true_iff, ← testBit_eq_true_iff, ← testBit_eq_true_iff, Nat.testBit_lor, Bool.or_eq_true]

private theorem bit_le_of_and {a b : ℕ} (hab : (a &&& b) = a) (i : ℕ) (h : ((a >>> i) &&& 1) = 1) :
    ((b >>> i) &&& 1) = 1 := by
  rw [← testBit_eq_true_iff] at h ⊢
  rw [← hab, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

open Koala6978.Band78A1.Slots (buildRows135)
open Koala6978.Band78A1.ProfBridge (count135)
open Koala6978.Band78A1.Helper5 (bankAt)
open Koala6978.Band78A1.HelperForbid (dpU)

private theorem addTwo136 {sm : ℕ} (hm:sm=24 ∨ sm=25) (k:Fin 5) :
    ((((sm+4) >>> k.val) &&& 1) = 1) ↔ (((sm >>> k.val) &&& 1) = 1 ∨ k=2) := by
  rcases hm with rfl | rfl <;> fin_cases k <;> decide

private theorem close136 {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    (sd : SlotData Crt (word M)) (smask : ℕ)
    (hsm : ∀ k : Fin 5, ((smask >>> k.val) &&& 1 = 1) ↔ (sd.hk k).isNonaff)
    {G : Jet} (hcanon : ∀ k : Fin 5, (sd.hk k).isNonaff → sd.canon k = G)
    (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G) (slope : G.natDegree = 1)
    (jd2 : 2 ≤ jetDegree G) (jd7 : jetDegree G ≤ 7) (sd1 : 1 ≤ seedDegree G)
    (wt : jetDegree G * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw)
    (hHv : IsHeavy (jetDegree G) (seedDegree G)) (hDp : IsDeep (jetDegree G) (seedDegree G))
    (hH : ∀ k : Fin 5, (((31-smask) >>> k.val) &&& 1) = 1 → ∃ Q ∈ helperSub Crt (word M) k, ¬ G ∣ Q)
    (iv : ChoiceRec) (ha : iv.a = jetDegree G) (hl : iv.slo ≤ seedDegree G) (hh : seedDegree G ≤ iv.shi)
    (pay : bonus135 smask iv = true)
    (hP1 : Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f1 iv.e1 iv.v1))
    (hP2 : iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) iv.f2 iv.e2 iv.v2)) :
    Γ.card ≤ 274739400000000000 := by
  have claim (V:ℕ) (pid:ProfId) (ic:ChoiceRec)
      (mode : V=smask ∨ (V=smask+4 ∧ (smask=24 ∨ smask=25) ∧ ((profDpMask pid >>> (2:Fin 5).val) &&& 1) = 1 ∧
        PrefixRows.Common (evaluated Crt (word M) (bankAt 2 (dpU 2)).shape (helperCutoff 2 M.overhead.toNat)) G))
      (ok : profAllowedFor V V V pid = true)
      (fee : choiceFitsProf V pid ic = true ∨
        (Layer89.Bonus135.Witness Crt (word M) G ∧ four135 pid = true ∧ tight135 V pid ic = true))
      (hp : Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) ic.f1 ic.e1 ic.v1))
      (hp' : ic.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F G) ic.f2 ic.e2 ic.v2)) :
      Γ.card ≤ 274739400000000000 := by
    unfold profAllowedFor at ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    have high (k:Fin 5) (hna:(sd.hk k).isNonaff) : ((V >>> k.val) &&& 1) = 1 := by
      rcases mode with rfl|⟨rfl,hm,_⟩
      · exact (hsm k).mpr hna
      · exact (addTwo136 hm k).mpr (Or.inl ((hsm k).mpr hna))
    have getRows : ∃ R : Koala6978.Band78A1.WideShrink.Rows (profOf pid) F Crt,
        ∀ k:Fin 5, ∃ t:Fin 5, (((31 - profKillMask pid) >>> t.val) &&& 1 = 1) ∧
        ((R.slot k).out.exception = G ∨
          ((V >>> t.val) &&& 1) ≠ 1 ∧ (R.slot k).out.exception = sd.canon t) := by
      rcases mode with eq|⟨eq,hm,bit2,com⟩
      · subst V
        obtain ⟨R,hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid
          (fun k hk => (hsm k).mp (bit_le_of_and ok.1.1 k.val hk))
          (fun k hk => by
            have na := (hsm k).mp (bit_le_of_and ok.1.2 k.val hk)
            rw [hcanon k na]; exact ⟨na,hHv⟩)
          (fun k hk => by
            have na := (hsm k).mp (bit_le_of_and ok.2 k.val hk)
            rw [hcanon k na]; exact ⟨na,hDp⟩)
        refine ⟨R,fun k=>?_⟩
        obtain ⟨t,kt,et⟩:=hR k
        refine ⟨t,kt,?_⟩
        by_cases hit : ((smask >>> t.val) &&& 1) = 1
        · exact Or.inl (et.trans (hcanon t ((hsm t).mp hit)))
        · exact Or.inr ⟨hit,et⟩
      · subst V
        have below (k:Fin 5) (kn:k≠2) (hk:(((smask+4) >>> k.val) &&& 1)=1) : (sd.hk k).isNonaff :=
          (hsm k).mp (((addTwo136 hm k).mp hk).resolve_right kn)
        obtain ⟨R,hR⟩ := buildRows135 F Crt lo hi noPoleBlock residues sd pid bit2 phys com slope sd1 wt hDp
          (fun k kn hk => below k kn (bit_le_of_and ok.1.1 k.val hk))
          (fun k kn hk => by
            have na:=below k kn (bit_le_of_and ok.1.2 k.val hk)
            rw [hcanon k na]; exact ⟨na,hHv⟩)
          (fun k kn hk => by
            have na:=below k kn (bit_le_of_and ok.2 k.val hk)
            rw [hcanon k na]; exact ⟨na,hDp⟩)
        refine ⟨R,fun k=>?_⟩
        obtain ⟨t,kt,et⟩:=hR k
        refine ⟨t,kt,?_⟩
        by_cases te : t=2
        · rw [if_pos te] at et; exact Or.inl et
        rw [if_neg te] at et
        by_cases hit : (((smask+4) >>> t.val) &&& 1) = 1
        · exact Or.inl (et.trans (hcanon t (below t te hit)))
        · exact Or.inr ⟨hit,et⟩
    obtain ⟨R,hR⟩:=getRows
    obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd V (profKillMask pid)
      (fun k hz hna => by
        have h1 := (lor_bit_iff V (profKillMask pid) k.val).mpr (Or.inl (high k hna))
        omega)
    have hsub : Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0 ∨
         ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆
         Γ.filter (fun γ => ∃ k : Fin 5, (((V ||| profKillMask pid) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) ∪ zeroSet F G := by
      intro γ hγ
      obtain ⟨hΓ,hits⟩:=mem_filter.mp hγ
      rcases hits with hg|⟨k,hk⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨hΓ,hg⟩)
      obtain ⟨t,kt,et|⟨miss,et⟩⟩:=hR k
      · rw [et] at hk; exact mem_union_right _ (mem_filter.mpr ⟨hΓ,hk⟩)
      rw [et] at hk
      have hz : (((V ||| profKillMask pid) >>> t.val) &&& 1) = 0 := by
        have le : (((V ||| profKillMask pid) >>> t.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        have ne : (((V ||| profKillMask pid) >>> t.val) &&& 1) ≠ 1 := by
          intro h
          have ht:=(testBit_eq_true_iff (profKillMask pid) t.val).mpr (((lor_bit_iff V (profKillMask pid) t.val).mp h).resolve_left miss)
          rw [km_testBit_false _ (profKillMask_le_15 pid) t kt] at ht
          cases ht
        omega
      exact mem_union_left _ (mem_filter.mpr ⟨hΓ,⟨t,hz,hk⟩⟩)
    rcases fee with f | ⟨wit,ok4,f⟩
    · have hsmall : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆
           Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ) = 0 ∨ ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) := by
        intro γ hγ
        exact mem_filter.mpr ⟨(mem_filter.mp hγ).1,Or.inr (mem_filter.mp hγ).2⟩
      unfold choiceFitsProf at f
      simp only [Bool.or_eq_true,Bool.and_eq_true] at f
      rcases f with f1|⟨he,f2⟩
      · obtain ⟨P1⟩:=hp
        exact count_of_fitsAnyBookS2_pid pid R lo hi noPoleBlock noPoleProd residues
          ((Paff.union P1).mono (hsmall.trans hsub) le_rfl (by omega) (by omega)) f1
      · obtain ⟨P2⟩:=hp' he
        exact count_of_fitsAnyBookS2_pid pid R lo hi noPoleBlock noPoleProd residues
          ((Paff.union P2).mono (hsmall.trans hsub) le_rfl (by omega) (by omega)) f2
    · unfold tight135 at f
      simp only [Bool.or_eq_true,Bool.and_eq_true] at f
      rcases f with f1|⟨he,f2⟩
      · obtain ⟨P1⟩:=hp
        exact count135 pid ok4 R lo hi noPoleBlock noPoleProd residues wit
          ((Paff.union P1).mono hsub le_rfl (by omega) (by omega)) f1
      · obtain ⟨P2⟩:=hp' he
        exact count135 pid ok4 R lo hi noPoleBlock noPoleProd residues wit
          ((Paff.union P2).mono hsub le_rfl (by omega) (by omega)) f2
  obtain ⟨r,mem,hit⟩:=List.any_eq_true.mp pay
  unfold fits135 at hit
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨⟨⟨⟨⟨hsm',ha'⟩,hl'⟩,hh'⟩,hp⟩,free⟩,forced⟩:=hit
  by_cases avoid : r.i.val ≠ 0 → ∃ Q ∈ evaluated Crt (word M) (bankAt r.i (smallU135 r.i)).shape
      (helperCutoff r.i M.overhead.toNat), ¬ G ∣ Q
  · have pc := piece135 F Crt lo hi noPoleBlock residues phys prime slope jd2 jd7 sd1 wt r
      (List.all_eq_true.mp ok135 r mem) (ha'.trans ha).symm (hl' ▸ hl) (hh' ▸ hh) (hsm' ▸ hH) avoid
    exact claim smask r.p r.free (Or.inl rfl) hp (Or.inl free) pc (by simp [Bonus135.free])
  push Not at avoid
  obtain ⟨nz,hall⟩:=avoid
  have com : PrefixRows.Common (evaluated Crt (word M) (bankAt r.i (smallU135 r.i)).shape
      (helperCutoff r.i M.overhead.toNat)) G :=
    ⟨prime.irreducible,by omega,usesSeed_of_sd1 sd1,hall⟩
  unfold forced135 at forced
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at forced
  rcases forced with hz | ⟨⟨⟨i4,ok4⟩,hp4⟩,fit4⟩ | ⟨⟨⟨i2,hm⟩,hp2⟩,fit2⟩
  · exact (nz hz).elim
  · rw [show r.i=4 from Fin.ext i4] at com
    exact claim smask r.q iv (Or.inl rfl) hp4 (Or.inr ⟨⟨com,slope,sd1,hDp⟩,ok4,fit4⟩) hP1 hP2
  · rw [show r.i=2 from Fin.ext i2] at com
    exact claim (smask+4) r.q iv (Or.inr ⟨rfl,hm,bit135 mem i2,com⟩) hp2 (Or.inl fit2) hP1 hP2


private theorem foldl_lor_bit (l : List ℕ) (acc i : ℕ) :
    (((l.foldl Nat.lor acc) >>> i) &&& 1 = 1) ↔ (((acc >>> i) &&& 1 = 1) ∨ ∃ x ∈ l, ((x >>> i) &&& 1 = 1)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    change (((acc ||| x) >>> i) &&& 1 = 1) ∨ _ ↔ _
    rw [lor_bit_iff]
    constructor
    · rintro ((ha | hx) | ⟨y, hy, hby⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨x, Or.inl rfl, hx⟩
      · exact Or.inr ⟨y, Or.inr hy, hby⟩
    · rintro (ha | ⟨y, (rfl | hy), hby⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hby)
      · exact Or.inr ⟨y, hy, hby⟩

private theorem foldl_slots_bit (mask : ℕ) (l : List (ℕ × ℕ)) (acc i : ℕ) :
    (((l.foldl (fun a (x : ℕ × ℕ) => if Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 then Nat.lor a x.1 else a) acc) >>> i) &&& 1 = 1) ↔
    (((acc >>> i) &&& 1 = 1) ∨ ∃ x ∈ l, Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 = true ∧ ((x.1 >>> i) &&& 1 = 1)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hb : Nat.beq (Nat.land (Nat.shiftRight mask x.2) 1) 1 = true
    · rw [ite_eq_left hb]
      change (((acc ||| x.1) >>> i) &&& 1 = 1) ∨ _ ↔ _
      rw [lor_bit_iff]
      constructor
      · rintro ((ha | hx) | ⟨y, hy, h1, h2⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨x, Or.inl rfl, hb, hx⟩
        · exact Or.inr ⟨y, Or.inr hy, h1, h2⟩
      · rintro (ha | ⟨y, (rfl | hy), h1, h2⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨y, hy, h1, h2⟩
    · rw [ite_eq_right hb]
      constructor
      · rintro (ha | ⟨y, hy, h1, h2⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨y, Or.inr hy, h1, h2⟩
      · rintro (ha | ⟨y, (rfl | hy), h1, h2⟩)
        · exact Or.inl ha
        · exact (hb h1).elim
        · exact Or.inr ⟨y, hy, h1, h2⟩

private theorem jetDegree_of_associated {G₁ G₂ : Jet} (h1 : G₁ ≠ 0) (ha : Associated G₁ G₂) :
    jetDegree G₂ = jetDegree G₁ := by
  obtain ⟨u, rfl⟩ := ha
  rw [K1_14_2_2_2_1.jetDegree_mul h1 u.ne_zero]
  have h1u := K1_14_2_2_2_1.jetDegree_mul u.ne_zero u⁻¹.ne_zero
  have hu1 : (↑u : Jet) * (↑u⁻¹ : Jet) = 1 := by simp
  rw [hu1] at h1u
  have hdeg1 : jetDegree (1 : Jet) = 0 :=
    Nat.le_zero.mp ((K1_14_2_2_2_1.jetDegree_le 1 0).2 fun j i hij => by
      rw [Polynomial.coeff_one] at hij
      split_ifs at hij with hj
      · subst hj; rw [Polynomial.coeff_one] at hij; split_ifs at hij with hi
        · subst hi; decide
        · exact (hij rfl).elim
      · rw [Polynomial.coeff_zero] at hij; exact (hij rfl).elim)
  omega

private theorem classMaskOf_le_31 (r : Fin 5 → Fin 6) (c : ℕ) : classMaskOf r c ≤ 31 := by
  unfold classMaskOf; split_ifs <;> omega

private theorem mem_ite_true {α : Type*} {c : Prop} [Decidable c] {x : α} {a b : List α}
    (hc : c) (h : x ∈ if c then a else b) : x ∈ a := by rwa [ite_eq_left hc] at h

private theorem mem_ite_false {α : Type*} {c : Prop} [Decidable c] {x : α} {a b : List α}
    (hc : ¬ c) (h : x ∈ if c then a else b) : x ∈ b := by rwa [ite_eq_right hc] at h

private theorem list_not_isEmpty_of_mem {α : Type*} {x : α} {l : List α} (h : x ∈ l) : l.isEmpty = false := by
  cases l with
  | nil => cases h
  | cons _ _ => rfl

private theorem caseII_heavy_aligned :
    caseIIEntries.all (fun e =>
      (e.a == 2 && Nat.ble e.shi 14 || e.a == 3 && Nat.ble e.shi 10 || e.a == 4 && Nat.ble e.shi 9 || e.a == 5 && Nat.ble e.shi 7 || e.a == 6 && Nat.ble e.shi 6) ||
      Nat.ble (heavyMinOf e.a) e.slo) = true := by decide +kernel

private theorem caseII_shi_35 : caseIIEntries.all (fun r => !(r.a == 2 && r.slo == 31) || Nat.ble r.shi 35) = true := by decide +kernel
private theorem caseII_shi_41 : caseIIEntries.all (fun r => !(r.a == 2 && r.slo == 36) || Nat.ble r.shi 41) = true := by decide +kernel
private theorem caseII_shi_48 : caseIIEntries.all (fun r => !(r.a == 2 && (r.slo == 42 || r.slo == 45)) || Nat.ble r.shi 48) = true := by decide +kernel

theorem count {u del} {M : Model u del} {Γ : Finset K} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo82 : 2401 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2703)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    Γ.card ≤ 274739400000000000 := by
  have lo81 : 2401 ≤ M.overhead.toNat := by omega
  have lo : 2401 ≤ M.overhead.toNat := by omega
  -- Step 1: Classify all 5 helper banks and construct canonical RGS partition
  let hk : ∀ k : Fin 5, HelperKind Crt (word M) k := fun k => classifyHelper (by omega) hi Crt (word M) k
  obtain ⟨r, hrgs, hr0, hassoc⟩ := mkRGS5 (fun k => (hk k).isNonaff)
    (fun k1 k2 => Associated (hkEx (hk k1)) (hkEx (hk k2)))
    (fun _ => Associated.refl _) (fun _ _ h => h.symm) (fun _ _ _ h1 h2 => h1.trans h2)
  let m : ℕ := rgsCount (r 0) (r 1) (r 2) (r 3) (r 4)
  let part : List ℕ := rgsPart (r 0) (r 1) (r 2) (r 3) (r 4)
  have hpart_len : part.length = m := by simp [part, rgsPart, m]
  have hr_le_m : ∀ k : Fin 5, (r k).val ≤ m := fun k => by
    dsimp [m, rgsCount]; fin_cases k
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- Pick canonical representative slot for each class c ∈ 1..m
  have hcls_ex : ∀ c, 1 ≤ c → c ≤ m → ∃ k : Fin 5, (r k).val = c := by
    intro c hc1 hcm
    rcases rgs_has_class (r 0) (r 1) (r 2) (r 3) (r 4) hrgs c hc1 hcm with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  let repSlot : ∀ i, i < m → Fin 5 := fun i hi_m => Classical.choose (hcls_ex (i + 1) (by omega) (by omega))
  have hrep_r : ∀ i (hi_m : i < m), (r (repSlot i hi_m)).val = i + 1 := fun i hi_m => Classical.choose_spec (hcls_ex (i + 1) (by omega) (by omega))
  have hrep_na : ∀ i (hi_m : i < m), (hk (repSlot i hi_m)).isNonaff := fun i hi_m => by
    by_contra hno; have := (hr0 (repSlot i hi_m)).mpr hno; have := hrep_r i hi_m; omega
  let clsG : ∀ i, i < m → Jet := fun i hi_m => hkEx (hk (repSlot i hi_m))
  -- Canonical SlotData replacing every non-affine slot with its class representative clsG!
  let canon : Fin 5 → Jet := fun k =>
    if hk0 : (r k).val = 0 then hkEx (hk k)
    else clsG ((r k).val - 1) (by have := hr_le_m k; omega)
  have hcanon_assoc : ∀ k : Fin 5, (hk k).isNonaff → Associated (hkEx (hk k)) (canon k) := by
    intro k hna
    have hnz : (r k).val ≠ 0 := fun hz => (hr0 k).mp hz hna
    dsimp [canon]; rw [dif_neg hnz]
    have hlt : (r k).val - 1 < m := by have := hr_le_m k; omega
    exact (hassoc k (repSlot ((r k).val - 1) hlt) hna (hrep_na _ hlt)).mp (Fin.ext (by rw [hrep_r ((r k).val - 1) hlt]; omega))
  have hcanon_prop : ∀ k : Fin 5, (hk k).CanonProp (canon k) := by
    intro k
    cases h : hk k with
    | unit _ =>
      have hz : (r k).val = 0 := (hr0 k).mpr (by rw [h]; exact id)
      dsimp [canon]; rw [dif_pos hz, h]; rfl
    | aff G _ _ _ _ _ =>
      have hz : (r k).val = 0 := (hr0 k).mpr (by rw [h]; exact id)
      dsimp [canon]; rw [dif_pos hz, h]; rfl
    | nonaff G _ com _ _ _ _ _ _ _ =>
      have hna : (hk k).isNonaff := by rw [h]; trivial
      have ha := hcanon_assoc k hna
      rw [h] at ha
      exact common_of_associated ha com
  have hcanon_spec : ∀ k : Fin 5, (hk k).isNonaff →
      ∃ (phys : HelperPhysicalModel.Model Crt (canon k)),
        Prime (canon k) ∧ (canon k).natDegree = 1 ∧
        2 ≤ jetDegree (canon k) ∧ jetDegree (canon k) ≤ 7 ∧
        1 ≤ seedDegree (canon k) ∧ seedDegree (canon k) < forbidCutoff k (jetDegree (canon k)) ∧
        jetDegree (canon k) * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro k hna
    have hcom := hcanon_prop k
    cases h : hk k with
    | unit _ => rw [h] at hna; exact False.elim hna
    | aff _ _ _ _ _ _ => rw [h] at hna; exact False.elim hna
    | nonaff G _ _ hpr _ hjd2_G _ _ _ _ =>
      rw [h] at hcom
      have hcaps := Helper5.helper_rect_common_caps k Crt (word M) lo hi hcom.1 hcom.2.2.1 hcom.2.1 hcom.2.2.2
      have hprime : Prime (canon k) := Prefix6969MiddleTransfer.prime_of_irred hcom.1
      let phys : HelperPhysicalModel.Model Crt (canon k) :=
        Classical.choice (HelperPhysicalModel.exists_model Crt hcom.1 hcom.2.1)
      have hraw : 0 < 131071 - M.overhead.toNat := by omega
      have hlower := HelperWeightCap.weight_lower phys hcom.1.ne_zero (131071 - M.overhead.toNat) hraw
      have hwtConst : jetDegree (canon k) * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
        rw [hcaps.1] at hlower
        have hend : 128368 ≤ 131071 - M.overhead.toNat := by omega
        have hm := Nat.mul_le_mul_left (jetDegree (canon k)) hend
        have hlower' : jetDegree (canon k) * (131071 - M.overhead.toNat) ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw + 1 := by
          rw [Nat.mul_comm]; exact hlower
        exact (Nat.sub_le_sub_right hm 1).trans (Nat.sub_le_of_le_add hlower')
      have hjd2 : 2 ≤ jetDegree (canon k) := by
        have ha := hcanon_assoc k (by rw [h]; trivial); rw [h] at ha
        have hjd_eq := jetDegree_of_associated hpr.ne_zero ha
        omega
      have hsdLt := HelperForbid.forbid_helper lo hi Crt (word M) phys k hcom hjd2 hcaps.2.2.1 hwtConst
      exact ⟨phys, hprime, hcaps.1, hjd2, hcaps.2.2.1, hcaps.2.2.2, hsdLt, hwtConst⟩
  let sd : SlotData Crt (word M) := ⟨hk, canon, hcanon_prop, hcanon_spec⟩
  have hpart_bit : ∀ i (hi_m : i < m) (k : Fin 5), (((part[i]'(by omega)) >>> k.val) &&& 1 = 1) ↔ (r k).val = i + 1 := by
    intro i hi_m k
    have hget : part[i]'(by omega) = classMaskOf r (i + 1) := rgsPart_getElem r i (hpart_len ▸ hi_m)
    rw [hget]; unfold classMaskOf
    rw [classMask5_bit ((r 0).val == i + 1) ((r 1).val == i + 1) ((r 2).val == i + 1) ((r 3).val == i + 1) ((r 4).val == i + 1) k]
    fin_cases k <;> simp [beq_iff_eq]
  have hcanon_eq_cls : ∀ i (hi_m : i < m) (k : Fin 5), (r k).val = i + 1 → sd.canon k = clsG i hi_m := by
    intro i hi_m k hrk
    dsimp [sd, canon]; rw [dif_neg (by omega)]
    have : (r k).val - 1 = i := by omega
    simp [this]
  have hcls_na_bit : ∀ k : Fin 5, (((nonaffMask part >>> k.val) &&& 1) = 1) ↔ (sd.hk k).isNonaff := by
    intro k
    unfold nonaffMask; rw [foldl_lor_bit]
    simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or]
    constructor
    · rintro ⟨x, hx, hbit⟩
      obtain ⟨i, hi_p, rfl⟩ := List.getElem_of_mem hx
      have hi_m : i < m := by omega
      have hrk := (hpart_bit i hi_m k).mp hbit
      by_contra hno; have := (hr0 k).mpr hno; omega
    · intro hna
      have hnz : (r k).val ≠ 0 := fun hz => (hr0 k).mp hz hna
      have hi_m : (r k).val - 1 < m := by have := hr_le_m k; omega
      refine ⟨part[(r k).val - 1]'(by omega), List.getElem_mem _, (hpart_bit _ hi_m k).mpr (by omega)⟩
  -- Class specifications + avoidance of all helpers outside part[i]
  have hclsSpec_all : ∀ i (hi_m : i < m),
      ∃ (phys : HelperPhysicalModel.Model Crt (clsG i hi_m)),
        Prime (clsG i hi_m) ∧ (clsG i hi_m).natDegree = 1 ∧
        2 ≤ jetDegree (clsG i hi_m) ∧ jetDegree (clsG i hi_m) ≤ 7 ∧
        1 ≤ seedDegree (clsG i hi_m) ∧
        seedDegree (clsG i hi_m) ≤ smaxMask (part[i]'(by omega)) (jetDegree (clsG i hi_m)) ∧
        jetDegree (clsG i hi_m) * 128368 - 1 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) phys.raw := by
    intro i hi_m
    have hrep_eq : sd.canon (repSlot i hi_m) = clsG i hi_m := hcanon_eq_cls i hi_m _ (hrep_r i hi_m)
    have hspec_rep := sd.nonaffSpec (repSlot i hi_m) (hrep_na i hi_m)
    rw [hrep_eq] at hspec_rep
    obtain ⟨phys, hpr, hsl, hj2, hj7, hs1, _, hwt⟩ := hspec_rep
    refine ⟨phys, hpr, hsl, hj2, hj7, hs1, ?_, hwt⟩
    have hlt_k : ∀ k : Fin 5, (((part[i]'(by omega)) >>> k.val) &&& 1 = 1) → seedDegree (clsG i hi_m) ≤ forbidCutoff k (jetDegree (clsG i hi_m)) - 1 := by
      intro k hbit
      have hrk := (hpart_bit i hi_m k).mp hbit
      have hna_k : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
      obtain ⟨_, _, _, _, _, _, hsdLt, _⟩ := sd.nonaffSpec k hna_k
      rw [hcanon_eq_cls i hi_m k hrk] at hsdLt; omega
    unfold smaxMask
    have hbound : ∀ k : Fin 5, seedDegree (clsG i hi_m) ≤ (if ((part[i]'(by omega)) &&& (1 <<< k.val)) != 0 then forbidCutoff k (jetDegree (clsG i hi_m)) - 1 else 100) := by
      intro k
      by_cases hb : (((part[i]'(by omega)) &&& (1 <<< k.val)) != 0) = true
      · rw [ite_eq_left hb]
        apply hlt_k k
        have hne0 : ((part[i]'(by omega)) &&& (1 <<< k.val)) ≠ 0 := by simpa using hb
        have hnz_b : (((part[i]'(by omega)) >>> k.val) &&& 1) ≠ 0 := fun h0 => hne0 (beq_iff_eq.mp ((land_pow2_eq_zero_iff (part[i]'(by omega)) k.val).mpr h0))
        have hlt2 : (((part[i]'(by omega)) >>> k.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
        omega
      · rw [if_neg hb]
        have hlt0 := hlt_k (repSlot i hi_m) ((hpart_bit i hi_m _).mpr (hrep_r i hi_m))
        have hfc : forbidCutoff (repSlot i hi_m) (jetDegree (clsG i hi_m)) ≤ 100 := forbidCutoff_le_100 (repSlot i hi_m) (jetDegree (clsG i hi_m)) hj2 hj7
        omega
    have b0 := hbound 0; have b1 := hbound 1; have b2 := hbound 2; have b3 := hbound 3; have b4 := hbound 4
    exact le_min b0 (le_min b1 (le_min b2 (le_min b3 b4)))
  let clsPhys : ∀ i (hi_m : i < m), HelperPhysicalModel.Model Crt (clsG i hi_m) := fun i hi_m => Classical.choose (hclsSpec_all i hi_m)
  have clsSpec := fun i hi_m => Classical.choose_spec (hclsSpec_all i hi_m)
  have clsNotAssoc : ∀ i (hi_m : i < m) j (hj_m : j < m), i ≠ j → ¬ Associated (clsG i hi_m) (clsG j hj_m) := by
    intro i hi_m j hj_m hne hass
    have heq := (hassoc (repSlot i hi_m) (repSlot j hj_m) (hrep_na i hi_m) (hrep_na j hj_m)).mpr hass
    have h1 := hrep_r i hi_m; have h2 := hrep_r j hj_m
    have := congrArg Fin.val heq; omega
  have clsAvoidsH : ∀ i (hi_m : i < m) (k : Fin 5), (((31 - part[i]'(by omega)) >>> k.val) &&& 1) = 1 →
      ∃ Q ∈ helperSub Crt (word M) k, ¬ clsG i hi_m ∣ Q := by
    intro i hi_m k hbit
    have hnot_in : (((part[i]'(by omega)) >>> k.val) &&& 1) = 0 := by
      have hle : part[i]'(by omega) ≤ 31 := by
        rw [rgsPart_getElem r i (hpart_len ▸ hi_m)]; exact classMaskOf_le_31 r (i + 1)
      exact bit31_comp_zero (part[i]'(by omega)) hle k hbit
    have hneq_r : (r k).val ≠ i + 1 := fun heq => by have := (hpart_bit i hi_m k).mpr heq; omega
    by_contra hall; push Not at hall
    have hsp := clsSpec i hi_m
    have hcomG : PrefixRows.Common (helperSub Crt (word M) k) (clsG i hi_m) :=
      ⟨hsp.1.irreducible, by omega, usesSeed_of_sd1 hsp.2.2.2.2.1, hall⟩
    cases hk_eq : hk k with
    | unit hno => exact hno _ hcomG
    | aff G com hprG _ hjd1 _ =>
      have hcop : IsRelPrime (clsG i hi_m) G := isRelPrime_of_not_associated hsp.1 hprG (fun hass => by
        have hjd_eq := jetDegree_of_associated hsp.1.ne_zero hass
        omega)
      exact Helper5.helper_rect_not_two k Crt (word M) lo (hi.trans (by decide)) hcomG.1 com.1 hcop hcomG.2.1 com.2.1 hcomG.2.2.1 com.2.2.1 hcomG.2.2.2 com.2.2.2
    | nonaff G _ com hpr _ _ _ _ _ _ =>
      have hna_k : (hk k).isNonaff := by rw [hk_eq]; trivial
      have hna_r := hrep_na i hi_m
      have hnot_ass : ¬ Associated (clsG i hi_m) G := fun hass => by
        have h1 : Associated (hkEx (hk (repSlot i hi_m))) (hkEx (hk k)) := by
          dsimp only [clsG] at hass; rw [hk_eq]; exact hass
        have heq := (hassoc (repSlot i hi_m) k hna_r hna_k).mpr h1
        have := congrArg Fin.val heq; rw [hrep_r i hi_m] at this; omega
      have hcop := isRelPrime_of_not_associated hsp.1 hpr hnot_ass
      exact Helper5.helper_rect_not_two k Crt (word M) lo (hi.trans (by decide)) hcomG.1 com.1 hcop hcomG.2.1 com.2.1 hcomG.2.2.1 com.2.2.1 hcomG.2.2.2 com.2.2.2

  -- Step 2: Dispatch by m = 0 (Branch 1), m = 1 & sm = 31 (Case II), m = 1 & sm <= 30 (Case I-1), m >= 2 (Case I-2)!
  by_cases hm0 : m = 0
  · -- BRANCH 1: all 5 helper banks are unit or affine!
    have hAllAff : ∀ k : Fin 5, ¬ (sd.hk k).isNonaff := fun k => by
      have := hr_le_m k; exact (hr0 k).mp (by omega)
    obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd .p_0_0_0_0_0
      (fun k h => by fin_cases k <;> simp [profNaMask] at h)
      (fun k h => by fin_cases k <;> simp [profHvyMask] at h)
      (fun k h => by fin_cases k <;> simp [profDpMask] at h)
    obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd 0 0 (fun k _ => hAllAff k)
    have hsub : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆
        Γ.filter (fun γ => ∃ k : Fin 5, (((0 ||| 0) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) := by
      intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
      obtain ⟨k', _, heq⟩ := hR k; rw [heq] at hk0
      exact mem_filter.mpr ⟨hΓ, ⟨k', by simp, hk0⟩⟩
    exact count_of_fitsAnyBookS2_pid .p_0_0_0_0_0 R lo81 hi noPoleBlock noPoleProd residues (Paff.mono hsub le_rfl le_rfl le_rfl) branch1_ok
  · by_cases hm1 : m = 1
    · have h0m : 0 < m := by omega
      let smask : ℕ := part[0]'(by omega)
      have hsp := clsSpec 0 h0m
      have hsm_le : smask ≤ 31 := by
        change part[0]'(by omega) ≤ 31
        rw [rgsPart_getElem r 0 (hpart_len ▸ h0m)]; exact classMaskOf_le_31 r 1
      have hsm_pos : 1 ≤ smask := by
        have hbit := (hpart_bit 0 h0m (repSlot 0 h0m)).mpr (hrep_r 0 h0m)
        change ((smask >>> (repSlot 0 h0m).val) &&& 1) = 1 at hbit
        by_contra hz
        have h0 : smask = 0 := by omega
        rw [h0] at hbit; simp at hbit
      by_cases hsm31 : smask = 31
      · -- CASE II: all 5 helpers share one non-affine prime G = clsG 0 h0m!
        have hsm31_k : ∀ k : Fin 5, (r k).val = 1 := fun k =>
          (hpart_bit 0 h0m k).mp (by change ((smask >>> k.val) &&& 1) = 1; rw [hsm31]; fin_cases k <;> decide)
        have hcanon_all : ∀ k : Fin 5, sd.canon k = clsG 0 h0m := fun k => hcanon_eq_cls 0 h0m k (hsm31_k k)
        have ha_mem : jetDegree (clsG 0 h0m) ∈ ([2, 3, 4, 5, 6, 7] : List ℕ) := by
          have hj2 := hsp.2.2.1; have hj7 := hsp.2.2.2.1
          generalize jetDegree (clsG 0 h0m) = a at hj2 hj7 ⊢; interval_cases a <;> decide
        have hsd_smax : seedDegree (clsG 0 h0m) ≤ smaxMask 31 (jetDegree (clsG 0 h0m)) := by rw [← hsm31]; exact hsp.2.2.2.2.2.1
        have hcov := List.all_eq_true.mp (List.all_eq_true.mp caseII_covers_all _ ha_mem) (seedDegree (clsG 0 h0m) - 1) (List.mem_range.mpr (by omega))
        obtain ⟨ent, hent_mem, hent_c⟩ := List.any_eq_true.mp hcov
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hent_c
        have h1s : seedDegree (clsG 0 h0m) - 1 + 1 = seedDegree (clsG 0 h0m) := by omega
        rw [h1s] at hent_c
        have hent_ok := List.all_eq_true.mp caseII_all_ok ent hent_mem
        simp only [Bool.and_eq_true, beq_iff_eq] at hent_ok
        obtain ⟨⟨⟨⟨hkm0, hallo⟩, hEok⟩, hfit1⟩, hfitLW⟩ := hent_ok
        have hna_all : ∀ k : Fin 5, (sd.hk k).isNonaff := fun k => by by_contra hno; have := (hr0 k).mpr hno; have := hsm31_k k; omega
        have hHvy_k : ∀ k : Fin 5, ((profHvyMask ent.pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff ∧ IsHeavy (jetDegree (sd.canon k)) (seedDegree (sd.canon k)) := by
          intro k hb; refine ⟨hna_all k, ?_⟩; rw [hcanon_all k]
          unfold profAllowedFor at hallo; simp only [Bool.and_eq_true, beq_iff_eq] at hallo
          by_cases hnot : (ent.a == 2 && Nat.ble ent.shi 14 || ent.a == 3 && Nat.ble ent.shi 10 || ent.a == 4 && Nat.ble ent.shi 9 || ent.a == 5 && Nat.ble ent.shi 7 || ent.a == 6 && Nat.ble ent.shi 6) = true
          · rw [ite_eq_left hnot] at hallo
            have h0 : profHvyMask ent.pid = 0 := by simpa [Nat.and_zero] using hallo.1.2.symm
            rw [h0] at hb; simp at hb
          · have hnotf : (ent.a == 2 && Nat.ble ent.shi 14 || ent.a == 3 && Nat.ble ent.shi 10 || ent.a == 4 && Nat.ble ent.shi 9 || ent.a == 5 && Nat.ble ent.shi 7 || ent.a == 6 && Nat.ble ent.shi 6) = false := Bool.eq_false_iff.mpr hnot
            have hal := List.all_eq_true.mp caseII_heavy_aligned ent hent_mem
            rw [hnotf, Bool.false_or, Nat.ble_eq] at hal
            exact (heavyMinOf_le_iff hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1).mp (by rw [← hent_c.1.1]; exact hal.trans hent_c.1.2)
        have hDp_k : ∀ k : Fin 5, ((profDpMask ent.pid >>> k.val) &&& 1) = 1 → (sd.hk k).isNonaff ∧ IsDeep (jetDegree (sd.canon k)) (seedDegree (sd.canon k)) := by
          intro k hb; refine ⟨hna_all k, ?_⟩; rw [hcanon_all k]
          unfold profAllowedFor at hallo; simp only [Bool.and_eq_true, beq_iff_eq] at hallo
          by_cases hdp : isDeepOf ent.a ent.slo = true
          · have h1 := (isDeepOf_eq_true_iff (by omega) (by omega)).mp hdp
            unfold IsDeep at h1 ⊢; omega
          · rw [ite_eq_right hdp] at hallo
            have h0 : profDpMask ent.pid = 0 := by simpa [Nat.and_zero] using hallo.2.symm
            rw [h0] at hb; simp at hb
        obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd ent.pid (fun k _ => hna_all k) hHvy_k hDp_k
        have hsub : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆ zeroSet F (clsG 0 h0m) := by
          intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
          obtain ⟨k', _, heq⟩ := hR k; rw [heq, hcanon_all k'] at hk0; exact mem_filter.mpr ⟨hΓ, hk0⟩
        let W := RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys 0 h0m).raw
        by_cases ha2lw : (ent.a == 2 && (ent.slo == 31 || ent.slo == 36 || ent.slo == 42 || ent.slo == 45)) = true
        · have hlw_fit : let (pc, dc, wc, oC, sC) := profParams ent.pid; fitsAnyBookS2 RescueSpecs.booksS2 pc dc wc oC sC (lwFeeFor ent.shi) 0 0 = true := by
            simp [ha2lw] at hfitLW; exact hfitLW
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha2lw
          rcases ha2lw.2 with ((hs31 | hs36) | hs42) | hs45
          · by_cases hlt : W < 288872
            · have hshi35 : ent.shi ≤ 35 := by have := List.all_eq_true.mp caseII_shi_35 ent hent_mem; simp [ha2lw.1, hs31, Nat.ble_eq] at this; exact this
              obtain ⟨P⟩ := piece_of_lowWeight F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 (by omega) ⟨0, by decide⟩ (by change seedDegree (clsG 0 h0m) ≤ 35; omega) (by simpa [lwThresh, W] using hlt)
              have hfeq : lwFee ⟨0, by decide⟩ = lwFeeFor ent.shi := by unfold lwFeeFor; simp [Nat.ble_eq, hshi35]
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub (le_of_eq hfeq) le_rfl le_rfl) hlw_fit
            · obtain ⟨P⟩ := piece_of_entryOk F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hEok hent_c.1.1.symm hent_c.1.2 hent_c.2 (fun _ h => by simp at h) (fun h => by cases h) (fun h => by cases h) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega) (fun _ _ h => by omega)
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub le_rfl le_rfl le_rfl) hfit1
          · by_cases hlt : W < 287581
            · have hshi41 : ent.shi ≤ 41 := by have := List.all_eq_true.mp caseII_shi_41 ent hent_mem; simp [ha2lw.1, hs36, Nat.ble_eq] at this; exact this
              obtain ⟨P⟩ := piece_of_lowWeight F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 (by omega) ⟨1, by decide⟩ (by change seedDegree (clsG 0 h0m) ≤ 41; omega) (by simpa [lwThresh, W] using hlt)
              have hgt35 : ¬ ent.shi ≤ 35 := by omega
              have hfeq : lwFee ⟨1, by decide⟩ = lwFeeFor ent.shi := by unfold lwFeeFor; rw [if_neg (by simpa [Nat.ble_eq] using hgt35), if_pos (by simpa [Nat.ble_eq] using hshi41)]
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub (le_of_eq hfeq) le_rfl le_rfl) hlw_fit
            · obtain ⟨P⟩ := piece_of_entryOk F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hEok hent_c.1.1.symm hent_c.1.2 hent_c.2 (fun _ h => by simp at h) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega) (fun _ _ h => by omega)
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub le_rfl le_rfl le_rfl) hfit1
          · by_cases hlt : W < 285817
            · have hshi48 : ent.shi ≤ 48 := by have := List.all_eq_true.mp caseII_shi_48 ent hent_mem; simp [ha2lw.1, hs42, Nat.ble_eq] at this; exact this
              obtain ⟨P⟩ := piece_of_lowWeight F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 (by omega) ⟨2, by decide⟩ (by change seedDegree (clsG 0 h0m) ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
              have hgt35 : ¬ ent.shi ≤ 35 := by omega
              have hgt41 : ¬ ent.shi ≤ 41 := by omega
              have hfeq : lwFee ⟨2, by decide⟩ = lwFeeFor ent.shi := by unfold lwFeeFor; rw [if_neg (by simpa [Nat.ble_eq] using hgt35), if_neg (by simpa [Nat.ble_eq] using hgt41), if_pos (by simpa [Nat.ble_eq] using hshi48)]
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub (le_of_eq hfeq) le_rfl le_rfl) hlw_fit
            · obtain ⟨P⟩ := piece_of_entryOk F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hEok hent_c.1.1.symm hent_c.1.2 hent_c.2 (fun _ h => by simp at h) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub le_rfl le_rfl le_rfl) hfit1
          · by_cases hlt : W < 285817
            · have hshi48 : ent.shi ≤ 48 := by have := List.all_eq_true.mp caseII_shi_48 ent hent_mem; simp [ha2lw.1, hs45, Nat.ble_eq] at this; exact this
              obtain ⟨P⟩ := piece_of_lowWeight F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 (by omega) ⟨2, by decide⟩ (by change seedDegree (clsG 0 h0m) ≤ 48; omega) (by simpa [lwThresh, W] using hlt)
              have hgt35 : ¬ ent.shi ≤ 35 := by omega
              have hgt41 : ¬ ent.shi ≤ 41 := by omega
              have hfeq : lwFee ⟨2, by decide⟩ = lwFeeFor ent.shi := by unfold lwFeeFor; rw [if_neg (by simpa [Nat.ble_eq] using hgt35), if_neg (by simpa [Nat.ble_eq] using hgt41), if_pos (by simpa [Nat.ble_eq] using hshi48)]
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub (le_of_eq hfeq) le_rfl le_rfl) hlw_fit
            · obtain ⟨P⟩ := piece_of_entryOk F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hEok hent_c.1.1.symm hent_c.1.2 hent_c.2 (fun _ h => by simp at h) (fun h => by cases h) (fun h => by cases h) (fun _ _ h => by omega) (fun _ _ h => by omega) (fun _ _ _ => by dsimp [W] at hlt; omega)
              exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub le_rfl le_rfl le_rfl) hfit1
        · have hf_lw : (ent.a == 2 && (ent.slo == 31 || ent.slo == 36 || ent.slo == 42 || ent.slo == 45)) = false := Bool.eq_false_iff.mpr ha2lw
          rw [hf_lw] at hEok
          obtain ⟨P⟩ := piece_of_entryOk F Crt lo hi noPoleBlock residues (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hEok hent_c.1.1.symm hent_c.1.2 hent_c.2 (fun _ h => by simp at h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          exact count_of_fitsAnyBookS2_pid ent.pid R lo81 hi noPoleBlock noPoleProd residues (P.mono hsub le_rfl le_rfl le_rfl) hfit1
      · -- CASE I-1: m = 1 and 1 <= smask <= 30!
        have hsm30 : smask ≤ 30 := by omega
        have ham1 : 1 ≤ 31 - smask := by omega
        have ham30 : 31 - smask ≤ 30 := by omega
        have hsm_mem : smask ∈ (List.range 30).map (· + 1) := List.mem_map.mpr ⟨smask - 1, List.mem_range.mpr (by omega), by omega⟩
        have hci1 := List.all_eq_true.mp caseI1_all_ok smask hsm_mem
        simp only [Bool.and_eq_true, List.all_eq_true] at hci1
        have hsm_iff : ∀ k : Fin 5, ((smask >>> k.val) &&& 1 = 1) ↔ (sd.hk k).isNonaff := fun k => by
          have h1 := hcls_na_bit k
          have hna_eq : nonaffMask part = smask := by
            have hlen1 : part = [smask] := by
              cases hp : part with
              | nil => rw [hp] at hpart_len; simp at hpart_len; omega
              | cons x xs =>
                cases xs with
                | nil =>
                  have : x = smask := by simp [smask, hp]
                  rw [this]
                | cons _ _ => rw [hp] at hpart_len; simp at hpart_len; omega
            rw [hlen1]; unfold nonaffMask; simp
          rw [hna_eq] at h1; exact h1
        have hcanon_sm : ∀ k : Fin 5, (sd.hk k).isNonaff → sd.canon k = clsG 0 h0m := fun k hna => by
          have hrk : (r k).val = 1 := by have := hr_le_m k; have hnz : (r k).val ≠ 0 := fun h => (hr0 k).mp h hna; omega
          exact hcanon_eq_cls 0 h0m k hrk
        have closeI1 : ∀ (hv dp : ℕ) (hhv : hv = smask → IsHeavy (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)))
            (hdp : dp = smask → IsDeep (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)))
            (hhv0 : hv = 0 ∨ hv = smask) (hdp0 : dp = 0 ∨ dp = smask)
            (iv : ChoiceRec)
            (hfit : (prunedProfs smask hv dp).any (fun p => choiceFitsProf smask p iv) = true)
            (hP1 : Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG 0 h0m)) iv.f1 iv.e1 iv.v1))
            (hP2 : iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG 0 h0m)) iv.f2 iv.e2 iv.v2)),
            Γ.card ≤ 274739400000000000 := by
          intro hv dp hhv hdp hhv0 hdp0 iv hfit hP1 hP2
          obtain ⟨pid, hpid_p, hcf⟩ := List.any_eq_true.mp hfit
          have hallo := prunedProfs_allowed hpid_p
          unfold profAllowedFor at hallo; simp only [Bool.and_eq_true, beq_iff_eq] at hallo
          obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid
            (fun k hk => (hsm_iff k).mp (bit_le_of_and hallo.1.1 k.val hk))
            (fun k hk => by
              rcases hhv0 with rfl | rfl
              · have h0 : profHvyMask pid = 0 := by simpa [Nat.and_zero] using hallo.1.2.symm
                rw [h0] at hk; simp at hk
              · have hna := (hsm_iff k).mp (bit_le_of_and hallo.1.2 k.val hk)
                rw [hcanon_sm k hna]; exact ⟨hna, hhv rfl⟩)
            (fun k hk => by
              rcases hdp0 with rfl | rfl
              · have h0 : profDpMask pid = 0 := by simpa [Nat.and_zero] using hallo.2.symm
                rw [h0] at hk; simp at hk
              · have hna := (hsm_iff k).mp (bit_le_of_and hallo.2 k.val hk)
                rw [hcanon_sm k hna]; exact ⟨hna, hdp rfl⟩)
          obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd smask (profKillMask pid)
            (fun k h0 => by
              intro hna; have h1 := (hsm_iff k).mpr hna
              have hor : ((smask ||| profKillMask pid) >>> k.val) &&& 1 = 1 := (lor_bit_iff smask (profKillMask pid) k.val).mpr (Or.inl h1)
              omega)
          have hsub : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆
              Γ.filter (fun γ => ∃ k : Fin 5, (((smask ||| profKillMask pid) >>> k.val) &&& 1) = 0 ∧ jetAt (sd.canon k) (M.label γ) (F.scalar γ) = 0) ∪ zeroSet F (clsG 0 h0m) := by
            intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
            obtain ⟨k', hkeep_k', heq⟩ := hR k; rw [heq] at hk0
            by_cases hna : (sd.hk k').isNonaff
            · rw [hcanon_sm k' hna] at hk0; exact mem_union_right _ (mem_filter.mpr ⟨hΓ, hk0⟩)
            · have hnot_sm : smask.testBit k'.val = false := by
                rw [testBit_eq_bit]
                cases h : ((smask >>> k'.val) &&& 1 == 1)
                · rfl
                · exact (hna ((hsm_iff k').mp (beq_iff_eq.mp h))).elim
              have hnot_km : (profKillMask pid).testBit k'.val = false := km_testBit_false (profKillMask pid) (profKillMask_le_15 pid) k' hkeep_k'
              have ht : (smask ||| profKillMask pid).testBit k'.val = false := by rw [Nat.testBit_lor, hnot_sm, hnot_km]; rfl
              rw [testBit_eq_bit] at ht
              have hlt : (((smask ||| profKillMask pid) >>> k'.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
              have hne1 : (((smask ||| profKillMask pid) >>> k'.val) &&& 1) ≠ 1 := fun h => by rw [h] at ht; cases ht
              have h0 : (((smask ||| profKillMask pid) >>> k'.val) &&& 1) = 0 := by omega
              exact mem_union_left _ (mem_filter.mpr ⟨hΓ, ⟨k', h0, hk0⟩⟩)
          unfold choiceFitsProf at hcf; simp only [Bool.or_eq_true, Bool.and_eq_true] at hcf
          rcases hcf with h1 | ⟨hh2, h2⟩
          · obtain ⟨P1⟩ := hP1
            exact count_of_fitsAnyBookS2_pid pid R lo81 hi noPoleBlock noPoleProd residues ((Paff.union P1).mono hsub le_rfl (by omega) (by omega)) h1
          · obtain ⟨P2⟩ := hP2 hh2
            exact count_of_fitsAnyBookS2_pid pid R lo81 hi noPoleBlock noPoleProd residues ((Paff.union P2).mono hsub le_rfl (by omega) (by omega)) h2
        have hsmax_am : seedDegree (clsG 0 h0m) ≤ smaxMask (31 - (31 - smask)) (jetDegree (clsG 0 h0m)) := by
          have : 31 - (31 - smask) = smask := by omega
          rw [this]; exact hsp.2.2.2.2.2.1
        by_cases hHvy : IsHeavy (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m))
        · obtain ⟨iv, hiv, ha135, hl135, hu135, _, hP1, hP2⟩ := choiceRec_of_heavy F Crt lo hi noPoleBlock residues
            (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
            (31 - smask) ham1 ham30 hsmax_am (clsAvoidsH 0 h0m)
          by_cases hDp : IsDeep (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m))
          · have hidp : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)) = true := (isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mpr hDp
            rw [hidp] at hiv
            have alternatives:=hci1.2 iv hiv
            rw [Bool.or_eq_true] at alternatives
            rcases alternatives with regular|special
            · exact closeI1 smask smask (fun _ => hHvy) (fun _ => hDp) (Or.inr rfl) (Or.inr rfl) iv regular hP1 hP2
            · exact close136 F Crt lo hi noPoleBlock noPoleProd residues sd smask hsm_iff hcanon_sm
                (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2
                hHvy hDp (clsAvoidsH 0 h0m) iv ha135 hl135 hu135 special hP1 hP2
          · have hidp : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m)) = false := by
              cases h : isDeepOf (jetDegree (clsG 0 h0m)) (seedDegree (clsG 0 h0m))
              · rfl
              · exact (hDp ((isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mp h)).elim
            rw [hidp] at hiv
            exact closeI1 smask 0 (fun _ => hHvy) (fun h => by omega) (Or.inr rfl) (Or.inl rfl) iv (hci1.1.2 iv hiv) hP1 hP2
        · obtain ⟨iv, hiv, _, _, _, _, hP1, hP2⟩ := choiceRec_of_light F Crt lo hi noPoleBlock residues
            (clsPhys 0 h0m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
            (31 - smask) ham1 ham30 hsmax_am (clsAvoidsH 0 h0m)
          exact closeI1 0 0 (fun h => by omega) (fun h => by omega) (Or.inl rfl) (Or.inl rfl) iv (hci1.1.1 iv hiv) hP1 hP2
    · -- CASE I-2: 2 <= m! ALL 171 PARTITIONS VIA PURE-INIT CaseI2Core.exists_prof_of_checkI2Cert!
      have hm2 : 2 ≤ m := by omega
      have hpart_mem : part ∈ allPartitions := rgs_mem_allPartitions (r 0) (r 1) (r 2) (r 3) (r 4) hrgs hm2
      have hsm_bds : ∀ sm ∈ part, 1 ≤ sm ∧ sm ≤ 30 := fun sm hsm => by
        have h := List.all_eq_true.mp (List.all_eq_true.mp allPartitions_sm_bounds part hpart_mem) sm hsm
        simpa only [Bool.and_eq_true, Nat.ble_eq] using h
      obtain ⟨hmask, hhm_lt, hHvyCls⟩ := mkBitmask m (fun i hi => IsHeavy (jetDegree (clsG i hi)) (seedDegree (clsG i hi)))
      obtain ⟨dmask, hdm_lt, hDpCls⟩ := mkBitmask m (fun i hi => IsDeep (jetDegree (clsG i hi)) (seedDegree (clsG i hi)))
      have hsub_dh : (dmask &&& hmask) = dmask := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        by_cases hj : j < m
        · cases hd : dmask.testBit j
          · simp
          · have hdj : IsDeep (jetDegree (clsG j hj)) (seedDegree (clsG j hj)) := (hDpCls j hj).mp (by rwa [← testBit_eq_bit])
            have hhj : IsHeavy (jetDegree (clsG j hj)) (seedDegree (clsG j hj)) := by unfold IsDeep at hdj; unfold IsHeavy; omega
            have hh : hmask.testBit j = true := by rw [testBit_eq_bit]; exact (hHvyCls j hj).mpr hhj
            simp [hh]
        · have hd0 := testBit_false_of_ge hdm_lt (Nat.le_of_not_lt hj); simp [hd0]
      -- Choose base ChoiceRec + weight-bound witness for each class i < m
      have hChoice_i : ∀ i (hi_m : i < m),
          let am := 31 - part[i]'(by omega)
          let ih := (((hmask >>> i) &&& 1) == 1)
          let idp := (((dmask >>> i) &&& 1) == 1)
          let base := if ih then heavyIvls am false false idp else lightPerA am false false
          ∃ iv ∈ base, iv.a = jetDegree (clsG i hi_m) ∧ iv.slo ≤ seedDegree (clsG i hi_m) ∧ seedDegree (clsG i hi_m) ≤ iv.shi ∧
            (iv.isLW = false → base.any (fun lw => lw.isLW && lw.a == iv.a && lw.slo == iv.slo && lw.shi == iv.shi) = true →
              (iv.a = 2 → iv.slo = 31 → 288872 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw) ∧
              (iv.a = 2 → iv.slo = 36 → 287581 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw) ∧
              (iv.a = 2 → (iv.slo = 42 ∨ iv.slo = 45) → 285817 ≤ RawPhysicalDegree.weight (131071 - M.overhead.toNat) (131071 - M.overhead.toNat - 1) (clsPhys i hi_m).raw)) ∧
            Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG i hi_m)) iv.f1 iv.e1 iv.v1) ∧
            (iv.has2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG i hi_m)) iv.f2 iv.e2 iv.v2)) := by
        intro i hi_m
        have hsp := clsSpec i hi_m
        obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
        have hsmax_i : seedDegree (clsG i hi_m) ≤ smaxMask (31 - (31 - part[i]'(by omega))) (jetDegree (clsG i hi_m)) := by
          have : 31 - (31 - part[i]'(by omega)) = part[i]'(by omega) := by omega
          rw [this]; exact hsp.2.2.2.2.2.1
        by_cases hHvy : IsHeavy (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m))
        · have hih : (((hmask >>> i) &&& 1) == 1) = true := (hHvyCls i hi_m).mpr hHvy
          have hidp_eq : (((dmask >>> i) &&& 1) == 1) = isDeepOf (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m)) := by
            cases h : isDeepOf (jetDegree (clsG i hi_m)) (seedDegree (clsG i hi_m))
            · cases h2 : (((dmask >>> i) &&& 1) == 1)
              · rfl
              · have hd := (hDpCls i hi_m).mp h2; rw [(isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mpr hd] at h; cases h
            · exact (hDpCls i hi_m).mpr ((isDeepOf_eq_true_iff hsp.2.2.1 hsp.2.2.2.1).mp h)
          dsimp only; rw [if_pos hih, hidp_eq]
          exact choiceRec_of_heavy F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
            hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
            (31 - part[i]'(by omega)) (by omega) (by omega) hsmax_i (clsAvoidsH i hi_m)
        · have hih : (((hmask >>> i) &&& 1) == 1) = false := by
            cases h : (((hmask >>> i) &&& 1) == 1)
            · rfl
            · exact (hHvy ((hHvyCls i hi_m).mp h)).elim
          dsimp only; rw [hih]; simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨iv, hiv, ha, hslo, hshi, hnot2, hP1, hP2⟩ := choiceRec_of_light F Crt lo hi noPoleBlock residues (clsPhys i hi_m)
            hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 hHvy
            (31 - part[i]'(by omega)) (by omega) (by omega) hsmax_i (clsAvoidsH i hi_m)
          exact ⟨iv, hiv, ha, hslo, hshi, fun hnlw _ => ⟨fun ha2 hs => (hnot2 hnlw ⟨ha2, Or.inl hs⟩).elim, fun ha2 hs => (hnot2 hnlw ⟨ha2, Or.inr (Or.inl hs)⟩).elim, fun ha2 hs => (hnot2 hnlw ⟨ha2, Or.inr (Or.inr hs)⟩).elim⟩, hP1, hP2⟩
      let xOf : ∀ i, i < m → ChoiceRec := fun i hi_m => Classical.choose (hChoice_i i hi_m)
      have hxSpec := fun i hi_m => Classical.choose_spec (hChoice_i i hi_m)
      let mkF : ∀ i, i < m → FastIvl := fun i hi_m =>
        let am := 31 - part[i]'(by omega)
        let ih := (((hmask >>> i) &&& 1) == 1)
        let idp := (((dmask >>> i) &&& 1) == 1)
        if ih then
          let base := heavyIvls am false false idp
          let d10 := if (heavyIvls am true false idp).isEmpty then base else heavyIvls am true false idp
          let d01 := if (heavyIvls am false true idp).isEmpty then base else heavyIvls am false true idp
          let d11 := if (heavyIvls am true true idp).isEmpty then base else heavyIvls am true true idp
          mkFastIvl (xOf i hi_m) d10 d01 d11
        else
          let base := lightPerA am false false
          let d10 := if (lightPerA am true false).isEmpty then base else lightPerA am true false
          let d01 := if (lightPerA am false true).isEmpty then base else lightPerA am false true
          let d11 := if (lightPerA am true true).isEmpty then base else lightPerA am true true
          mkFastIvl (xOf i hi_m) d10 d01 d11
      let fxs : List FastIvl := (List.range m).attach.map (fun ⟨i, hi⟩ => Partner88.boost (nonaffMask part) (slotsMaskOf part dmask) (31 - part[i]'(by have := List.mem_range.mp hi; omega)) (mkF i (List.mem_range.mp hi)))
      have hfxlen : fxs.length = m := by simp [fxs]
      have hfxs_get : ∀ i (hi_m : i < m), fxs[i]'(by omega) = Partner88.boost (nonaffMask part) (slotsMaskOf part dmask) (31 - part[i]'(by omega)) (mkF i hi_m) := fun i hi_m => by simp [fxs]
      have hmkF_a : ∀ i (hi_m : i < m), (mkF i hi_m).a = (xOf i hi_m).a ∧ (mkF i hi_m).slo = (xOf i hi_m).slo := fun i hi_m => by
        dsimp only [mkF]
        by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
        · rw [ite_eq_left hih]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right hih]; exact ⟨rfl, rfl⟩
      -- Verify fxs[i] ∈ (partCur part hmask dmask)[i] via fastLight_eq & fastHeavy_eq!
      have hfxs_mem : ∀ i (h1 : i < fxs.length) (h2 : i < (partCur part hmask dmask).length), fxs[i]'h1 ∈ (partCur part hmask dmask)[i]'h2 := by
        intro i h1 h2
        have hi_m : i < m := by omega
        rw [hfxs_get i hi_m]
        have hcur_get : (partCur part hmask dmask)[i]'h2 = (if Nat.beq (Nat.land (Nat.shiftRight hmask i) 1) 1 then fastHeavy (31 - part[i]'(by omega)) (Nat.beq (Nat.land (Nat.shiftRight dmask i) 1) 1) else fastLight (31 - part[i]'(by omega))).map (Partner88.boost (nonaffMask part) (slotsMaskOf part dmask) (31 - part[i]'(by omega))) := by
          simp [partCur]
        rw [hcur_get]
        apply List.mem_map_of_mem
        obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
        have ham_m : 31 - part[i]'(by omega) ∈ (List.range 30).map (· + 1) := List.mem_map.mpr ⟨31 - part[i]'(by omega) - 1, List.mem_range.mpr (by omega), by omega⟩
        have hxmem := (hxSpec i hi_m).1
        dsimp only [mkF]
        by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
        · have hih' : Nat.beq (Nat.land (Nat.shiftRight hmask i) 1) 1 = true := hih
          rw [ite_eq_left hih, ite_eq_left hih']
          have hxm := mem_ite_true hih hxmem
          have hfeq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp fastHeavy_eq _ ham_m) (((dmask >>> i) &&& 1) == 1) (by cases (((dmask >>> i) &&& 1) == 1) <;> simp))
          change fastHeavy (31 - part[i]'(by omega)) (Nat.beq (Nat.land (Nat.shiftRight dmask i) 1) 1) = _ at hfeq
          rw [hfeq]; exact List.mem_map_of_mem hxm
        · have hih' : Nat.beq (Nat.land (Nat.shiftRight hmask i) 1) 1 = false := Bool.eq_false_iff.mpr hih
          simp only [ite_eq_right hih, hih', Bool.false_eq_true, ↓reduceIte]
          have hxm := mem_ite_false hih hxmem
          have hfeq := beq_iff_eq.mp (List.all_eq_true.mp fastLight_eq _ ham_m)
          rw [hfeq]; exact List.mem_map_of_mem hxm
      -- Build badW and badD bitmasks + independence via PairBanks.avoiding_W90 & avoiding_D90!
      obtain ⟨badW, hWlt, hWiff⟩ := mkBitmask m (fun i hi_m =>
        ¬ ∃ Q ∈ evaluated Crt (word M) (bankW90 (jetDegree (clsG i hi_m))).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree (clsG i hi_m))).shape 179497 M.overhead.toNat resWDeep - 1), ¬ clsG i hi_m ∣ Q)
      obtain ⟨badD, hDlt, hDiff⟩ := mkBitmask m (fun i hi_m =>
        ¬ ∃ Q ∈ evaluated Crt (word M) (bankD90 (jetDegree (clsG i hi_m))).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree (clsG i hi_m))).shape 179497 M.overhead.toNat resDDeep - 1), ¬ clsG i hi_m ∣ Q)
      have hWind : ∀ i j (hi_x : i < fxs.length) (hj_x : j < fxs.length), i ≠ j →
          pairEdge5B (fxs[i]'hi_x).a (fxs[i]'hi_x).slo (fxs[j]'hj_x).a (fxs[j]'hj_x).slo = true →
          ¬ (badW.testBit i = true ∧ badW.testBit j = true) := by
        intro i j hi_x hj_x hne hedge ⟨hbi, hbj⟩
        have him : i < m := by omega
        have hjm : j < m := by omega
        have hnoi := (hWiff i him).mp (by rwa [← testBit_eq_bit])
        have hnoj := (hWiff j hjm).mp (by rwa [← testBit_eq_bit])
        have si := clsSpec i him; have sj := clsSpec j hjm
        have hxi := hxSpec i him; have hxj := hxSpec j hjm
        rw [hfxs_get i him, hfxs_get j hjm] at hedge
        dsimp only [Partner88.boost] at hedge
        rw [(hmkF_a i him).1, (hmkF_a i him).2, (hmkF_a j hjm).1, (hmkF_a j hjm).2] at hedge
        have hpe : PairEdge5 (jetDegree (clsG i him)) (seedDegree (clsG i him)) (jetDegree (clsG j hjm)) (seedDegree (clsG j hjm)) := by
          rw [← hxi.2.1, ← hxj.2.1]; exact pairEdge5_mono hxi.2.2.1 hxj.2.2.1 (pairEdge5_of_B hedge)
        rcases avoiding_W90 lo hi Crt (word M) (clsPhys i him) (clsPhys j hjm)
          si.1.irreducible sj.1.irreducible (isRelPrime_of_not_associated si.1 sj.1 (clsNotAssoc i him j hjm hne))
          (by omega) (by omega) (usesSeed_of_sd1 si.2.2.2.2.1) (usesSeed_of_sd1 sj.2.2.2.2.1)
          si.2.2.2.2.2.2 sj.2.2.2.2.2.2 (by omega) (by omega) hpe with h1 | h2
        · exact hnoi h1
        · exact hnoj h2
      have hDind : ∀ i j (hi_x : i < fxs.length) (hj_x : j < fxs.length), i ≠ j →
          pairEdge5BD (fxs[i]'hi_x).a (fxs[i]'hi_x).slo (fxs[j]'hj_x).a (fxs[j]'hj_x).slo = true →
          ¬ (badD.testBit i = true ∧ badD.testBit j = true) := by
        intro i j hi_x hj_x hne hedge ⟨hbi, hbj⟩
        have him : i < m := by omega
        have hjm : j < m := by omega
        have hnoi := (hDiff i him).mp (by rwa [← testBit_eq_bit])
        have hnoj := (hDiff j hjm).mp (by rwa [← testBit_eq_bit])
        have si := clsSpec i him; have sj := clsSpec j hjm
        have hxi := hxSpec i him; have hxj := hxSpec j hjm
        rw [hfxs_get i him, hfxs_get j hjm] at hedge
        dsimp only [Partner88.boost] at hedge
        rw [(hmkF_a i him).1, (hmkF_a i him).2, (hmkF_a j hjm).1, (hmkF_a j hjm).2] at hedge
        have hpe : PairEdge5D (jetDegree (clsG i him)) (seedDegree (clsG i him)) (jetDegree (clsG j hjm)) (seedDegree (clsG j hjm)) := by
          rw [← hxi.2.1, ← hxj.2.1]; exact pairEdge5D_mono hxi.2.2.1 hxj.2.2.1 (pairEdge5D_of_B hedge)
        rcases avoiding_D90 lo hi Crt (word M) (clsPhys i him) (clsPhys j hjm)
          si.1.irreducible sj.1.irreducible (isRelPrime_of_not_associated si.1 sj.1 (clsNotAssoc i him j hjm hne))
          (by omega) (by omega) (usesSeed_of_sd1 si.2.2.2.2.1) (usesSeed_of_sd1 sj.2.2.2.2.1)
          si.2.2.2.2.2.2 sj.2.2.2.2.2.2 (by omega) (by omega) hpe with h1 | h2
        · exact hnoi h1
        · exact hnoj h2
      -- Apply pure-Init CaseI2Certs theorem + exists_prof_of_checkI2Cert!
      obtain ⟨entries, hentries_ok⟩ := part_cert_ok part hpart_mem
      unfold checkPartCerts at hentries_ok
      have hlim_h : hmask < Nat.shiftLeft 1 part.length := by simp [Nat.shiftLeft_eq, hpart_len, hhm_lt]
      have hlim_d : dmask < Nat.shiftLeft 1 part.length := by simp [Nat.shiftLeft_eq, hpart_len, hdm_lt]
      have hchk0 := List.all_eq_true.mp (List.all_eq_true.mp hentries_ok hmask (List.mem_range.mpr hlim_h)) dmask (List.mem_range.mpr hlim_d)
      have hdh_b : Nat.beq (Nat.land dmask hmask) dmask = true := Nat.beq_eq.mpr hsub_dh
      rw [hdh_b] at hchk0; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk0
      cases hfind : entries.find? (fun e => Nat.beq e.1 hmask && Nat.beq e.2.1 dmask) with
      | none => rw [hfind] at hchk0; cases hchk0
      | some e =>
        rw [hfind] at hchk0
        obtain ⟨pIdx, hpIdx, fW5, fD5, cmask, hWgood, hDgood, heval⟩ :=
          exists_prof_of_checkI2Cert hchk0 fxs (by simp [partCur, hpart_len, hfxlen]) hfxs_mem badW badD
            (fun j hj => testBit_false_of_ge hWlt (by omega)) (fun j hj => testBit_false_of_ge hDlt (by omega)) hWind hDind
        -- Map pIdx back to pid ∈ prunedProfs sm hv dp by definition.
        let sm := nonaffMask part
        let hv := slotsMaskOf part hmask
        let dp := slotsMaskOf part dmask
        have hfp_eq : fastProfs sm hv dp = (prunedProfs sm hv dp).map (mkFastProf sm) := rfl
        have hpIdx' : pIdx < (prunedProfs sm hv dp).length := by rw [hfp_eq, List.length_map] at hpIdx; exact hpIdx
        let pid : ProfId := (prunedProfs sm hv dp)[pIdx]'hpIdx'
        have hfp_get : (fastProfs sm hv dp)[pIdx]'hpIdx = mkFastProf sm pid := by
          simp only [hfp_eq, List.getElem_map, pid]
        rw [hfp_get, ← booksS2_eq] at heval
        -- Build Rows (profOf pid) F Crt!
        have hallo := prunedProfs_allowed (List.getElem_mem hpIdx')
        unfold profAllowedFor at hallo; simp only [Bool.and_eq_true, beq_iff_eq] at hallo
        have hslots_bit : ∀ (mask : ℕ) (k : Fin 5), ((slotsMaskOf part mask >>> k.val) &&& 1 = 1) ↔
            ∃ i, i < m ∧ (r k).val = i + 1 ∧ (((mask >>> i) &&& 1) == 1) = true := by
          intro mask k
          unfold slotsMaskOf; rw [foldl_slots_bit]
          simp only [Nat.zero_shiftRight, Nat.zero_and, zero_ne_one, false_or]
          constructor
          · rintro ⟨⟨x, i⟩, hmem_z, hb, hbit⟩
            obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem_z
            have hjm : j < m := by simp [hpart_len] at hj; omega
            have hi_eq : i = j := by have := congrArg Prod.snd heq; simpa using this.symm
            have hx_eq : x = part[j]'(by omega) := by have := congrArg Prod.fst heq; simpa using this.symm
            rw [hi_eq] at hb; rw [hx_eq] at hbit
            exact ⟨j, hjm, (hpart_bit j hjm k).mp hbit, hb⟩
          · rintro ⟨i, hi_m, hrk, hb⟩
            refine ⟨(part[i]'(by omega), i), ?_, hb, (hpart_bit i hi_m k).mpr hrk⟩
            have hj : i < (part.zip (List.range part.length)).length := by simp [hpart_len, hi_m]
            have hget : (part.zip (List.range part.length))[i]'hj = (part[i]'(by omega), i) := by simp
            rw [← hget]; exact List.getElem_mem hj
        obtain ⟨R, hR⟩ := buildRows_general F Crt lo hi noPoleBlock residues sd pid
          (fun k hk => (hcls_na_bit k).mp (bit_le_of_and hallo.1.1 k.val hk))
          (fun k hk => by
            obtain ⟨i, hi_m, hrk, hb⟩ := (hslots_bit hmask k).mp (bit_le_of_and hallo.1.2 k.val hk)
            have hna : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
            rw [hcanon_eq_cls i hi_m k hrk]; exact ⟨hna, (hHvyCls i hi_m).mp hb⟩)
          (fun k hk => by
            obtain ⟨i, hi_m, hrk, hb⟩ := (hslots_bit dmask k).mp (bit_le_of_and hallo.2 k.val hk)
            have hna : (sd.hk k).isNonaff := by by_contra hno; have := (hr0 k).mpr hno; omega
            rw [hcanon_eq_cls i hi_m k hrk]; exact ⟨hna, (hDpCls i hi_m).mp hb⟩)
        -- Affine piece for slots outside (sm ||| km)
        obtain ⟨Paff⟩ := affine_piece_of_mask F Crt lo hi noPoleBlock residues sd sm (profKillMask pid)
          (fun k h0 => by
            intro hna; have h1 := (hcls_na_bit k).mpr hna
            have hor : ((sm ||| profKillMask pid) >>> k.val) &&& 1 = 1 := (lor_bit_iff sm (profKillMask pid) k.val).mpr (Or.inl h1)
            omega)
        -- Build Ts = [zeroSet F (clsG 0), ..., zeroSet F (clsG (m-1))] and verify per-class NormalPiece!
        let Ts : List (Finset K) := (List.range m).attach.map (fun ⟨i, hi⟩ => zeroSet F (clsG i (List.mem_range.mp hi)))
        have hTlen : Ts.length = m := by simp [Ts]
        have hTs_get : ∀ i (hi_m : i < m), Ts[i]'(by omega) = zeroSet F (clsG i hi_m) := fun i hi_m => by simp [Ts]
        have hPiece_cls : ∀ i (hp : i < part.length) (hx : i < fxs.length) (ht : i < Ts.length),
            Nat.land (part[i]'hp) (Nat.sub 31 (mkFastProf sm pid).km) ≠ 0 →
            let gw := Nat.beq (Nat.land (Nat.shiftRight fW5 i) 1) 0
            let gd := Nat.beq (Nat.land (Nat.shiftRight fD5 i) 1) 0
            let bp := pickIvl4 gw gd (fxs[i]'hx)
            Nonempty (NormalPiece F Crt terminalShape (Ts[i]'ht) bp.b1.f bp.b1.e bp.b1.v) ∧
            (bp.h2 = true → Nonempty (NormalPiece F Crt terminalShape (Ts[i]'ht) bp.b2.f bp.b2.e bp.b2.v)) := by
          intro i hp hx ht _
          have hi_m : i < m := by omega
          rw [hTs_get i hi_m, hfxs_get i hi_m]
          dsimp only
          set gw : Bool := Nat.beq (Nat.land (Nat.shiftRight fW5 i) 1) 0
          set gd : Bool := Nat.beq (Nat.land (Nat.shiftRight fD5 i) 1) 0
          have hWD_i : gw = true → ∃ Q ∈ evaluated Crt (word M) (bankW90 (jetDegree (clsG i hi_m))).shape (Lower6960.HelperSource.cutoffCount (bankW90 (jetDegree (clsG i hi_m))).shape 179497 M.overhead.toNat resWDeep - 1), ¬ clsG i hi_m ∣ Q := by
            intro hgw; have h0 := hWgood i (by omega) (Nat.beq_eq.mp hgw)
            by_contra hno; have h1 := (hWiff i hi_m).mpr hno; rw [← testBit_eq_bit] at h1; rw [h0] at h1; cases h1
          have hDD_i : gd = true → ∃ Q ∈ evaluated Crt (word M) (bankD90 (jetDegree (clsG i hi_m))).shape (Lower6960.HelperSource.cutoffCount (bankD90 (jetDegree (clsG i hi_m))).shape 179497 M.overhead.toNat resDDeep - 1), ¬ clsG i hi_m ∣ Q := by
            intro hgd; have h0 := hDgood i (by omega) (Nat.beq_eq.mp hgd)
            by_contra hno; have h1 := (hDiff i hi_m).mpr hno; rw [← testBit_eq_bit] at h1; rw [h0] at h1; cases h1
          have hsp := clsSpec i hi_m
          have hxi := hxSpec i hi_m
          obtain ⟨hsm1, hsm30⟩ := hsm_bds (part[i]'(by omega)) (List.getElem_mem (by omega))
          have available : Partner88.Available Crt (word M) (clsG i hi_m) (31 - part[i]'(by omega)) :=
            fun k hx => clsAvoidsH i hi_m k (Nat.beq_eq.mp hx)
          have partners : Partner88.Partners Crt (word M) (clsG i hi_m) sm dp (31 - part[i]'(by omega)) := by
            intro k h1 h2
            have na : (hk k).isNonaff := (hcls_na_bit k).mp (Nat.beq_eq.mp h1)
            have nz : (r k).val ≠ 0 := fun e => (hr0 k).mp e na
            let j := (r k).val - 1
            have hj : j < m := by have := hr_le_m k; unfold j; omega
            have jx : (r k).val = j + 1 := by unfold j; omega
            have hx : ((part[i]'(by omega) >>> k.val) &&& 1) = 0 :=
              bit31_comp_zero _ (hsm30.trans (by decide)) k (Nat.beq_eq.mp h2)
            have hne : i ≠ j := by
              intro e
              have pass := (hpart_bit i hi_m k).mpr (jx.trans (by rw [e]))
              omega
            have comm : PrefixRows.Common (helperSub Crt (word M) k) (clsG j hj) := by
              rw [← hcanon_eq_cls j hj k jx]
              have hco := sd.hcanon k
              change (sd.hk k).isNonaff at na
              cases ek : sd.hk k <;> rw [ek] at na hco
              · exact (show False from na).elim
              · exact (show False from na).elim
              · exact hco
            have sj := clsSpec j hj
            refine ⟨clsG j hj, ⟨⟨clsPhys i hi_m, clsPhys j hj, hsp.1.irreducible, sj.1.irreducible,
              isRelPrime_of_not_associated hsp.1 sj.1 (clsNotAssoc i hi_m j hj hne),
              (by omega), (by omega), usesSeed_of_sd1 hsp.2.2.2.2.1, usesSeed_of_sd1 sj.2.2.2.2.1,
              hsp.2.2.2.2.2.2, sj.2.2.2.2.2.2, sj.2.2.1, sj.2.2.2.2.1, comm.2.2.2⟩⟩, ?_⟩
            intro hm
            obtain ⟨l,hl,e,t⟩ := (hslots_bit dmask k).mp (Nat.beq_eq.mp hm)
            obtain rfl : l = j := by omega
            exact (hDpCls j hj).mp t
          have hmx : (mkF i hi_m).shi = (xOf i hi_m).shi := by
            dsimp only [mkF]
            split <;> rfl
          refine Partner88.improve F Crt lo hi noPoleBlock residues hsp.1 hsp.2.1 available partners (mkF i hi_m)
            ((hmkF_a i hi_m).1.trans hxi.2.1)
            (by rw [(hmkF_a i hi_m).2]; exact hxi.2.2.1)
            (by rw [hmx]; exact hxi.2.2.2.1) gw gd ?_
          unfold Partner88.Both Partner88.Paid
          by_cases hxlw : (xOf i hi_m).isLW = true
          · have hbp_eq : pickIvl4 gw gd (mkF i hi_m) = (xOf i hi_m).toBoxPair := by
              dsimp only [mkF]
              by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
              · rw [ite_eq_left hih]; exact pickIvl4_mkFastIvl_lw gw gd _ _ _ _ hxlw
              · rw [ite_eq_right hih]; exact pickIvl4_mkFastIvl_lw gw gd _ _ _ _ hxlw
            rw [hbp_eq]; exact ⟨hxi.2.2.2.2.2.1, hxi.2.2.2.2.2.2⟩
          · have hx_nlw : (xOf i hi_m).isLW = false := Bool.eq_false_iff.mpr hxlw
            have hW_x := hxi.2.2.2.2.1 hx_nlw
            have hdo : ∀ (dst : List ChoiceRec) (uW uD : Bool), (uW = true → gw = true) → (uD = true → gd = true) →
                (∀ x ∈ dst, choiceRecOk (31 - part[i]'(by omega)) uW uD (dst.any (fun lw => lw.isLW && lw.a == x.a && lw.slo == x.slo && lw.shi == x.shi)) x = true) →
                (∀ d ∈ dst, !d.isLW = true → d.a = (xOf i hi_m).a → d.slo ≤ (xOf i hi_m).slo → (xOf i hi_m).shi ≤ d.shi →
                  dst.any (fun lw => lw.isLW && lw.a == d.a && lw.slo == d.slo && lw.shi == d.shi) = true →
                  (xOf i hi_m).slo = d.slo ∧ (if (((hmask >>> i) &&& 1) == 1) then heavyIvls (31 - part[i]'(by omega)) false false (((dmask >>> i) &&& 1) == 1) else lightPerA (31 - part[i]'(by omega)) false false).any (fun lw => lw.isLW && lw.a == (xOf i hi_m).a && lw.slo == (xOf i hi_m).slo && lw.shi == (xOf i hi_m).shi) = true) →
                let bp := bestMatchBP (xOf i hi_m) dst
                Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG i hi_m)) bp.b1.f bp.b1.e bp.b1.v) ∧
                (bp.h2 = true → Nonempty (NormalPiece F Crt terminalShape (zeroSet F (clsG i hi_m)) bp.b2.f bp.b2.e bp.b2.v)) := by
              intro dst uW uD huW huD hdst_ok hlw_bridge
              rcases bestMatchBP_spec (xOf i hi_m) dst with heq | ⟨d, hd_m, hd_nlw, hda, hdslo, hdshi, heq⟩
              · rw [heq]; exact ⟨hxi.2.2.2.2.2.1, hxi.2.2.2.2.2.2⟩
              · rw [heq]
                have hx_a : (xOf i hi_m).a = jetDegree (clsG i hi_m) := hxi.2.1
                have hx_slo : (xOf i hi_m).slo ≤ seedDegree (clsG i hi_m) := hxi.2.2.1
                have hx_shi : seedDegree (clsG i hi_m) ≤ (xOf i hi_m).shi := hxi.2.2.2.1
                exact piece_of_choiceRec_direct F Crt lo hi noPoleBlock residues (clsPhys i hi_m) hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2 (hdst_ok d hd_m) (by simpa using hd_nlw) (hx_a.symm.trans hda.symm) (hdslo.trans hx_slo) (hx_shi.trans hdshi) (clsAvoidsH i hi_m) (fun h => hWD_i (huW h)) (fun h => hDD_i (huD h)) (fun has ha2 hs => let hb := hlw_bridge d hd_m hd_nlw hda hdslo hdshi has; (hW_x hb.2).1 (hda.symm.trans ha2) (hb.1.trans hs)) (fun has ha2 hs => let hb := hlw_bridge d hd_m hd_nlw hda hdslo hdshi has; (hW_x hb.2).2.1 (hda.symm.trans ha2) (hb.1.trans hs)) (fun has ha2 hs => let hb := hlw_bridge d hd_m hd_nlw hda hdslo hdshi has; (hW_x hb.2).2.2 (hda.symm.trans ha2) (by rw [hb.1]; exact hs))
            have ham_m : 31 - part[i]'(by omega) ∈ (List.range 30).map (· + 1) := List.mem_map.mpr ⟨31 - part[i]'(by omega) - 1, List.mem_range.mpr (by omega), by omega⟩
            have hLight_ok : ∀ (uW uD : Bool), (lightPerA (31 - part[i]'(by omega)) uW uD).isEmpty = false →
                ∀ x ∈ lightPerA (31 - part[i]'(by omega)) uW uD, choiceRecOk (31 - part[i]'(by omega)) uW uD ((lightPerA (31 - part[i]'(by omega)) uW uD).any (fun lw => lw.isLW && lw.a == x.a && lw.slo == x.slo && lw.shi == x.shi)) x = true := by
              intro uW uD hne
              have hk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_all_ok _ ham_m) uW (by simp)) uD (by simp)
              rw [hne] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk; unfold lightKeyOk at hk
              exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hk).1
            have hHeavy_ok : ∀ (uW uD idp : Bool), (heavyIvls (31 - part[i]'(by omega)) uW uD idp).isEmpty = false →
                ∀ x ∈ heavyIvls (31 - part[i]'(by omega)) uW uD idp, choiceRecOk (31 - part[i]'(by omega)) uW uD ((heavyIvls (31 - part[i]'(by omega)) uW uD idp).any (fun lw => lw.isLW && lw.a == x.a && lw.slo == x.slo && lw.shi == x.shi)) x = true := by
              intro uW uD idp hne
              have hk := heavy_all_ok (31 - part[i]'(by omega)) uW uD idp (by omega) (by omega) hne
              unfold heavyKeyOk at hk; exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hk).1
            have hHvy_bridge : ∀ (hih : (((hmask >>> i) &&& 1) == 1) = true) (uW uD : Bool),
                ∀ d ∈ heavyIvls (31 - part[i]'(by omega)) uW uD (((dmask >>> i) &&& 1) == 1), !d.isLW = true → d.a = (xOf i hi_m).a → d.slo ≤ (xOf i hi_m).slo → (xOf i hi_m).shi ≤ d.shi →
                  (heavyIvls (31 - part[i]'(by omega)) uW uD (((dmask >>> i) &&& 1) == 1)).any (fun lw => lw.isLW && lw.a == d.a && lw.slo == d.slo && lw.shi == d.shi) = true →
                  (xOf i hi_m).slo = d.slo ∧ (if (((hmask >>> i) &&& 1) == 1) then heavyIvls (31 - part[i]'(by omega)) false false (((dmask >>> i) &&& 1) == 1) else lightPerA (31 - part[i]'(by omega)) false false).any (fun lw => lw.isLW && lw.a == (xOf i hi_m).a && lw.slo == (xOf i hi_m).slo && lw.shi == (xOf i hi_m).shi) = true := by
              intro hih uW uD d hd_m hd_nlw hda hdslo hdshi hhas
              rw [ite_eq_left hih]
              have hxm : xOf i hi_m ∈ heavyIvls (31 - part[i]'(by omega)) false false (((dmask >>> i) &&& 1) == 1) := mem_ite_true hih hxi.1
              have hu0 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp up_lw_imp_base_lw _ ham_m) (((dmask >>> i) &&& 1) == 1) (by cases (((dmask >>> i) &&& 1) == 1) <;> simp)) uW (by cases uW <;> simp)) uD (by cases uD <;> simp)) _ hxm
              rw [hx_nlw, Bool.false_or] at hu0
              have hu := List.all_eq_true.mp hu0 d hd_m
              have hd_f : d.isLW = false := by simpa using hd_nlw
              have h1 : (d.isLW == false && d.a == (xOf i hi_m).a && Nat.ble d.slo (xOf i hi_m).slo && Nat.ble (xOf i hi_m).shi d.shi) = true := by simp [hd_f, hda, Nat.ble_eq, hdslo, hdshi]
              simp only [h1, hhas, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hu
              exact hu
            have hLgt_bridge : ∀ (uW uD : Bool),
                ∀ d ∈ lightPerA (31 - part[i]'(by omega)) uW uD, !d.isLW = true → d.a = (xOf i hi_m).a → d.slo ≤ (xOf i hi_m).slo → (xOf i hi_m).shi ≤ d.shi →
                  (lightPerA (31 - part[i]'(by omega)) uW uD).any (fun lw => lw.isLW && lw.a == d.a && lw.slo == d.slo && lw.shi == d.shi) = true →
                  (xOf i hi_m).slo = d.slo ∧ (if (((hmask >>> i) &&& 1) == 1) then heavyIvls (31 - part[i]'(by omega)) false false (((dmask >>> i) &&& 1) == 1) else lightPerA (31 - part[i]'(by omega)) false false).any (fun lw => lw.isLW && lw.a == (xOf i hi_m).a && lw.slo == (xOf i hi_m).slo && lw.shi == (xOf i hi_m).shi) = true := by
              intro uW uD d _ _ _ _ _ hhas
              obtain ⟨lw, hlw_m, hlw_c⟩ := List.any_eq_true.mp hhas
              have hno := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp light_no_lw _ ham_m) uW (by simp)) uD (by simp)) lw hlw_m
              simp only [Bool.and_eq_true] at hlw_c; rw [hlw_c.1.1.1] at hno; cases hno
            dsimp only [mkF]; by_cases hih : (((hmask >>> i) &&& 1) == 1) = true
            · rw [ite_eq_left hih]
              cases hgw : gw <;> cases hgd : gd
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false]; exact ⟨hxi.2.2.2.2.2.1, hxi.2.2.2.2.2.2⟩
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false, Bool.cond_true]
                by_cases he : (heavyIvls (31 - part[i]'(by omega)) false true (((dmask >>> i) &&& 1) == 1)).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hHeavy_ok false false _ (list_not_isEmpty_of_mem (mem_ite_true hih hxi.1))) (hHvy_bridge hih false false)
                · rw [ite_eq_right he]; exact hdo _ false true (fun h => by cases h) (fun _ => hgd) (hHeavy_ok false true _ (Bool.eq_false_iff.mpr he)) (hHvy_bridge hih false true)
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false, Bool.cond_true]
                by_cases he : (heavyIvls (31 - part[i]'(by omega)) true false (((dmask >>> i) &&& 1) == 1)).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hHeavy_ok false false _ (list_not_isEmpty_of_mem (mem_ite_true hih hxi.1))) (hHvy_bridge hih false false)
                · rw [ite_eq_right he]; exact hdo _ true false (fun _ => hgw) (fun h => by cases h) (hHeavy_ok true false _ (Bool.eq_false_iff.mpr he)) (hHvy_bridge hih true false)
              · simp only [pickIvl4, mkFastIvl, Bool.cond_true]
                by_cases he : (heavyIvls (31 - part[i]'(by omega)) true true (((dmask >>> i) &&& 1) == 1)).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hHeavy_ok false false _ (list_not_isEmpty_of_mem (mem_ite_true hih hxi.1))) (hHvy_bridge hih false false)
                · rw [ite_eq_right he]; exact hdo _ true true (fun _ => hgw) (fun _ => hgd) (hHeavy_ok true true _ (Bool.eq_false_iff.mpr he)) (hHvy_bridge hih true true)
            · rw [ite_eq_right hih]
              cases hgw : gw <;> cases hgd : gd
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false]; exact ⟨hxi.2.2.2.2.2.1, hxi.2.2.2.2.2.2⟩
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false, Bool.cond_true]
                by_cases he : (lightPerA (31 - part[i]'(by omega)) false true).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hLight_ok false false (list_not_isEmpty_of_mem (mem_ite_false hih hxi.1))) (hLgt_bridge false false)
                · rw [ite_eq_right he]; exact hdo _ false true (fun h => by cases h) (fun _ => hgd) (hLight_ok false true (Bool.eq_false_iff.mpr he)) (hLgt_bridge false true)
              · simp only [pickIvl4, mkFastIvl, Bool.cond_false, Bool.cond_true]
                by_cases he : (lightPerA (31 - part[i]'(by omega)) true false).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hLight_ok false false (list_not_isEmpty_of_mem (mem_ite_false hih hxi.1))) (hLgt_bridge false false)
                · rw [ite_eq_right he]; exact hdo _ true false (fun _ => hgw) (fun h => by cases h) (hLight_ok true false (Bool.eq_false_iff.mpr he)) (hLgt_bridge true false)
              · simp only [pickIvl4, mkFastIvl, Bool.cond_true]
                by_cases he : (lightPerA (31 - part[i]'(by omega)) true true).isEmpty = true
                · rw [ite_eq_left he]; exact hdo _ false false (fun h => by cases h) (fun h => by cases h) (hLight_ok false false (list_not_isEmpty_of_mem (mem_ite_false hih hxi.1))) (hLgt_bridge false false)
                · rw [ite_eq_right he]; exact hdo _ true true (fun _ => hgw) (fun _ => hgd) (hLight_ok true true (Bool.eq_false_iff.mpr he)) (hLgt_bridge true true)
        -- Merge Paff + all kept classes via concreteEval_go_merge!
        obtain ⟨fT, eT, vT, Ttot, hsubA, hsubR, ⟨Ptot⟩, hfitT⟩ :=
          concreteEval_go_merge F Crt (mkFastProf sm pid) (Nat.sub 31 (mkFastProf sm pid).km)
            part fxs Ts (by omega) (by omega) fW5 fD5 cmask _ (affFeeMask sm (profKillMask pid)) 0 0 Paff hPiece_cls heval
        have hsub_final : Γ.filter (fun γ => ∃ k : Fin 5, jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0) ⊆ Ttot := by
          intro γ hγ; obtain ⟨hΓ, ⟨k, hk0⟩⟩ := mem_filter.mp hγ
          obtain ⟨k', hkeep_k', heq⟩ := hR k; rw [heq] at hk0
          by_cases hna : (sd.hk k').isNonaff
          · have hnz : (r k').val ≠ 0 := fun h => (hr0 k').mp h hna
            have hi_m : (r k').val - 1 < m := by have := hr_le_m k'; omega
            have hp_lt : (r k').val - 1 < part.length := by omega
            have ht_lt : (r k').val - 1 < Ts.length := by omega
            have hbit_p : ((part[(r k').val - 1]'hp_lt >>> k'.val) &&& 1) = 1 := (hpart_bit _ hi_m k').mpr (by omega)
            have hland_ne : Nat.land (part[(r k').val - 1]'hp_lt) (Nat.sub 31 (mkFastProf sm pid).km) ≠ 0 := by
              intro h0
              have ht0 : ((part[(r k').val - 1]'hp_lt &&& (31 - profKillMask pid))).testBit k'.val = false := by
                have h0' : (part[(r k').val - 1]'hp_lt &&& (31 - profKillMask pid)) = 0 := h0
                rw [h0']; exact Nat.zero_testBit _
              rw [Nat.testBit_and] at ht0
              have hp1 : (part[(r k').val - 1]'hp_lt).testBit k'.val = true := by rw [testBit_eq_bit]; exact beq_iff_eq.mpr hbit_p
              have hk1 : (31 - profKillMask pid).testBit k'.val = true := by rw [testBit_eq_bit]; exact beq_iff_eq.mpr hkeep_k'
              rw [hp1, hk1] at ht0; cases ht0
            apply hsubR _ hp_lt ht_lt hland_ne
            rw [hTs_get _ hi_m, zeroSet, mem_filter]
            refine ⟨hΓ, ?_⟩
            rw [← hcanon_eq_cls _ hi_m k' (by omega)]; exact hk0
          · apply hsubA; rw [mem_filter]; refine ⟨hΓ, ⟨k', ?_, hk0⟩⟩
            have hnot_sm : (sm.testBit k'.val) = false := by
              rw [testBit_eq_bit]
              cases h : ((sm >>> k'.val) &&& 1 == 1)
              · rfl
              · exact (hna ((hcls_na_bit k').mp (beq_iff_eq.mp h))).elim
            have hnot_km : (profKillMask pid).testBit k'.val = false := km_testBit_false (profKillMask pid) (profKillMask_le_15 pid) k' hkeep_k'
            have ht : (sm ||| profKillMask pid).testBit k'.val = false := by rw [Nat.testBit_lor, hnot_sm, hnot_km]; rfl
            rw [testBit_eq_bit] at ht
            have hlt2 : (((sm ||| profKillMask pid) >>> k'.val) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
            have hne1 : (((sm ||| profKillMask pid) >>> k'.val) &&& 1) ≠ 1 := fun h => by rw [h] at ht; cases ht
            omega
        exact count_of_fitsAnyBookS2_pid pid R lo81 hi noPoleBlock noPoleProd residues (Ptot.mono hsub_final le_rfl le_rfl le_rfl) hfitT

end
end Koala6978.Band78A1.NearModel
