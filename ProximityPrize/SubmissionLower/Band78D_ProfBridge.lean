import ProximityPrize.SubmissionLower.Band78D_RescueTables
import ProximityPrize.SubmissionLower.Band78D_WideProfiles
import ProximityPrize.SubmissionLower.Band78D_RootBundle
import ProximityPrize.SubmissionLower.Band78D_RootAll0
import ProximityPrize.SubmissionLower.Band78D_RootAll1
import ProximityPrize.SubmissionLower.Band78D_RootAll2

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78D.ProfBridge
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
open Koala6978.Band78D.WideData (terminalShape)
open Koala6978.Band78D.WideShrink (Profile Rows)
open Koala6978.Band78D.WideProfiles
open Koala6978.Band78D.RescueSpecs (booksS2 packet_split_s2 count_of_fitsAnyBookS2)
open Koala6978.Band78D.RescueTables (ProfId profParams)
open _root_.Band78D
open scoped Classical

def profOf : ProfId → Profile
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0
  | .p_12_12_12_0_0 => WideProfiles.p_12_12_12_0_0
  | .p_13_12_12_0_0 => WideProfiles.p_13_12_12_0_0
  | .p_13_13_13_0_0 => WideProfiles.p_13_13_13_0_0
  | .p_16_0_0_0_0 => WideProfiles.p_16_0_0_0_0
  | .p_16_16_0_0_0 => WideProfiles.p_16_16_0_0_0
  | .p_16_16_16_0_0 => WideProfiles.p_16_16_16_0_0
  | .p_17_0_0_0_0 => WideProfiles.p_17_0_0_0_0
  | .p_17_16_0_0_0 => WideProfiles.p_17_16_0_0_0
  | .p_17_16_16_0_0 => WideProfiles.p_17_16_16_0_0
  | .p_17_17_0_0_0 => WideProfiles.p_17_17_0_0_0
  | .p_17_17_16_0_0 => WideProfiles.p_17_17_16_0_0
  | .p_17_17_17_0_0 => WideProfiles.p_17_17_17_0_0
  | .p_17_17_1_0_0 => WideProfiles.p_17_17_1_0_0
  | .p_17_1_0_0_0 => WideProfiles.p_17_1_0_0_0
  | .p_17_1_1_0_0 => WideProfiles.p_17_1_1_0_0
  | .p_18_0_0_0_0 => WideProfiles.p_18_0_0_0_0
  | .p_18_16_0_0_0 => WideProfiles.p_18_16_0_0_0
  | .p_18_16_16_0_0 => WideProfiles.p_18_16_16_0_0
  | .p_18_18_0_0_0 => WideProfiles.p_18_18_0_0_0
  | .p_18_18_16_0_0 => WideProfiles.p_18_18_16_0_0
  | .p_18_18_18_0_0 => WideProfiles.p_18_18_18_0_0
  | .p_18_18_2_0_0 => WideProfiles.p_18_18_2_0_0
  | .p_18_2_0_0_0 => WideProfiles.p_18_2_0_0_0
  | .p_18_2_2_0_0 => WideProfiles.p_18_2_2_0_0
  | .p_19_0_0_0_0 => WideProfiles.p_19_0_0_0_0
  | .p_19_16_0_0_0 => WideProfiles.p_19_16_0_0_0
  | .p_19_17_0_0_0 => WideProfiles.p_19_17_0_0_0
  | .p_19_17_16_0_0 => WideProfiles.p_19_17_16_0_0
  | .p_19_17_17_0_0 => WideProfiles.p_19_17_17_0_0
  | .p_19_17_1_0_0 => WideProfiles.p_19_17_1_0_0
  | .p_19_18_0_0_0 => WideProfiles.p_19_18_0_0_0
  | .p_19_18_16_0_0 => WideProfiles.p_19_18_16_0_0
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
  | .p_19_1_0_0_0 => WideProfiles.p_19_1_0_0_0
  | .p_19_1_1_0_0 => WideProfiles.p_19_1_1_0_0
  | .p_19_2_0_0_0 => WideProfiles.p_19_2_0_0_0
  | .p_19_2_2_0_0 => WideProfiles.p_19_2_2_0_0
  | .p_19_3_0_0_0 => WideProfiles.p_19_3_0_0_0
  | .p_19_3_1_0_0 => WideProfiles.p_19_3_1_0_0
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0
  | .p_19_3_3_0_0 => WideProfiles.p_19_3_3_0_0
  | .p_1_0_0_0_0 => WideProfiles.p_1_0_0_0_0
  | .p_1_1_0_0_0 => WideProfiles.p_1_1_0_0_0
  | .p_1_1_1_0_0 => WideProfiles.p_1_1_1_0_0
  | .p_28_12_12_0_0 => WideProfiles.p_28_12_12_0_0
  | .p_28_28_12_0_0 => WideProfiles.p_28_28_12_0_0
  | .p_28_28_28_0_0 => WideProfiles.p_28_28_28_0_0
  | .p_29_12_12_0_0 => WideProfiles.p_29_12_12_0_0
  | .p_29_28_12_0_0 => WideProfiles.p_29_28_12_0_0
  | .p_29_29_13_0_0 => WideProfiles.p_29_29_13_0_0
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0
  | .p_2_0_0_0_0 => WideProfiles.p_2_0_0_0_0
  | .p_2_2_0_0_0 => WideProfiles.p_2_2_0_0_0
  | .p_2_2_2_0_0 => WideProfiles.p_2_2_2_0_0
  | .p_30_12_12_0_0 => WideProfiles.p_30_12_12_0_0
  | .p_31_12_12_0_0 => WideProfiles.p_31_12_12_0_0
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0
  | .p_3_0_0_0_0 => WideProfiles.p_3_0_0_0_0
  | .p_3_1_0_0_0 => WideProfiles.p_3_1_0_0_0
  | .p_3_1_1_0_0 => WideProfiles.p_3_1_1_0_0
  | .p_3_2_0_0_0 => WideProfiles.p_3_2_0_0_0
  | .p_3_2_2_0_0 => WideProfiles.p_3_2_2_0_0
  | .p_3_3_0_0_0 => WideProfiles.p_3_3_0_0_0
  | .p_3_3_1_0_0 => WideProfiles.p_3_3_1_0_0
  | .p_3_3_2_0_0 => WideProfiles.p_3_3_2_0_0
  | .p_3_3_3_0_0 => WideProfiles.p_3_3_3_0_0
  | .pk1_18_0_0_0 => WideProfiles.pk1_18_0_0_0
  | .pk1_18_16_16_0 => WideProfiles.pk1_18_16_16_0
  | .pk1_18_18_16_0 => WideProfiles.pk1_18_18_16_0
  | .pk1_18_18_18_0 => WideProfiles.pk1_18_18_18_0
  | .pk1_2_0_0_0 => WideProfiles.pk1_2_0_0_0
  | .pk1_2_2_0_0 => WideProfiles.pk1_2_2_0_0
  | .pk1_2_2_2_0 => WideProfiles.pk1_2_2_2_0
  | .pk1_30_0_0_0 => WideProfiles.pk1_30_0_0_0
  | .pk1_30_16_16_0 => WideProfiles.pk1_30_16_16_0
  | .pk1_30_28_16_0 => WideProfiles.pk1_30_28_16_0
  | .pk1_30_30_16_0 => WideProfiles.pk1_30_30_16_0
  | .pk1_30_30_30_0 => WideProfiles.pk1_30_30_30_0
  | .pk2_29_29_0_0 => WideProfiles.pk2_29_29_0_0
  | .pk2_29_29_16_0 => WideProfiles.pk2_29_29_16_0
  | .pk2_29_29_29_0 => WideProfiles.pk2_29_29_29_0

theorem profValid : ∀ pid : ProfId, (profOf pid).Valid
  | .p_0_0_0_0_0 => WideProfiles.p_0_0_0_0_0_valid
  | .p_12_12_12_0_0 => WideProfiles.p_12_12_12_0_0_valid
  | .p_13_12_12_0_0 => WideProfiles.p_13_12_12_0_0_valid
  | .p_13_13_13_0_0 => WideProfiles.p_13_13_13_0_0_valid
  | .p_16_0_0_0_0 => WideProfiles.p_16_0_0_0_0_valid
  | .p_16_16_0_0_0 => WideProfiles.p_16_16_0_0_0_valid
  | .p_16_16_16_0_0 => WideProfiles.p_16_16_16_0_0_valid
  | .p_17_0_0_0_0 => WideProfiles.p_17_0_0_0_0_valid
  | .p_17_16_0_0_0 => WideProfiles.p_17_16_0_0_0_valid
  | .p_17_16_16_0_0 => WideProfiles.p_17_16_16_0_0_valid
  | .p_17_17_0_0_0 => WideProfiles.p_17_17_0_0_0_valid
  | .p_17_17_16_0_0 => WideProfiles.p_17_17_16_0_0_valid
  | .p_17_17_17_0_0 => WideProfiles.p_17_17_17_0_0_valid
  | .p_17_17_1_0_0 => WideProfiles.p_17_17_1_0_0_valid
  | .p_17_1_0_0_0 => WideProfiles.p_17_1_0_0_0_valid
  | .p_17_1_1_0_0 => WideProfiles.p_17_1_1_0_0_valid
  | .p_18_0_0_0_0 => WideProfiles.p_18_0_0_0_0_valid
  | .p_18_16_0_0_0 => WideProfiles.p_18_16_0_0_0_valid
  | .p_18_16_16_0_0 => WideProfiles.p_18_16_16_0_0_valid
  | .p_18_18_0_0_0 => WideProfiles.p_18_18_0_0_0_valid
  | .p_18_18_16_0_0 => WideProfiles.p_18_18_16_0_0_valid
  | .p_18_18_18_0_0 => WideProfiles.p_18_18_18_0_0_valid
  | .p_18_18_2_0_0 => WideProfiles.p_18_18_2_0_0_valid
  | .p_18_2_0_0_0 => WideProfiles.p_18_2_0_0_0_valid
  | .p_18_2_2_0_0 => WideProfiles.p_18_2_2_0_0_valid
  | .p_19_0_0_0_0 => WideProfiles.p_19_0_0_0_0_valid
  | .p_19_16_0_0_0 => WideProfiles.p_19_16_0_0_0_valid
  | .p_19_17_0_0_0 => WideProfiles.p_19_17_0_0_0_valid
  | .p_19_17_16_0_0 => WideProfiles.p_19_17_16_0_0_valid
  | .p_19_17_17_0_0 => WideProfiles.p_19_17_17_0_0_valid
  | .p_19_17_1_0_0 => WideProfiles.p_19_17_1_0_0_valid
  | .p_19_18_0_0_0 => WideProfiles.p_19_18_0_0_0_valid
  | .p_19_18_16_0_0 => WideProfiles.p_19_18_16_0_0_valid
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
  | .p_19_1_0_0_0 => WideProfiles.p_19_1_0_0_0_valid
  | .p_19_1_1_0_0 => WideProfiles.p_19_1_1_0_0_valid
  | .p_19_2_0_0_0 => WideProfiles.p_19_2_0_0_0_valid
  | .p_19_2_2_0_0 => WideProfiles.p_19_2_2_0_0_valid
  | .p_19_3_0_0_0 => WideProfiles.p_19_3_0_0_0_valid
  | .p_19_3_1_0_0 => WideProfiles.p_19_3_1_0_0_valid
  | .p_19_3_2_0_0 => WideProfiles.p_19_3_2_0_0_valid
  | .p_19_3_3_0_0 => WideProfiles.p_19_3_3_0_0_valid
  | .p_1_0_0_0_0 => WideProfiles.p_1_0_0_0_0_valid
  | .p_1_1_0_0_0 => WideProfiles.p_1_1_0_0_0_valid
  | .p_1_1_1_0_0 => WideProfiles.p_1_1_1_0_0_valid
  | .p_28_12_12_0_0 => WideProfiles.p_28_12_12_0_0_valid
  | .p_28_28_12_0_0 => WideProfiles.p_28_28_12_0_0_valid
  | .p_28_28_28_0_0 => WideProfiles.p_28_28_28_0_0_valid
  | .p_29_12_12_0_0 => WideProfiles.p_29_12_12_0_0_valid
  | .p_29_28_12_0_0 => WideProfiles.p_29_28_12_0_0_valid
  | .p_29_29_13_0_0 => WideProfiles.p_29_29_13_0_0_valid
  | .p_29_29_29_0_0 => WideProfiles.p_29_29_29_0_0_valid
  | .p_2_0_0_0_0 => WideProfiles.p_2_0_0_0_0_valid
  | .p_2_2_0_0_0 => WideProfiles.p_2_2_0_0_0_valid
  | .p_2_2_2_0_0 => WideProfiles.p_2_2_2_0_0_valid
  | .p_30_12_12_0_0 => WideProfiles.p_30_12_12_0_0_valid
  | .p_31_12_12_0_0 => WideProfiles.p_31_12_12_0_0_valid
  | .p_31_31_31_0_0 => WideProfiles.p_31_31_31_0_0_valid
  | .p_3_0_0_0_0 => WideProfiles.p_3_0_0_0_0_valid
  | .p_3_1_0_0_0 => WideProfiles.p_3_1_0_0_0_valid
  | .p_3_1_1_0_0 => WideProfiles.p_3_1_1_0_0_valid
  | .p_3_2_0_0_0 => WideProfiles.p_3_2_0_0_0_valid
  | .p_3_2_2_0_0 => WideProfiles.p_3_2_2_0_0_valid
  | .p_3_3_0_0_0 => WideProfiles.p_3_3_0_0_0_valid
  | .p_3_3_1_0_0 => WideProfiles.p_3_3_1_0_0_valid
  | .p_3_3_2_0_0 => WideProfiles.p_3_3_2_0_0_valid
  | .p_3_3_3_0_0 => WideProfiles.p_3_3_3_0_0_valid
  | .pk1_18_0_0_0 => WideProfiles.pk1_18_0_0_0_valid
  | .pk1_18_16_16_0 => WideProfiles.pk1_18_16_16_0_valid
  | .pk1_18_18_16_0 => WideProfiles.pk1_18_18_16_0_valid
  | .pk1_18_18_18_0 => WideProfiles.pk1_18_18_18_0_valid
  | .pk1_2_0_0_0 => WideProfiles.pk1_2_0_0_0_valid
  | .pk1_2_2_0_0 => WideProfiles.pk1_2_2_0_0_valid
  | .pk1_2_2_2_0 => WideProfiles.pk1_2_2_2_0_valid
  | .pk1_30_0_0_0 => WideProfiles.pk1_30_0_0_0_valid
  | .pk1_30_16_16_0 => WideProfiles.pk1_30_16_16_0_valid
  | .pk1_30_28_16_0 => WideProfiles.pk1_30_28_16_0_valid
  | .pk1_30_30_16_0 => WideProfiles.pk1_30_30_16_0_valid
  | .pk1_30_30_30_0 => WideProfiles.pk1_30_30_30_0_valid
  | .pk2_29_29_0_0 => WideProfiles.pk2_29_29_0_0_valid
  | .pk2_29_29_16_0 => WideProfiles.pk2_29_29_16_0_valid
  | .pk2_29_29_29_0 => WideProfiles.pk2_29_29_29_0_valid

theorem split_cert (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (hi : M.overhead.toNat ≤ 2428)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP) :
    let (pc, dc, wc, oC, sC) := profParams pid
    Nonempty (Packet F Crt terminalShape (pc + feeP + oC * eP + sC * vP) oC sC (dc + eP) (wc + vP) (wc / 2 + vP)) := by
  cases pid
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_0_0_0_0_0_tier, _, _, C18.p_0_0_0_0_0_tierValid, C18.p_0_0_0_0_0_rootPointwise⟩ C18.p_0_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_12_12_12_0_0_tier, _, _, C18.p_12_12_12_0_0_tierValid, C18.p_12_12_12_0_0_rootPointwise⟩ C18.p_12_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_13_12_12_0_0_tier, _, _, C18.p_13_12_12_0_0_tierValid, C18.p_13_12_12_0_0_rootPointwise⟩ C18.p_13_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_13_13_13_0_0_tier, _, _, C18.p_13_13_13_0_0_tierValid, C18.p_13_13_13_0_0_rootPointwise⟩ C18.p_13_13_13_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_16_0_0_0_0_tier, _, _, C18.p_16_0_0_0_0_tierValid, C18.p_16_0_0_0_0_rootPointwise⟩ C18.p_16_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_16_16_0_0_0_tier, _, _, C18.p_16_16_0_0_0_tierValid, C18.p_16_16_0_0_0_rootPointwise⟩ C18.p_16_16_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_16_16_16_0_0_tier, _, _, C18.p_16_16_16_0_0_tierValid, C18.p_16_16_16_0_0_rootPointwise⟩ C18.p_16_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_0_0_0_0_tier, _, _, C18.p_17_0_0_0_0_tierValid, C18.p_17_0_0_0_0_rootPointwise⟩ C18.p_17_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_16_0_0_0_tier, _, _, C18.p_17_16_0_0_0_tierValid, C18.p_17_16_0_0_0_rootPointwise⟩ C18.p_17_16_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_16_16_0_0_tier, _, _, C18.p_17_16_16_0_0_tierValid, C18.p_17_16_16_0_0_rootPointwise⟩ C18.p_17_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_17_0_0_0_tier, _, _, C18.p_17_17_0_0_0_tierValid, C18.p_17_17_0_0_0_rootPointwise⟩ C18.p_17_17_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_17_16_0_0_tier, _, _, C18.p_17_17_16_0_0_tierValid, C18.p_17_17_16_0_0_rootPointwise⟩ C18.p_17_17_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_17_17_0_0_tier, _, _, C18.p_17_17_17_0_0_tierValid, C18.p_17_17_17_0_0_rootPointwise⟩ C18.p_17_17_17_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_17_1_0_0_tier, _, _, C18.p_17_17_1_0_0_tierValid, C18.p_17_17_1_0_0_rootPointwise⟩ C18.p_17_17_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_1_0_0_0_tier, _, _, C18.p_17_1_0_0_0_tierValid, C18.p_17_1_0_0_0_rootPointwise⟩ C18.p_17_1_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_17_1_1_0_0_tier, _, _, C18.p_17_1_1_0_0_tierValid, C18.p_17_1_1_0_0_rootPointwise⟩ C18.p_17_1_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_0_0_0_0_tier, _, _, C18.p_18_0_0_0_0_tierValid, C18.p_18_0_0_0_0_rootPointwise⟩ C18.p_18_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_16_0_0_0_tier, _, _, C18.p_18_16_0_0_0_tierValid, C18.p_18_16_0_0_0_rootPointwise⟩ C18.p_18_16_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_16_16_0_0_tier, _, _, C18.p_18_16_16_0_0_tierValid, C18.p_18_16_16_0_0_rootPointwise⟩ C18.p_18_16_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_18_0_0_0_tier, _, _, C18.p_18_18_0_0_0_tierValid, C18.p_18_18_0_0_0_rootPointwise⟩ C18.p_18_18_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_18_16_0_0_tier, _, _, C18.p_18_18_16_0_0_tierValid, C18.p_18_18_16_0_0_rootPointwise⟩ C18.p_18_18_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_18_18_0_0_tier, _, _, C18.p_18_18_18_0_0_tierValid, C18.p_18_18_18_0_0_rootPointwise⟩ C18.p_18_18_18_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_18_2_0_0_tier, _, _, C18.p_18_18_2_0_0_tierValid, C18.p_18_18_2_0_0_rootPointwise⟩ C18.p_18_18_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_2_0_0_0_tier, _, _, C18.p_18_2_0_0_0_tierValid, C18.p_18_2_0_0_0_rootPointwise⟩ C18.p_18_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_18_2_2_0_0_tier, _, _, C18.p_18_2_2_0_0_tierValid, C18.p_18_2_2_0_0_rootPointwise⟩ C18.p_18_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_0_0_0_0_tier, _, _, C18.p_19_0_0_0_0_tierValid, C18.p_19_0_0_0_0_rootPointwise⟩ C18.p_19_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_16_0_0_0_tier, _, _, C18.p_19_16_0_0_0_tierValid, C18.p_19_16_0_0_0_rootPointwise⟩ C18.p_19_16_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_17_0_0_0_tier, _, _, C18.p_19_17_0_0_0_tierValid, C18.p_19_17_0_0_0_rootPointwise⟩ C18.p_19_17_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_17_16_0_0_tier, _, _, C18.p_19_17_16_0_0_tierValid, C18.p_19_17_16_0_0_rootPointwise⟩ C18.p_19_17_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_17_17_0_0_tier, _, _, C18.p_19_17_17_0_0_tierValid, C18.p_19_17_17_0_0_rootPointwise⟩ C18.p_19_17_17_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_17_1_0_0_tier, _, _, C18.p_19_17_1_0_0_tierValid, C18.p_19_17_1_0_0_rootPointwise⟩ C18.p_19_17_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_18_0_0_0_tier, _, _, C18.p_19_18_0_0_0_tierValid, C18.p_19_18_0_0_0_rootPointwise⟩ C18.p_19_18_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_18_16_0_0_tier, _, _, C18.p_19_18_16_0_0_tierValid, C18.p_19_18_16_0_0_rootPointwise⟩ C18.p_19_18_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_18_18_0_0_tier, _, _, C18.p_19_18_18_0_0_tierValid, C18.p_19_18_18_0_0_rootPointwise⟩ C18.p_19_18_18_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_18_2_0_0_tier, _, _, C18.p_19_18_2_0_0_tierValid, C18.p_19_18_2_0_0_rootPointwise⟩ C18.p_19_18_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_0_0_0_tier, _, _, C18.p_19_19_0_0_0_tierValid, C18.p_19_19_0_0_0_rootPointwise⟩ C18.p_19_19_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_16_0_0_tier, _, _, C18.p_19_19_16_0_0_tierValid, C18.p_19_19_16_0_0_rootPointwise⟩ C18.p_19_19_16_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_17_0_0_tier, _, _, C18.p_19_19_17_0_0_tierValid, C18.p_19_19_17_0_0_rootPointwise⟩ C18.p_19_19_17_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_18_0_0_tier, _, _, C18.p_19_19_18_0_0_tierValid, C18.p_19_19_18_0_0_rootPointwise⟩ C18.p_19_19_18_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_19_0_0_tier, _, _, C18.p_19_19_19_0_0_tierValid, C18.p_19_19_19_0_0_rootPointwise⟩ C18.p_19_19_19_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_1_0_0_tier, _, _, C18.p_19_19_1_0_0_tierValid, C18.p_19_19_1_0_0_rootPointwise⟩ C18.p_19_19_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_2_0_0_tier, _, _, C18.p_19_19_2_0_0_tierValid, C18.p_19_19_2_0_0_rootPointwise⟩ C18.p_19_19_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_19_3_0_0_tier, _, _, C18.p_19_19_3_0_0_tierValid, C18.p_19_19_3_0_0_rootPointwise⟩ C18.p_19_19_3_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_1_0_0_0_tier, _, _, C18.p_19_1_0_0_0_tierValid, C18.p_19_1_0_0_0_rootPointwise⟩ C18.p_19_1_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_1_1_0_0_tier, _, _, C18.p_19_1_1_0_0_tierValid, C18.p_19_1_1_0_0_rootPointwise⟩ C18.p_19_1_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_2_0_0_0_tier, _, _, C18.p_19_2_0_0_0_tierValid, C18.p_19_2_0_0_0_rootPointwise⟩ C18.p_19_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_2_2_0_0_tier, _, _, C18.p_19_2_2_0_0_tierValid, C18.p_19_2_2_0_0_rootPointwise⟩ C18.p_19_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_3_0_0_0_tier, _, _, C18.p_19_3_0_0_0_tierValid, C18.p_19_3_0_0_0_rootPointwise⟩ C18.p_19_3_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_3_1_0_0_tier, _, _, C18.p_19_3_1_0_0_tierValid, C18.p_19_3_1_0_0_rootPointwise⟩ C18.p_19_3_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_3_2_0_0_tier, _, _, C18.p_19_3_2_0_0_tierValid, C18.p_19_3_2_0_0_rootPointwise⟩ C18.p_19_3_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_19_3_3_0_0_tier, _, _, C18.p_19_3_3_0_0_tierValid, C18.p_19_3_3_0_0_rootPointwise⟩ C18.p_19_3_3_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_1_0_0_0_0_tier, _, _, C18.p_1_0_0_0_0_tierValid, C18.p_1_0_0_0_0_rootPointwise⟩ C18.p_1_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_1_1_0_0_0_tier, _, _, C18.p_1_1_0_0_0_tierValid, C18.p_1_1_0_0_0_rootPointwise⟩ C18.p_1_1_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_1_1_1_0_0_tier, _, _, C18.p_1_1_1_0_0_tierValid, C18.p_1_1_1_0_0_rootPointwise⟩ C18.p_1_1_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_28_12_12_0_0_tier, _, _, C18.p_28_12_12_0_0_tierValid, C18.p_28_12_12_0_0_rootPointwise⟩ C18.p_28_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_28_28_12_0_0_tier, _, _, C18.p_28_28_12_0_0_tierValid, C18.p_28_28_12_0_0_rootPointwise⟩ C18.p_28_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_28_28_28_0_0_tier, _, _, C18.p_28_28_28_0_0_tierValid, C18.p_28_28_28_0_0_rootPointwise⟩ C18.p_28_28_28_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_29_12_12_0_0_tier, _, _, C18.p_29_12_12_0_0_tierValid, C18.p_29_12_12_0_0_rootPointwise⟩ C18.p_29_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_29_28_12_0_0_tier, _, _, C18.p_29_28_12_0_0_tierValid, C18.p_29_28_12_0_0_rootPointwise⟩ C18.p_29_28_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_29_29_13_0_0_tier, _, _, C18.p_29_29_13_0_0_tierValid, C18.p_29_29_13_0_0_rootPointwise⟩ C18.p_29_29_13_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_29_29_29_0_0_tier, _, _, C18.p_29_29_29_0_0_tierValid, C18.p_29_29_29_0_0_rootPointwise⟩ C18.p_29_29_29_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_2_0_0_0_0_tier, _, _, C18.p_2_0_0_0_0_tierValid, C18.p_2_0_0_0_0_rootPointwise⟩ C18.p_2_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_2_2_0_0_0_tier, _, _, C18.p_2_2_0_0_0_tierValid, C18.p_2_2_0_0_0_rootPointwise⟩ C18.p_2_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_2_2_2_0_0_tier, _, _, C18.p_2_2_2_0_0_tierValid, C18.p_2_2_2_0_0_rootPointwise⟩ C18.p_2_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_30_12_12_0_0_tier, _, _, C18.p_30_12_12_0_0_tierValid, C18.p_30_12_12_0_0_rootPointwise⟩ C18.p_30_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_31_12_12_0_0_tier, _, _, C18.p_31_12_12_0_0_tierValid, C18.p_31_12_12_0_0_rootPointwise⟩ C18.p_31_12_12_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_31_31_31_0_0_tier, _, _, C18.p_31_31_31_0_0_tierValid, C18.p_31_31_31_0_0_rootPointwise⟩ C18.p_31_31_31_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_0_0_0_0_tier, _, _, C18.p_3_0_0_0_0_tierValid, C18.p_3_0_0_0_0_rootPointwise⟩ C18.p_3_0_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_1_0_0_0_tier, _, _, C18.p_3_1_0_0_0_tierValid, C18.p_3_1_0_0_0_rootPointwise⟩ C18.p_3_1_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_1_1_0_0_tier, _, _, C18.p_3_1_1_0_0_tierValid, C18.p_3_1_1_0_0_rootPointwise⟩ C18.p_3_1_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_2_0_0_0_tier, _, _, C18.p_3_2_0_0_0_tierValid, C18.p_3_2_0_0_0_rootPointwise⟩ C18.p_3_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_2_2_0_0_tier, _, _, C18.p_3_2_2_0_0_tierValid, C18.p_3_2_2_0_0_rootPointwise⟩ C18.p_3_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_3_0_0_0_tier, _, _, C18.p_3_3_0_0_0_tierValid, C18.p_3_3_0_0_0_rootPointwise⟩ C18.p_3_3_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_3_1_0_0_tier, _, _, C18.p_3_3_1_0_0_tierValid, C18.p_3_3_1_0_0_rootPointwise⟩ C18.p_3_3_1_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_3_2_0_0_tier, _, _, C18.p_3_3_2_0_0_tierValid, C18.p_3_3_2_0_0_rootPointwise⟩ C18.p_3_3_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.p_3_3_3_0_0_tier, _, _, C18.p_3_3_3_0_0_tierValid, C18.p_3_3_3_0_0_rootPointwise⟩ C18.p_3_3_3_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_18_0_0_0_tier, _, _, C18.pk1_18_0_0_0_tierValid, C18.pk1_18_0_0_0_rootPointwise⟩ C18.pk1_18_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_18_16_16_0_tier, _, _, C18.pk1_18_16_16_0_tierValid, C18.pk1_18_16_16_0_rootPointwise⟩ C18.pk1_18_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_18_18_16_0_tier, _, _, C18.pk1_18_18_16_0_tierValid, C18.pk1_18_18_16_0_rootPointwise⟩ C18.pk1_18_18_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_18_18_18_0_tier, _, _, C18.pk1_18_18_18_0_tierValid, C18.pk1_18_18_18_0_rootPointwise⟩ C18.pk1_18_18_18_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_2_0_0_0_tier, _, _, C18.pk1_2_0_0_0_tierValid, C18.pk1_2_0_0_0_rootPointwise⟩ C18.pk1_2_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_2_2_0_0_tier, _, _, C18.pk1_2_2_0_0_tierValid, C18.pk1_2_2_0_0_rootPointwise⟩ C18.pk1_2_2_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_2_2_2_0_tier, _, _, C18.pk1_2_2_2_0_tierValid, C18.pk1_2_2_2_0_rootPointwise⟩ C18.pk1_2_2_2_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_30_0_0_0_tier, _, _, C18.pk1_30_0_0_0_tierValid, C18.pk1_30_0_0_0_rootPointwise⟩ C18.pk1_30_0_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_30_16_16_0_tier, _, _, C18.pk1_30_16_16_0_tierValid, C18.pk1_30_16_16_0_rootPointwise⟩ C18.pk1_30_16_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_30_28_16_0_tier, _, _, C18.pk1_30_28_16_0_tierValid, C18.pk1_30_28_16_0_rootPointwise⟩ C18.pk1_30_28_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_30_30_16_0_tier, _, _, C18.pk1_30_30_16_0_tierValid, C18.pk1_30_30_16_0_rootPointwise⟩ C18.pk1_30_30_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk1_30_30_30_0_tier, _, _, C18.pk1_30_30_30_0_tierValid, C18.pk1_30_30_30_0_rootPointwise⟩ C18.pk1_30_30_30_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk2_29_29_0_0_tier, _, _, C18.pk2_29_29_0_0_tierValid, C18.pk2_29_29_0_0_rootPointwise⟩ C18.pk2_29_29_0_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk2_29_29_16_0_tier, _, _, C18.pk2_29_29_16_0_tierValid, C18.pk2_29_29_16_0_rootPointwise⟩ C18.pk2_29_29_16_0_fee P
  · exact packet_split_s2 R hi noPole residues ⟨C18.pk2_29_29_29_0_tier, _, _, C18.pk2_29_29_29_0_tierValid, C18.pk2_29_29_29_0_rootPointwise⟩ C18.pk2_29_29_29_0_fee P

theorem count_of_fitsAnyBookS2_pid (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (lo : 2351 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hfit : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBookS2 booksS2 pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274800650880719608 :=
  count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues (split_cert pid R hi noPoleBlock residues P) hfit

end
end Koala6978.Band78D.ProfBridge
