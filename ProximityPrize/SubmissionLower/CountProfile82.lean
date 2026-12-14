import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.CountRescue82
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

theorem count_of_fitsAnyBookS2_pid (pid : ProfId) {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows (profOf pid) F Crt) (lo : 2368 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2511)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt terminalShape
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hfit : let (pc, dc, wc, oC, sC) := profParams pid
      fitsAnyBookS2 booksS2 pc dc wc oC sC feeP eP vP = true) :
    Γ.card ≤ 274793500000000000 :=
  count_of_fitsAnyBookS2 F Crt lo hi noPoleProd residues (split_cert pid R hi noPoleBlock residues P) hfit

end
end Koala6978.Band78A1.ProfBridge
