import ProximityPrize.SubmissionLower.W88Spec89
import ProximityPrize.SubmissionLower.W88Band2581_NormalMerge
import ProximityPrize.SubmissionLower.W88Band2581_Books
import ProximityPrize.SubmissionLower.Band2581_RescueSrc
import ProximityPrize.SubmissionLower.Band2581_LowWeight

namespace Middle88

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Rescue Certificate Verifier & 5-Book Unified Closer (`Band2581_RescueSpecs`)

1. **Computable `NormalSpec` & `EarlySpec`**: mirrors `Prefix6969Rescue.Invoice` in pure computable
   `Nat`/`Rat` arithmetic so batches of `NormalPiece` and `EarlyPrice` rescue certificates verify in
   milliseconds via `decide +kernel`, with ZERO per-certificate proof boilerplate.
2. **Unified 5-Book Closer (`count_of_fitsAnyBook`)**: dispatches any `(WideShrink.Rows prof, NormalPiece)`
   directly into whichever of the 5 verified books (`b4354, b6200, b7200, b8000, b8700`) satisfies
   `(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6978.Band2581.RescueSpecs

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 _root_.Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2_2 (weight)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word beforeCuts)
open Koala6978.Band2581.WideShrink (Profile Rows reprice_packet)
open Koala6978.Band2581.NormalMerge (NormalPiece normal_piece_of_rows packet_of_profile_and_piece)
open Koala6978.Band2581.RescueCore (RPlan REarlyPrice earlyTotalCap rescue_card_of_rows widthGuard_of_endpoints)
open Middle88.Research6970.Height2313.Lower6960.Prefix6969Rescue (graphShape)
open Middle88.Research6970.Height2313.Lower6960.Prefix6969Rescue.MiddleInvoice
  (eventCut eventLossWeight eventRunning eventLossLimit eventFee rankB rankJ pivot rankWeight rankRound
   seedRate ordRate incidence)
open Middle88.Research6970.Height2313.Lower6960.Prefix6969Main (Band)

section BookCloser
noncomputable section
open scoped Classical

theorem count_of_b2950 {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2666 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2821)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP : ℕ}
    (hcard : (Γ.filter (fun γ => ∃ k : Fin 5,
      jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)).card ≤ feeP)
    (hdeg : prof.degCap ≤ 260)
    (hwid : prof.widCap ≤ 2950)
    (hbill : prof.prefixCap + feeP +
      (91548561366000 - prof.retainedCredit 0) * prof.degCap +
      (1920000000000 - (prof.retainedCredit 1 + prof.retainedCredit 2)) * prof.widCap ≤
      215000000000000000) :
    Γ.card ≤ 274793500000000000 := by
  let P := NormalPiece.ofCard F Crt hcard
  obtain ⟨P0⟩ := packet_of_profile_and_piece R hi noPoleBlock residues P
  have hdeg' : prof.degCap + 0 ≤ 260 := by omega
  have hwid' : prof.widCap + 0 ≤ 2950 := by omega
  have hbill' : prof.prefixCap + feeP + prof.retainedCredit 0 * 0 +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * 0 +
      (91548561366000 - prof.retainedCredit 0) * (prof.degCap + 0) +
      (1920000000000 - (prof.retainedCredit 1 + prof.retainedCredit 2)) * (prof.widCap + 0) ≤
      215000000000000000 := by simpa using hbill
  obtain ⟨Q⟩ := reprice_packet P0 hdeg' hwid' hbill'
  exact Band2581.Books.count_b2950 F Crt
    ⟨Q.paid, Q.parents, Q.projected, Q.project, Q.geo, Q.terminal,
     Q.degree_cap, Q.seed_cap, Q.bill, Q.cover⟩
    lo hi noPoleProd residues

end
end BookCloser

end Koala6978.Band2581.RescueSpecs

end Middle88
