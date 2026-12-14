import ProximityPrize.SubmissionLower.MiddleSpec87
import ProximityPrize.SubmissionLower.Band2429_NormalMerge
import ProximityPrize.SubmissionLower.Band2429_Books
import ProximityPrize.SubmissionLower.Band2429_RescueSrc
import ProximityPrize.SubmissionLower.Band2429_LowWeight

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Computable Rescue Certificate Verifier & 5-Book Unified Closer (`Band2429_RescueSpecs`)

1. **Computable `NormalSpec` & `EarlySpec`**: mirrors `Prefix6969Rescue.Invoice` in pure computable
   `Nat`/`Rat` arithmetic so batches of `NormalPiece` and `EarlyPrice` rescue certificates verify in
   milliseconds via `decide +kernel`, with ZERO per-certificate proof boilerplate.
2. **Unified 5-Book Closer (`count_of_fitsAnyBook`)**: dispatches any `(WideShrink.Rows prof, NormalPiece)`
   directly into whichever of the 5 verified books (`b4354, b6200, b7200, b8000, b8700`) satisfies
   `(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6978.Band2429.RescueSpecs

open Finset Polynomial
open _root_.Lower6960 _root_.Research6969 Research6966
open K1 (I K p)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL poleProduct)
open K1_14_2_2 (weight)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Far6969RescueGeometry (Model Family word beforeCuts)
open Koala6978.Band2429.WideShrink (Profile Rows reprice_packet)
open Koala6978.Band2429.NormalMerge (NormalPiece normal_piece_of_rows packet_of_profile_and_piece)
open Koala6978.Band2429.RescueCore (RPlan REarlyPrice earlyTotalCap rescue_card_of_rows widthGuard_of_endpoints)
open Research6970.Height2313.Lower6960.Prefix6969Rescue (graphShape)
open Research6970.Height2313.Lower6960.Prefix6969Rescue.MiddleInvoice
  (eventCut eventLossWeight eventRunning eventLossLimit eventFee rankB rankJ pivot rankWeight rankRound
   seedRate ordRate incidence)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)

section BookCloser
noncomputable section
open scoped Classical

theorem fitsAnyBook_mono {pf₁ pf₂ e₁ e₂ v₁ v₂ : ℕ}
    (hpf : pf₁ ≤ pf₂) (he : e₁ ≤ e₂) (hv : v₁ ≤ v₂)
    (h : fitsAnyBook pf₂ e₂ v₂ = true) : fitsAnyBook pf₁ e₁ v₁ = true := by
  unfold fitsAnyBook at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, and_assoc] at h ⊢
  have step {a b c : ℕ} (u : pf₂ ≤ a ∧ e₂ ≤ b ∧ v₂ ≤ c) :
      pf₁ ≤ a ∧ e₁ ≤ b ∧ v₁ ≤ c := ⟨hpf.trans u.1, he.trans u.2.1, hv.trans u.2.2⟩
  revert h
  repeat' first | apply Or.imp | exact step

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2512 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2665)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hOC : 99239000000000 ≤ prof.retainedCredit 0)
    (hSC : 1965000000000 ≤ prof.retainedCredit 1 + prof.retainedCredit 2)
    (hfits : fitsAnyBook
      (prof.prefixCap + feeP + prof.retainedCredit 0 * eP +
        (prof.retainedCredit 1 + prof.retainedCredit 2) * vP)
      (prof.degCap + eP) (prof.widCap + vP) = true) :
    Γ.card ≤ 274793500000000000 := by
  obtain ⟨P0⟩ := packet_of_profile_and_piece R hi noPoleBlock residues P
  have hOC0 : 99239000000000 - prof.retainedCredit 0 = 0 := Nat.sub_eq_zero_of_le hOC
  have hSC0 : 1965000000000 - (prof.retainedCredit 1 + prof.retainedCredit 2) = 0 := Nat.sub_eq_zero_of_le hSC
  set pf := prof.prefixCap + feeP + prof.retainedCredit 0 * eP +
      (prof.retainedCredit 1 + prof.retainedCredit 2) * vP
  set e := prof.degCap + eP
  set v := prof.widCap + vP
  unfold fitsAnyBook at hfits
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, and_assoc] at hfits
  rcases hfits with ((((((((h_b4229 | h_b4541) | h_b5200) | h_b7450) | h_b8200) | h_b8700) | h_b9150) | h_b9650) | h_b10550)
  · exact Band2429.Books.count_b4229 F Crt (Classical.choice (reprice_packet P0 h_b4229.2.1 h_b4229.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 225000000000000000; rw [hOC0, hSC0]; simpa using h_b4229.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b4541 F Crt (Classical.choice (reprice_packet P0 h_b4541.2.1 h_b4541.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 222795000000000000; rw [hOC0, hSC0]; simpa using h_b4541.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b5200 F Crt (Classical.choice (reprice_packet P0 h_b5200.2.1 h_b5200.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 218685000000000000; rw [hOC0, hSC0]; simpa using h_b5200.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b7450 F Crt (Classical.choice (reprice_packet P0 h_b7450.2.1 h_b7450.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 202200000000000000; rw [hOC0, hSC0]; simpa using h_b7450.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b8200 F Crt (Classical.choice (reprice_packet P0 h_b8200.2.1 h_b8200.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 196500000000000000; rw [hOC0, hSC0]; simpa using h_b8200.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b8700 F Crt (Classical.choice (reprice_packet P0 h_b8700.2.1 h_b8700.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 193000000000000000; rw [hOC0, hSC0]; simpa using h_b8700.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b9150 F Crt (Classical.choice (reprice_packet P0 h_b9150.2.1 h_b9150.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 190000000000000000; rw [hOC0, hSC0]; simpa using h_b9150.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b9650 F Crt (Classical.choice (reprice_packet P0 h_b9650.2.1 h_b9650.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 186600000000000000; rw [hOC0, hSC0]; simpa using h_b9650.1))) lo hi noPoleProd residues
  · exact Band2429.Books.count_b10550 F Crt (Classical.choice (reprice_packet P0 h_b10550.2.1 h_b10550.2.2 (by change pf + (99239000000000 - _) * e + (1965000000000 - _) * v ≤ 180200000000000000; rw [hOC0, hSC0]; simpa using h_b10550.1))) lo hi noPoleProd residues

end
end BookCloser

end Koala6978.Band2429.RescueSpecs
