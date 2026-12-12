import ProximityPrize.SubmissionLower.Band2351_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band2351_OrdinaryClaim
import ProximityPrize.SubmissionLower.Band2351_MergeBook

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala6976.Band2351.RescueSpecs
open B2351

open K1 (I K)
open K1_14 (L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 B2351.Lower6960 B2351.Research6969
open B2351.Lower6960.Far6969RescueGeometry (Model Family)
open Koala6976.Band2351.WideShrink (Profile Rows reprice_packet)
open Koala6976.Band2351.NormalMerge (NormalPiece packet_of_profile_and_piece)

inductive BookId where
  | ord_m0
  | m5800
  | m6600
  | m7200
  | m7550
  | m7850
  | m8150
  | m8450
  | m8800
  deriving DecidableEq

def allBooks : List BookId :=
  [.ord_m0, .m5800, .m6600, .m7200, .m7550, .m7850, .m8150, .m8450, .m8800]

def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .ord_m0 => (207013263080374122, 259, 4946, 93621852930000, 1931946740425)
  | .m5800 => (206377662110720950, 950, 5800, 93621852930000, 1931946740425)
  | .m6600 => (205782291013732400, 950, 6600, 93621852930000, 1931946740425)
  | .m7200 => (205335746911884247, 950, 7200, 93621852930000, 1931946740425)
  | .m7550 => (202509762312637127, 950, 7550, 93621852930000, 1931946740425)
  | .m7850 => (199544315152361678, 950, 7850, 93621852930000, 1931946740425)
  | .m8150 => (196578825376946050, 950, 8150, 93621852930000, 1931946740425)
  | .m8450 => (193613284637354032, 950, 8450, 93621852930000, 1931946740425)
  | .m8800 => (190153539399179041, 950, 8800, 93621852930000, 1931946740425)

def checkBook (pc dc wc oC sC : ℕ) (bk : BookId) (fP eP vP : ℕ) : Bool :=
  let (bf, bg, bw, boc, bsc) := bookParams bk
  let pd := dc + eP
  let pw := wc + vP
  let pf := pc + fP + oC * eP + sC * vP
  Nat.ble pd bg && Nat.ble pw bw && Nat.ble oC boc && Nat.ble sC bsc &&
  Nat.ble (pf + (boc - oC) * pd + (bsc - sC) * pw) bf

def fitsAnyBook (profFee profDeg profWid profOrdC profSeedC feeP eP vP : ℕ) : Bool :=
  allBooks.any (fun bk => checkBook profFee profDeg profWid profOrdC profSeedC bk feeP eP vP)

section BookCloser
noncomputable section
open scoped Classical

theorem count_of_bookId {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (bk : BookId)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : checkBook prof.prefixCap prof.degCap prof.widCap
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2) bk feeP eP vP = true) :
    Γ.card ≤ 274800650880719608 := by
  obtain ⟨P0⟩ := packet_of_profile_and_piece R hi noPoleBlock residues P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.1.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | ord_m0 => exact Band2351.OrdinaryClaim.count_ord_m0 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5800 => exact Band2351.MergeBook.count_m5800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6600 => exact Band2351.MergeBook.count_m6600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7200 => exact Band2351.MergeBook.count_m7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7550 => exact Band2351.MergeBook.count_m7550 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7850 => exact Band2351.MergeBook.count_m7850 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8150 => exact Band2351.MergeBook.count_m8150 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8450 => exact Band2351.MergeBook.count_m8450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8800 => exact Band2351.MergeBook.count_m8800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2371 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2428)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : fitsAnyBook prof.prefixCap prof.degCap prof.widCap
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2) feeP eP vP = true) :
    Γ.card ≤ 274800650880719608 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues P hbk

end
end BookCloser

end Koala6976.Band2351.RescueSpecs
