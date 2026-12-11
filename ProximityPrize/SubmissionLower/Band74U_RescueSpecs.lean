import ProximityPrize.SubmissionLower.Band74U_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band74U_Books0Claim
import ProximityPrize.SubmissionLower.Band74U_Books1Claim
import ProximityPrize.SubmissionLower.Band74U_Books2Claim
import ProximityPrize.SubmissionLower.Band74U_Packet

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Unified 24-Book Dispatcher (`Band74U_RescueSpecs`)

Dispatches any `(WideShrink.Rows prof, NormalPiece)` directly into whichever of the
24 verified `[2291, 2645]` books (`Band74U_Books0..2Claim`) satisfies
`(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6974.Band74U.RescueSpecs

open K1 (I K)
open K1_14 (L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6974.Band74U.WideShrink (Profile Rows reprice_packet)
open Koala6974.Band74U.NormalMerge (NormalPiece)
open Koala6974.Band74U.Packet (packet_split)

inductive BookId where
  | z302_620_175_3600
  | z302_620_175_4000
  | z302_620_175_4400
  | z302_620_175_4800
  | z302_620_175_5200
  | z302_620_175_5600
  | z950_620_175_4000
  | z950_620_175_4400
  | z950_620_175_4800
  | z950_620_175_5200
  | z950_620_175_5600
  | z950_620_175_6000
  | z950_620_175_6400
  | z950_620_175_6800
  | z950_620_175_7200
  | z950_620_175_7600
  | z950_620_175_8000
  | z950_620_175_8400
  | z950_620_175_8800
  | z950_620_175_9200
  | z950_620_175_9600
  | z950_620_175_10000
  | z950_620_175_10400
  | z950_620_175_10800
  deriving DecidableEq

def allBooks : List BookId :=
  [.z302_620_175_3600, .z302_620_175_4000, .z302_620_175_4400, .z302_620_175_4800, .z302_620_175_5200, .z302_620_175_5600, .z950_620_175_4000, .z950_620_175_4400, .z950_620_175_4800, .z950_620_175_5200, .z950_620_175_5600, .z950_620_175_6000, .z950_620_175_6400, .z950_620_175_6800, .z950_620_175_7200, .z950_620_175_7600, .z950_620_175_8000, .z950_620_175_8400, .z950_620_175_8800, .z950_620_175_9200, .z950_620_175_9600, .z950_620_175_10000, .z950_620_175_10400, .z950_620_175_10800]

/-- `(fee, mDeg, mWid, ordCredit, seedCredit)` for each of the 24 verified books (`Band74U_Books0..2`). -/
def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .z302_620_175_3600 => (192339000000000000, 302, 3600, 62000000000000, 1750000000000)
  | .z302_620_175_4000 => (192434000000000000, 302, 4000, 62000000000000, 1750000000000)
  | .z302_620_175_4400 => (188042000000000000, 302, 4400, 62000000000000, 1750000000000)
  | .z302_620_175_4800 => (184980000000000000, 302, 4800, 62000000000000, 1750000000000)
  | .z302_620_175_5200 => (183510000000000000, 302, 5200, 62000000000000, 1750000000000)
  | .z302_620_175_5600 => (182040000000000000, 302, 5600, 62000000000000, 1750000000000)
  | .z950_620_175_4000 => (192434000000000000, 950, 4000, 62000000000000, 1750000000000)
  | .z950_620_175_4400 => (188042000000000000, 950, 4400, 62000000000000, 1750000000000)
  | .z950_620_175_4800 => (184980000000000000, 950, 4800, 62000000000000, 1750000000000)
  | .z950_620_175_5200 => (183510000000000000, 950, 5200, 62000000000000, 1750000000000)
  | .z950_620_175_5600 => (182040000000000000, 950, 5600, 62000000000000, 1750000000000)
  | .z950_620_175_6000 => (180570000000000000, 950, 6000, 62000000000000, 1750000000000)
  | .z950_620_175_6400 => (179100000000000000, 950, 6400, 62000000000000, 1750000000000)
  | .z950_620_175_6800 => (177630000000000000, 950, 6800, 62000000000000, 1750000000000)
  | .z950_620_175_7200 => (176160000000000000, 950, 7200, 62000000000000, 1750000000000)
  | .z950_620_175_7600 => (174690000000000000, 950, 7600, 62000000000000, 1750000000000)
  | .z950_620_175_8000 => (173220000000000000, 950, 8000, 62000000000000, 1750000000000)
  | .z950_620_175_8400 => (171750000000000000, 950, 8400, 62000000000000, 1750000000000)
  | .z950_620_175_8800 => (169885000000000000, 950, 8800, 62000000000000, 1750000000000)
  | .z950_620_175_9200 => (165092000000000000, 950, 9200, 62000000000000, 1750000000000)
  | .z950_620_175_9600 => (160377000000000000, 950, 9600, 62000000000000, 1750000000000)
  | .z950_620_175_10000 => (155313000000000000, 950, 10000, 62000000000000, 1750000000000)
  | .z950_620_175_10400 => (150663000000000000, 950, 10400, 62000000000000, 1750000000000)
  | .z950_620_175_10800 => (145898000000000000, 950, 10800, 62000000000000, 1750000000000)

def checkBook (pc dc wc oC sC : ℕ) (bk : BookId) (fP eP vP : ℕ) : Bool :=
  let (bf, bg, bmw, boc, bsc) := bookParams bk
  let pd := dc + eP
  let pw := wc + vP
  let pf := pc + fP + oC * eP + sC * vP
  Nat.ble pd bg && Nat.ble pw bmw &&
  Nat.ble (pf + (boc - oC) * pd + (bsc - sC) * pw) bf

def fitsAnyBook (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  allBooks.any (fun bk => checkBook pc dc wc oC sC bk fP eP vP)

section BookCloser
noncomputable section
open scoped Classical

theorem count_of_bookId {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt) (bk : BookId)
    (lo : 2291 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2645)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : C18.RootCert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : checkBook newPrefix prof.degCap prof.widCap
      (rc 0) (rc 1 + rc 2) bk feeP eP vP = true) :
    Γ.card ≤ 274810763880688988 := by
  obtain ⟨P0⟩ := packet_split R hi noPoleBlock residues cell fee P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | z302_620_175_3600 => exact Koala6974.Band74U.Books0Claim.count_z302_620_175_3600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4000 => exact Koala6974.Band74U.Books0Claim.count_z302_620_175_4000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4400 => exact Koala6974.Band74U.Books0Claim.count_z302_620_175_4400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4800 => exact Koala6974.Band74U.Books0Claim.count_z302_620_175_4800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_5200 => exact Koala6974.Band74U.Books0Claim.count_z302_620_175_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_5600 => exact Koala6974.Band74U.Books1Claim.count_z302_620_175_5600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4000 => exact Koala6974.Band74U.Books0Claim.count_z950_620_175_4000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4400 => exact Koala6974.Band74U.Books0Claim.count_z950_620_175_4400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4800 => exact Koala6974.Band74U.Books0Claim.count_z950_620_175_4800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_5200 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_5600 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_5600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6000 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_6000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6400 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_6400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6800 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_6800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_7200 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_7600 => exact Koala6974.Band74U.Books1Claim.count_z950_620_175_7600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8000 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_8000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8400 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_8400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8800 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_8800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_9200 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_9200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_9600 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_9600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10000 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_10000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10400 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_10400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10800 => exact Koala6974.Band74U.Books2Claim.count_z950_620_175_10800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2291 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2645)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {rc : Fin 4 → ℕ} {newLoss newPrefix : ℕ} (cell : C18.RootCert prof rc newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : fitsAnyBook newPrefix prof.degCap prof.widCap
      (rc 0) (rc 1 + rc 2) feeP eP vP = true) :
    Γ.card ≤ 274810763880688988 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues cell fee P hbk

end
end BookCloser

end Koala6974.Band74U.RescueSpecs

end Band74U
