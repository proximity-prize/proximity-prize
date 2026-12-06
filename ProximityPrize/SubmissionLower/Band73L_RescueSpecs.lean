import ProximityPrize.SubmissionLower.Band73L_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band73L_Books0Claim
import ProximityPrize.SubmissionLower.Band73L_Books1Claim
import ProximityPrize.SubmissionLower.Band73L_Books2Claim
import ProximityPrize.SubmissionLower.Band73L_Packet

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Unified 24-Book Dispatcher (`Band73L_RescueSpecs`)

Dispatches any `(WideShrink.Rows prof, NormalPiece)` directly into whichever of the
24 verified `[2271, 2291]` books (`Band73L_Books0..2Claim`) satisfies
`(degCap + eP ≤ mDeg, widCap + vP ≤ mWid, repricedFee ≤ book.fee)`.
-/

namespace Koala6972.Band2283.RescueSpecs

open K1 (I K)
open K1_14 (L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6972.Band2283.WideShrink (Profile Rows reprice_packet)
open Koala6972.Band2283.NormalMerge (NormalPiece)
open Koala6972.Band2283.Packet (packet_split)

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

/-- `(fee, mDeg, mWid, ordCredit, seedCredit)` for each of the 24 verified books (`Band73L_Books0..2`). -/
def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .z302_620_175_3600 => (192815000000000000, 302, 3600, 62000000000000, 1750000000000)
  | .z302_620_175_4000 => (192815000000000000, 302, 4000, 62000000000000, 1750000000000)
  | .z302_620_175_4400 => (188616000000000000, 302, 4400, 62000000000000, 1750000000000)
  | .z302_620_175_4800 => (185566000000000000, 302, 4800, 62000000000000, 1750000000000)
  | .z302_620_175_5200 => (184096000000000000, 302, 5200, 62000000000000, 1750000000000)
  | .z302_620_175_5600 => (182626000000000000, 302, 5600, 62000000000000, 1750000000000)
  | .z950_620_175_4000 => (192815000000000000, 950, 4000, 62000000000000, 1750000000000)
  | .z950_620_175_4400 => (188616000000000000, 950, 4400, 62000000000000, 1750000000000)
  | .z950_620_175_4800 => (185566000000000000, 950, 4800, 62000000000000, 1750000000000)
  | .z950_620_175_5200 => (184096000000000000, 950, 5200, 62000000000000, 1750000000000)
  | .z950_620_175_5600 => (182626000000000000, 950, 5600, 62000000000000, 1750000000000)
  | .z950_620_175_6000 => (181156000000000000, 950, 6000, 62000000000000, 1750000000000)
  | .z950_620_175_6400 => (179686000000000000, 950, 6400, 62000000000000, 1750000000000)
  | .z950_620_175_6800 => (178216000000000000, 950, 6800, 62000000000000, 1750000000000)
  | .z950_620_175_7200 => (176746000000000000, 950, 7200, 62000000000000, 1750000000000)
  | .z950_620_175_7600 => (175277000000000000, 950, 7600, 62000000000000, 1750000000000)
  | .z950_620_175_8000 => (173807000000000000, 950, 8000, 62000000000000, 1750000000000)
  | .z950_620_175_8400 => (172337000000000000, 950, 8400, 62000000000000, 1750000000000)
  | .z950_620_175_8800 => (170459000000000000, 950, 8800, 62000000000000, 1750000000000)
  | .z950_620_175_9200 => (165640000000000000, 950, 9200, 62000000000000, 1750000000000)
  | .z950_620_175_9600 => (160820000000000000, 950, 9600, 62000000000000, 1750000000000)
  | .z950_620_175_10000 => (156001000000000000, 950, 10000, 62000000000000, 1750000000000)
  | .z950_620_175_10400 => (151182000000000000, 950, 10400, 62000000000000, 1750000000000)
  | .z950_620_175_10800 => (146362000000000000, 950, 10800, 62000000000000, 1750000000000)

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
    (lo : 2271 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2291)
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
    Γ.card ≤ 274812037902252315 := by
  obtain ⟨P0⟩ := packet_split R hi noPoleBlock residues cell fee P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | z302_620_175_3600 => exact Band2283.Books0Claim.count_z302_620_175_3600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4000 => exact Band2283.Books0Claim.count_z302_620_175_4000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4400 => exact Band2283.Books0Claim.count_z302_620_175_4400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_4800 => exact Band2283.Books0Claim.count_z302_620_175_4800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_5200 => exact Band2283.Books0Claim.count_z302_620_175_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_620_175_5600 => exact Band2283.Books1Claim.count_z302_620_175_5600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4000 => exact Band2283.Books0Claim.count_z950_620_175_4000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4400 => exact Band2283.Books0Claim.count_z950_620_175_4400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_4800 => exact Band2283.Books0Claim.count_z950_620_175_4800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_5200 => exact Band2283.Books1Claim.count_z950_620_175_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_5600 => exact Band2283.Books1Claim.count_z950_620_175_5600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6000 => exact Band2283.Books1Claim.count_z950_620_175_6000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6400 => exact Band2283.Books1Claim.count_z950_620_175_6400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_6800 => exact Band2283.Books1Claim.count_z950_620_175_6800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_7200 => exact Band2283.Books1Claim.count_z950_620_175_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_7600 => exact Band2283.Books1Claim.count_z950_620_175_7600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8000 => exact Band2283.Books2Claim.count_z950_620_175_8000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8400 => exact Band2283.Books2Claim.count_z950_620_175_8400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_8800 => exact Band2283.Books2Claim.count_z950_620_175_8800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_9200 => exact Band2283.Books2Claim.count_z950_620_175_9200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_9600 => exact Band2283.Books2Claim.count_z950_620_175_9600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10000 => exact Band2283.Books2Claim.count_z950_620_175_10000 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10400 => exact Band2283.Books2Claim.count_z950_620_175_10400 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_620_175_10800 => exact Band2283.Books2Claim.count_z950_620_175_10800 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2271 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2291)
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
    Γ.card ≤ 274812037902252315 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues cell fee P hbk

end
end BookCloser

end Koala6972.Band2283.RescueSpecs

end LowBand
