import ProximityPrize.SubmissionLower.Band73_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band73_OrdinaryClaim
import ProximityPrize.SubmissionLower.Band73_MergeBook
import ProximityPrize.SubmissionLower.Band73_Packet

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

/-!
# Unified 31-Book Dispatcher (`Band2283_RescueSpecs`)

Dispatches any `(WideShrink.Rows prof, NormalPiece)` directly into whichever of the
31 verified `[2292, 2371]` books (`4` `OrdinaryClaim` + `27` `MergeBook`) satisfies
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
  | ord_m3970_o65 | ord_m4310_o66 | ord_m4840_o68 | ord_m5130_o69
  | m5800_o66 | m6650_o66 | m6890_o66 | m6960_o66 | m7050_o66 | m7170_o66 | m7250_o66 | m7650_o66 | m7770_o66
  | m5830_o676 | m6440_o68 | m6660_o68 | m6800_o68 | m6820_o68 | m7100_o68 | m7600_o68
  | m6500_o69 | m6800_o69 | m6930_o69 | m6960_o69 | m6990_o69 | m7050_o69 | m7100_o69 | m7150_o69
  | m7200_o69 | m7250_o69 | m7400_o69 | m7510_o69 | m7550_o69 | m7640_o69 | m7700_o69 | m7740_o69
  | m7850_o69 | m8000_o69 | m8600_o69
  deriving DecidableEq

def allBooks : List BookId :=
  [.ord_m3970_o65, .ord_m4310_o66, .ord_m4840_o68, .ord_m5130_o69,
   .m5800_o66, .m6650_o66, .m6890_o66, .m6960_o66, .m7050_o66, .m7170_o66, .m7250_o66, .m7650_o66, .m7770_o66,
   .m5830_o676, .m6440_o68, .m6660_o68, .m6800_o68, .m6820_o68, .m7100_o68, .m7600_o68,
   .m6500_o69, .m6800_o69, .m6930_o69, .m6960_o69, .m6990_o69, .m7050_o69, .m7100_o69, .m7150_o69,
   .m7200_o69, .m7250_o69, .m7400_o69, .m7510_o69, .m7550_o69, .m7640_o69, .m7700_o69, .m7740_o69,
   .m7850_o69, .m8000_o69, .m8600_o69]

/-- `(fee, mDeg, mWid, ordCredit, seedCredit)` for each of the 39 verified books. -/
def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .ord_m3970_o65 => (203539000000000000, 302, 3970, 65000000000000, 1790000000000)
  | .ord_m4310_o66 => (203014000000000000, 302, 4310, 66000000000000, 1870000000000)
  | .ord_m4840_o68 => (201705000000000000, 302, 4840, 68000000000000, 2060000000000)
  | .ord_m5130_o69 => (202140000000000000, 302, 5130, 69000000000000, 2140000000000)
  | .m5800_o66     => (200637000000000000, 950, 5800, 66000000000000, 1870000000000)
  | .m6650_o66     => (199194000000000000, 950, 6650, 66000000000000, 1870000000000)
  | .m6890_o66     => (196854000000000000, 950, 6890, 66000000000000, 1870000000000)
  | .m6960_o66     => (196221000000000000, 950, 6960, 66000000000000, 1870000000000)
  | .m7050_o66     => (195771000000000000, 950, 7050, 66000000000000, 1870000000000)
  | .m7170_o66     => (194041000000000000, 950, 7170, 66000000000000, 1870000000000)
  | .m7250_o66     => (193479000000000000, 950, 7250, 66000000000000, 1870000000000)
  | .m7650_o66     => (192227000000000000, 950, 7650, 66000000000000, 1870000000000)
  | .m7770_o66     => (189107000000000000, 950, 7770, 66000000000000, 1870000000000)
  | .m5830_o676    => (201648000000000000, 950, 5830, 67600000000000, 2053000000000)
  | .m6440_o68     => (201065000000000000, 950, 6440, 68000000000000, 2060000000000)
  | .m6660_o68     => (201065000000000000, 950, 6660, 68000000000000, 2060000000000)
  | .m6800_o68     => (199234000000000000, 950, 6800, 68000000000000, 2060000000000)
  | .m6820_o68     => (199234000000000000, 950, 6820, 68000000000000, 2060000000000)
  | .m7100_o68     => (196126000000000000, 950, 7100, 68000000000000, 2060000000000)
  | .m7600_o68     => (194461000000000000, 950, 7600, 68000000000000, 2060000000000)
  | .m6500_o69     => (202140000000000000, 950, 6500, 69000000000000, 2140000000000)
  | .m6800_o69     => (200017000000000000, 950, 6800, 69000000000000, 2140000000000)
  | .m6930_o69     => (198518000000000000, 950, 6930, 69000000000000, 2140000000000)
  | .m6960_o69     => (198466000000000000, 950, 6960, 69000000000000, 2140000000000)
  | .m6990_o69     => (198466000000000000, 950, 6990, 69000000000000, 2140000000000)
  | .m7050_o69     => (197845000000000000, 950, 7050, 69000000000000, 2140000000000)
  | .m7100_o69     => (197224000000000000, 950, 7100, 69000000000000, 2140000000000)
  | .m7150_o69     => (196618000000000000, 950, 7150, 69000000000000, 2140000000000)
  | .m7200_o69     => (196273000000000000, 950, 7200, 69000000000000, 2140000000000)
  | .m7250_o69     => (195707000000000000, 950, 7250, 69000000000000, 2140000000000)
  | .m7400_o69     => (194024000000000000, 950, 7400, 69000000000000, 2140000000000)
  | .m7510_o69     => (192907000000000000, 950, 7510, 69000000000000, 2140000000000)
  | .m7550_o69     => (192342000000000000, 950, 7550, 69000000000000, 2140000000000)
  | .m7640_o69     => (194452000000000000, 950, 7640, 69000000000000, 2140000000000)
  | .m7700_o69     => (191701000000000000, 950, 7700, 69000000000000, 2140000000000)
  | .m7740_o69     => (191680000000000000, 950, 7740, 69000000000000, 2140000000000)
  | .m7850_o69     => (191817000000000000, 950, 7850, 69000000000000, 2140000000000)
  | .m8000_o69     => (190742000000000000, 950, 8000, 69000000000000, 2140000000000)
  | .m8600_o69     => (185028000000000000, 950, 8600, 69000000000000, 2140000000000)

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
    (lo : 2292 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2371)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {newLoss newPrefix : ℕ} (cell : C10.ClassPointwise prof newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : checkBook newPrefix prof.degCap prof.widCap
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2) bk feeP eP vP = true) :
    Γ.card ≤ 274812061340023078 := by
  obtain ⟨P0⟩ := packet_split R hi noPoleBlock residues cell fee P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | ord_m3970_o65 => exact Band2283.OrdinaryClaim.count_ord_m3970_o65 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | ord_m4310_o66 => exact Band2283.OrdinaryClaim.count_ord_m4310_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | ord_m4840_o68 => exact Band2283.OrdinaryClaim.count_ord_m4840_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | ord_m5130_o69 => exact Band2283.OrdinaryClaim.count_ord_m5130_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5800_o66     => exact Band2283.MergeBook.count_m5800_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6650_o66     => exact Band2283.MergeBook.count_m6650_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6890_o66     => exact Band2283.MergeBook.count_m6890_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6960_o66     => exact Band2283.MergeBook.count_m6960_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7050_o66     => exact Band2283.MergeBook.count_m7050_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7170_o66     => exact Band2283.MergeBook.count_m7170_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7250_o66     => exact Band2283.MergeBook.count_m7250_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7650_o66     => exact Band2283.MergeBook.count_m7650_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7770_o66     => exact Band2283.MergeBook.count_m7770_o66 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m5830_o676    => exact Band2283.MergeBook.count_m5830_o676 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6440_o68     => exact Band2283.MergeBook.count_m6440_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6660_o68     => exact Band2283.MergeBook.count_m6660_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6800_o68     => exact Band2283.MergeBook.count_m6800_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6820_o68     => exact Band2283.MergeBook.count_m6820_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7100_o68     => exact Band2283.MergeBook.count_m7100_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7600_o68     => exact Band2283.MergeBook.count_m7600_o68 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6500_o69     => exact Band2283.MergeBook.count_m6500_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6800_o69     => exact Band2283.MergeBook.count_m6800_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6930_o69     => exact Band2283.MergeBook.count_m6930_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6960_o69     => exact Band2283.MergeBook.count_m6960_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6990_o69     => exact Band2283.MergeBook.count_m6990_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7050_o69     => exact Band2283.MergeBook.count_m7050_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7100_o69     => exact Band2283.MergeBook.count_m7100_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7150_o69     => exact Band2283.MergeBook.count_m7150_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7200_o69     => exact Band2283.MergeBook.count_m7200_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7250_o69     => exact Band2283.MergeBook.count_m7250_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7400_o69     => exact Band2283.MergeBook.count_m7400_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7510_o69     => exact Band2283.MergeBook.count_m7510_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7550_o69     => exact Band2283.MergeBook.count_m7550_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7640_o69     => exact Band2283.MergeBook.count_m7640_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7700_o69     => exact Band2283.MergeBook.count_m7700_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7740_o69     => exact Band2283.MergeBook.count_m7740_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7850_o69     => exact Band2283.MergeBook.count_m7850_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8000_o69     => exact Band2283.MergeBook.count_m8000_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8600_o69     => exact Band2283.MergeBook.count_m8600_o69 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2292 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2371)
    (noPoleBlock : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (noPoleProd : ∀ i : I, (poleProduct D).eval (algebraMap K L (K1.node i)) ≠ 0)
    (residues : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {newLoss newPrefix : ℕ} (cell : C10.ClassPointwise prof newLoss)
    (fee : C10.totalFee prof newLoss ≤ newPrefix)
    {feeP eP vP : ℕ}
    (P : NormalPiece F Crt
      (Γ.filter (fun γ => ∃ k : Fin 5,
        jetAt (R.slot k).out.exception (M.label γ) (F.scalar γ) = 0)) feeP eP vP)
    (hok : fitsAnyBook newPrefix prof.degCap prof.widCap
      (prof.retainedCredit 0) (prof.retainedCredit 1 + prof.retainedCredit 2) feeP eP vP = true) :
    Γ.card ≤ 274812061340023078 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues cell fee P hbk

end
end BookCloser

end Koala6972.Band2283.RescueSpecs
