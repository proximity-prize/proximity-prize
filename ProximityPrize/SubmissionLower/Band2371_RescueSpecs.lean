import ProximityPrize.SubmissionLower.Band2371_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band2371_OrdinaryClaim
import ProximityPrize.SubmissionLower.Band2371_MergeBook

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace Koala6977.Band2371.RescueSpecs

open K1 (I K)
open K1_14 (L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6977.Band2371.WideShrink (Profile Rows reprice_packet)
open Koala6977.Band2371.NormalMerge (NormalPiece packet_of_profile_and_piece)

inductive BookId where
  | ord_m0_o0
  | m7200_o0
  | m7600_o0
  | m8300_o0
  | m6500_o1
  | m7300_o1
  | m7500_o1
  | m7700_o1
  | m7900_o1
  | m7100_ona
  | m6000_o2
  | m7100_o2
  | m7350_o2
  | m7500_o2
  | m7650_o2
  | m7750_o2
  | m7900_o2
  | m8050_o2
  deriving DecidableEq

def allBooks : List BookId :=
  [.ord_m0_o0, .m7200_o0, .m7600_o0, .m8300_o0, .m6500_o1, .m7300_o1, .m7500_o1, .m7700_o1, .m7900_o1, .m7100_ona, .m6000_o2, .m7100_o2, .m7350_o2, .m7500_o2, .m7650_o2, .m7750_o2, .m7900_o2, .m8050_o2]

def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .ord_m0_o0 => (212950000000000000, 268, 3836, 99650000000000, 1932500000000)
  | .m7200_o0 => (204992000000000000, 950, 7200, 99650000000000, 1932500000000)
  | .m7600_o0 => (202170000000000000, 950, 7600, 99650000000000, 1932500000000)
  | .m8300_o0 => (195251000000000000, 950, 8300, 99650000000000, 1932500000000)
  | .m6500_o1 => (206369000000000000, 950, 6500, 101280000000000, 1940200000000)
  | .m7300_o1 => (205086000000000000, 950, 7300, 101280000000000, 1940200000000)
  | .m7500_o1 => (203257000000000000, 950, 7500, 101280000000000, 1940200000000)
  | .m7700_o1 => (201282000000000000, 950, 7700, 101280000000000, 1940200000000)
  | .m7900_o1 => (199306000000000000, 950, 7900, 101280000000000, 1940200000000)
  | .m7100_ona => (205234000000000000, 950, 7100, 103740000000000, 1952800000000)
  | .m6000_o2 => (207103000000000000, 950, 6000, 105360000000000, 1960300000000)
  | .m7100_o2 => (205326000000000000, 950, 7100, 105360000000000, 1960300000000)
  | .m7350_o2 => (204988000000000000, 950, 7350, 105360000000000, 1960300000000)
  | .m7500_o2 => (203510000000000000, 950, 7500, 105360000000000, 1960300000000)
  | .m7650_o2 => (202031000000000000, 950, 7650, 105360000000000, 1960300000000)
  | .m7750_o2 => (201046000000000000, 950, 7750, 105360000000000, 1960300000000)
  | .m7900_o2 => (199567000000000000, 950, 7900, 105360000000000, 1960300000000)
  | .m8050_o2 => (198089000000000000, 950, 8050, 105360000000000, 1960300000000)

def checkBook (pc dc wc oC sC : ℕ) (bk : BookId) (fP eP vP : ℕ) : Bool :=
  let (bf, bg, bmw, boc, bsc) := bookParams bk
  let pd := dc + eP
  let pw := wc + vP
  let pf := pc + fP + oC * eP + sC * vP
  Nat.ble pd bg && Nat.ble pw bmw && Nat.ble oC boc && Nat.ble sC bsc &&
  Nat.ble (pf + (boc - oC) * pd + (bsc - sC) * pw) bf

def fitsAnyBook (pc dc wc oC sC fP eP vP : ℕ) : Bool :=
  allBooks.any (fun bk => checkBook pc dc wc oC sC bk fP eP vP)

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
    Γ.card ≤ 274800672187783938 := by
  obtain ⟨P0⟩ := packet_of_profile_and_piece R hi noPoleBlock residues P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.1.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | ord_m0_o0 => exact Band2371.OrdinaryClaim.count_ord_m0_o0 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7200_o0 => exact Band2371.MergeBook.count_m7200_o0 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7600_o0 => exact Band2371.MergeBook.count_m7600_o0 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8300_o0 => exact Band2371.MergeBook.count_m8300_o0 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6500_o1 => exact Band2371.MergeBook.count_m6500_o1 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7300_o1 => exact Band2371.MergeBook.count_m7300_o1 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7500_o1 => exact Band2371.MergeBook.count_m7500_o1 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7700_o1 => exact Band2371.MergeBook.count_m7700_o1 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7900_o1 => exact Band2371.MergeBook.count_m7900_o1 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7100_ona => exact Band2371.MergeBook.count_m7100_ona F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m6000_o2 => exact Band2371.MergeBook.count_m6000_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7100_o2 => exact Band2371.MergeBook.count_m7100_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7350_o2 => exact Band2371.MergeBook.count_m7350_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7500_o2 => exact Band2371.MergeBook.count_m7500_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7650_o2 => exact Band2371.MergeBook.count_m7650_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7750_o2 => exact Band2371.MergeBook.count_m7750_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m7900_o2 => exact Band2371.MergeBook.count_m7900_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | m8050_o2 => exact Band2371.MergeBook.count_m8050_o2 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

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
    Γ.card ≤ 274800672187783938 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues P hbk

end
end BookCloser

end Koala6977.Band2371.RescueSpecs
