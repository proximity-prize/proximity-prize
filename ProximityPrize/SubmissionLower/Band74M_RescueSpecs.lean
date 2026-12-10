import ProximityPrize.SubmissionLower.Band74M_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band74M_Books0Claim
import ProximityPrize.SubmissionLower.Band74M_Books1Claim
import ProximityPrize.SubmissionLower.Band74M_Books2Claim
import ProximityPrize.SubmissionLower.Band74M_Books3Claim
import ProximityPrize.SubmissionLower.Band74M_Books4Claim
import ProximityPrize.SubmissionLower.Band74M_Books5Claim
import ProximityPrize.SubmissionLower.Band74M_Books6Claim
import ProximityPrize.SubmissionLower.Band74M_Books7Claim
import ProximityPrize.SubmissionLower.Band74M_Packet

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6974.Band74M.RescueSpecs

open K1 (I K)
open K1_14 (L jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL poleProduct)
open _root_.Lower6960 _root_.Research6969
open Far6969RescueGeometry (Model Family)
open Koala6974.Band74M.WideShrink (Profile Rows reprice_packet)
open Koala6974.Band74M.NormalMerge (NormalPiece)
open Koala6974.Band74M.Packet (packet_split)

inductive BookId where
  | z302_t0_5200
  | z950_t0_5200
  | z950_t0_5450
  | z950_t0_5700
  | z950_t0_5950
  | z950_t0_6200
  | z950_t0_6450
  | z950_t0_6700
  | z950_t0_6950
  | z950_t0_7200
  | z950_t0_7450
  | z950_t0_7700
  | z950_t0_8200
  | z950_t0_8450
  | z950_t0_8700
  | z950_t0_8950
  | z950_t0_9200
  | z950_t0_9450
  | z302_t1_5200
  | z950_t1_5200
  | z950_t1_5450
  | z950_t1_5700
  | z950_t1_5950
  | z950_t1_6200
  | z950_t1_6450
  | z950_t1_6700
  | z950_t1_6950
  | z950_t1_7200
  | z950_t1_7450
  | z950_t1_7700
  | z950_t1_8200
  | z950_t1_8450
  | z950_t1_8700
  | z950_t1_8950
  | z950_t1_9200
  | z302_t2_5200
  | z950_t2_5700
  | z950_t2_5950
  | z950_t2_6200
  | z950_t2_6450
  | z950_t2_6700
  | z950_t2_6950
  | z950_t2_7200
  | z950_t2_7450
  | z950_t2_7700
  | z950_t2_8200
  | z950_t2_8450
  | z950_t2_8700
  | z950_t2_8950
  | z302_t3_5600
  | z950_t3_6200
  | z950_t3_6450
  | z950_t3_6700
  | z950_t3_6950
  | z950_t3_7200
  | z950_t3_7450
  | z950_t3_7700
  | z950_t3_8200
  | z950_t3_8450
  | z950_t3_8700
  | z950_t3_8950
  deriving DecidableEq

def allBooks : List BookId := [.z302_t0_5200, .z950_t0_5200, .z950_t0_5450, .z950_t0_5700, .z950_t0_5950, .z950_t0_6200, .z950_t0_6450, .z950_t0_6700, .z950_t0_6950, .z950_t0_7200, .z950_t0_7450, .z950_t0_7700, .z950_t0_8200, .z950_t0_8450, .z950_t0_8700, .z950_t0_8950, .z950_t0_9200, .z950_t0_9450, .z302_t1_5200, .z950_t1_5200, .z950_t1_5450, .z950_t1_5700, .z950_t1_5950, .z950_t1_6200, .z950_t1_6450, .z950_t1_6700, .z950_t1_6950, .z950_t1_7200, .z950_t1_7450, .z950_t1_7700, .z950_t1_8200, .z950_t1_8450, .z950_t1_8700, .z950_t1_8950, .z950_t1_9200, .z302_t2_5200, .z950_t2_5700, .z950_t2_5950, .z950_t2_6200, .z950_t2_6450, .z950_t2_6700, .z950_t2_6950, .z950_t2_7200, .z950_t2_7450, .z950_t2_7700, .z950_t2_8200, .z950_t2_8450, .z950_t2_8700, .z950_t2_8950, .z302_t3_5600, .z950_t3_6200, .z950_t3_6450, .z950_t3_6700, .z950_t3_6950, .z950_t3_7200, .z950_t3_7450, .z950_t3_7700, .z950_t3_8200, .z950_t3_8450, .z950_t3_8700, .z950_t3_8950]

def bookParams : BookId → ℕ × ℕ × ℕ × ℕ × ℕ
  | .z302_t0_5200 => (179910308693135522, 302, 5200, 48884371420000, 1511580038635)
  | .z950_t0_5200 => (179910308691512930, 950, 5200, 48884371420000, 1511580038635)
  | .z950_t0_5450 => (178765813954793180, 950, 5450, 48884371420000, 1511580038635)
  | .z950_t0_5700 => (177621319218073430, 950, 5700, 48884371420000, 1511580038635)
  | .z950_t0_5950 => (176476824481353680, 950, 5950, 48884371420000, 1511580038635)
  | .z950_t0_6200 => (175332329744633930, 950, 6200, 48884371420000, 1511580038635)
  | .z950_t0_6450 => (174187835007914180, 950, 6450, 48884371420000, 1511580038635)
  | .z950_t0_6700 => (173043340271194430, 950, 6700, 48884371420000, 1511580038635)
  | .z950_t0_6950 => (171898845534474680, 950, 6950, 48884371420000, 1511580038635)
  | .z950_t0_7200 => (170754350797754930, 950, 7200, 48884371420000, 1511580038635)
  | .z950_t0_7450 => (168785667863442566, 950, 7450, 48884371420000, 1511580038635)
  | .z950_t0_7700 => (165180207196607816, 950, 7700, 48884371420000, 1511580038635)
  | .z950_t0_8200 => (164790817444589663, 950, 8200, 48884371420000, 1511580038635)
  | .z950_t0_8450 => (163497220199502151, 950, 8450, 48884371420000, 1511580038635)
  | .z950_t0_8700 => (160163424602874901, 950, 8700, 48884371420000, 1511580038635)
  | .z950_t0_8950 => (156829629006247651, 950, 8950, 48884371420000, 1511580038635)
  | .z950_t0_9200 => (153495833409620401, 950, 9200, 48884371420000, 1511580038635)
  | .z950_t0_9450 => (150162037812993151, 950, 9450, 48884371420000, 1511580038635)
  | .z302_t1_5200 => (179941392684393522, 302, 5200, 49951249600000, 1501144218800)
  | .z950_t1_5200 => (179941392682770930, 950, 5200, 49951249600000, 1501144218800)
  | .z950_t1_5450 => (178794288991092430, 950, 5450, 49951249600000, 1501144218800)
  | .z950_t1_5700 => (177647185299413930, 950, 5700, 49951249600000, 1501144218800)
  | .z950_t1_5950 => (176500081607735430, 950, 5950, 49951249600000, 1501144218800)
  | .z950_t1_6200 => (175352977916056930, 950, 6200, 49951249600000, 1501144218800)
  | .z950_t1_6450 => (174205874224378430, 950, 6450, 49951249600000, 1501144218800)
  | .z950_t1_6700 => (173058770532699930, 950, 6700, 49951249600000, 1501144218800)
  | .z950_t1_6950 => (171911666841021430, 950, 6950, 49951249600000, 1501144218800)
  | .z950_t1_7200 => (170764563149342930, 950, 7200, 49951249600000, 1501144218800)
  | .z950_t1_7450 => (168738860472891816, 950, 7450, 49951249600000, 1501144218800)
  | .z950_t1_7700 => (165130790851098316, 950, 7700, 49951249600000, 1501144218800)
  | .z950_t1_8200 => (164741119331944618, 950, 8200, 49951249600000, 1501144218800)
  | .z950_t1_8450 => (163438910110936401, 950, 8450, 49951249600000, 1501144218800)
  | .z950_t1_8700 => (160102505559350401, 950, 8700, 49951249600000, 1501144218800)
  | .z950_t1_8950 => (156766101007764401, 950, 8950, 49951249600000, 1501144218800)
  | .z950_t1_9200 => (153429696456178401, 950, 9200, 49951249600000, 1501144218800)
  | .z302_t2_5200 => (180030194684885522, 302, 5200, 51521028920000, 1494071075510)
  | .z950_t2_5700 => (177732450728260930, 950, 5700, 51521028920000, 1494071075510)
  | .z950_t2_5950 => (176583578750759930, 950, 5950, 51521028920000, 1494071075510)
  | .z950_t2_6200 => (175434706773258930, 950, 6200, 51521028920000, 1494071075510)
  | .z950_t2_6450 => (174285834795757930, 950, 6450, 51521028920000, 1494071075510)
  | .z950_t2_6700 => (173136962818256930, 950, 6700, 51521028920000, 1494071075510)
  | .z950_t2_6950 => (171988090840755930, 950, 6950, 51521028920000, 1494071075510)
  | .z950_t2_7200 => (170839218863254930, 950, 7200, 51521028920000, 1494071075510)
  | .z950_t2_7450 => (168731689155661316, 950, 7450, 51521028920000, 1494071075510)
  | .z950_t2_7700 => (165121851248045316, 950, 7700, 51521028920000, 1494071075510)
  | .z950_t2_8200 => (164731988754022788, 950, 8200, 51521028920000, 1494071075510)
  | .z950_t2_8450 => (163423095871095901, 950, 8450, 51521028920000, 1494071075510)
  | .z950_t2_8700 => (160084923033687401, 950, 8700, 51521028920000, 1494071075510)
  | .z950_t2_8950 => (156746750196278901, 950, 8950, 51521028920000, 1494071075510)
  | .z302_t3_5600 => (178262476012651922, 302, 5600, 52803343680000, 1488337381040)
  | .z950_t3_6200 => (175501743048344930, 950, 6200, 52803343680000, 1488337381040)
  | .z950_t3_6450 => (174351437647226430, 950, 6450, 52803343680000, 1488337381040)
  | .z950_t3_6700 => (173201132246107930, 950, 6700, 52803343680000, 1488337381040)
  | .z950_t3_6950 => (172050826844989430, 950, 6950, 52803343680000, 1488337381040)
  | .z950_t3_7200 => (170900521443870930, 950, 7200, 52803343680000, 1488337381040)
  | .z950_t3_7450 => (168726160259899816, 950, 7450, 52803343680000, 1488337381040)
  | .z950_t3_7700 => (165114888928666316, 950, 7700, 52803343680000, 1488337381040)
  | .z950_t3_8200 => (164724871624893098, 950, 8200, 52803343680000, 1488337381040)
  | .z950_t3_8450 => (163410550966104401, 950, 8450, 52803343680000, 1488337381040)
  | .z950_t3_8700 => (160070944705078401, 950, 8700, 52803343680000, 1488337381040)
  | .z950_t3_8950 => (156731338444052401, 950, 8950, 52803343680000, 1488337381040)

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
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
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
    Γ.card ≤ 274810748965743957 := by
  obtain ⟨P0⟩ := packet_split R hi noPoleBlock residues cell fee P
  unfold checkBook at hok
  simp only [Bool.and_eq_true] at hok
  have hdeg := Nat.le_of_ble_eq_true hok.1.1
  have hwid := Nat.le_of_ble_eq_true hok.1.2
  have hbill := Nat.le_of_ble_eq_true hok.2
  cases bk with
  | z302_t0_5200 => exact Koala6974.Band74M.Books0Claim.count_z302_t0_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_5200 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_5450 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_5450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_5700 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_5700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_5950 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_5950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_6200 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_6200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_6450 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_6450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_6700 => exact Koala6974.Band74M.Books0Claim.count_z950_t0_6700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_6950 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_6950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_7200 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_7450 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_7450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_7700 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_7700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_8200 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_8200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_8450 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_8450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_8700 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_8700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_8950 => exact Koala6974.Band74M.Books1Claim.count_z950_t0_8950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_9200 => exact Koala6974.Band74M.Books2Claim.count_z950_t0_9200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t0_9450 => exact Koala6974.Band74M.Books2Claim.count_z950_t0_9450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_t1_5200 => exact Koala6974.Band74M.Books2Claim.count_z302_t1_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_5200 => exact Koala6974.Band74M.Books2Claim.count_z950_t1_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_5450 => exact Koala6974.Band74M.Books2Claim.count_z950_t1_5450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_5700 => exact Koala6974.Band74M.Books2Claim.count_z950_t1_5700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_5950 => exact Koala6974.Band74M.Books2Claim.count_z950_t1_5950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_6200 => exact Koala6974.Band74M.Books2Claim.count_z950_t1_6200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_6450 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_6450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_6700 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_6700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_6950 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_6950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_7200 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_7450 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_7450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_7700 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_7700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_8200 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_8200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_8450 => exact Koala6974.Band74M.Books3Claim.count_z950_t1_8450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_8700 => exact Koala6974.Band74M.Books4Claim.count_z950_t1_8700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_8950 => exact Koala6974.Band74M.Books4Claim.count_z950_t1_8950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t1_9200 => exact Koala6974.Band74M.Books4Claim.count_z950_t1_9200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_t2_5200 => exact Koala6974.Band74M.Books4Claim.count_z302_t2_5200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_5700 => exact Koala6974.Band74M.Books4Claim.count_z950_t2_5700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_5950 => exact Koala6974.Band74M.Books4Claim.count_z950_t2_5950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_6200 => exact Koala6974.Band74M.Books4Claim.count_z950_t2_6200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_6450 => exact Koala6974.Band74M.Books4Claim.count_z950_t2_6450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_6700 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_6700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_6950 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_6950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_7200 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_7450 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_7450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_7700 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_7700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_8200 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_8200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_8450 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_8450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_8700 => exact Koala6974.Band74M.Books5Claim.count_z950_t2_8700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t2_8950 => exact Koala6974.Band74M.Books6Claim.count_z950_t2_8950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z302_t3_5600 => exact Koala6974.Band74M.Books6Claim.count_z302_t3_5600 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_6200 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_6200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_6450 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_6450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_6700 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_6700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_6950 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_6950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_7200 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_7200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_7450 => exact Koala6974.Band74M.Books6Claim.count_z950_t3_7450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_7700 => exact Koala6974.Band74M.Books7Claim.count_z950_t3_7700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_8200 => exact Koala6974.Band74M.Books7Claim.count_z950_t3_8200 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_8450 => exact Koala6974.Band74M.Books7Claim.count_z950_t3_8450 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_8700 => exact Koala6974.Band74M.Books7Claim.count_z950_t3_8700 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues
  | z950_t3_8950 => exact Koala6974.Band74M.Books7Claim.count_z950_t3_8950 F Crt (Classical.choice (reprice_packet P0 hdeg hwid hbill)) lo hi noPoleProd residues

theorem count_of_fitsAnyBook {prof : Profile} {u del} {M : Model u del} {Γ : Finset K}
    {F : Family M Γ} {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    (R : Rows prof F Crt)
    (lo : 2277 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2290)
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
    Γ.card ≤ 274810748965743957 := by
  unfold fitsAnyBook at hok
  obtain ⟨bk, _, hbk⟩ := List.any_eq_true.mp hok
  exact count_of_bookId R bk lo hi noPoleBlock noPoleProd residues cell fee P hbk

end
end BookCloser

end Koala6974.Band74M.RescueSpecs

end Band74M
