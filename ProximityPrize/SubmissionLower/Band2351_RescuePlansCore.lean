import ProximityPrize.SubmissionLower.Band2351_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band2351_RescueSrc
import ProximityPrize.SubmissionLower.Band2351_HelperForbid2
import ProximityPrize.SubmissionLower.Band2351_Order2Small

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Stage Catalogue & Entry Structures (`Band2351_RescuePlansCore`)

Compact 8-constructor `StageId` (`h0, hR, h1p, w4, d4, wd, dd, solo (Fin 77)`),
`stageOfId`, `stageAllowed`, `EarlyEntry`, `NormalEntry`, and helper avoidance lemmas.
-/

namespace Koala6976.Band2351.RescuePlans

open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open _root_.Lower6960 Research6969 Research6966
open Koala6976.Band2351.Helper5 (helperBank helperReserve helperCutoff)
open Koala6976.Band2351.HelperForbid2 (auxBank1 aux1Reserve aux1Cutoff)
open Koala6976.Band2351.RescueSpecsCore (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Koala6976.Band2351.NormalMerge (NormalPiece)
open Lower6960.Far6969RescueGeometry (Model Family word)

inductive StageId where
  | h0 (k : Fin 5)
  | hR (k : Fin 5)
  | h1p
  | w4
  | d4
  | wd
  | dd
  | solo (idx : Fin 77)
  deriving DecidableEq

def soloStage (idx : Fin 77) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.soloBank_0, 0)
  | 1 => (RescueSrc.soloBank_1, 10)
  | 2 => (RescueSrc.soloBank_2, 25)
  | 3 => (RescueSrc.soloBank_3, 65)
  | 4 => (RescueSrc.soloBank_4, 100)
  | 5 => (RescueSrc.soloBank_5, 300)
  | 6 => (RescueSrc.soloBank_6, 450)
  | 7 => (RescueSrc.soloBank_7, 625)
  | 8 => (RescueSrc.soloBank_8, 800)
  | 9 => (RescueSrc.soloBank_9, 0)
  | 10 => (RescueSrc.soloBank_10, 10)
  | 11 => (RescueSrc.soloBank_11, 35)
  | 12 => (RescueSrc.soloBank_12, 85)
  | 13 => (RescueSrc.soloBank_13, 150)
  | 14 => (RescueSrc.soloBank_14, 225)
  | 15 => (RescueSrc.soloBank_15, 0)
  | 16 => (RescueSrc.soloBank_16, 10)
  | 17 => (RescueSrc.soloBank_17, 35)
  | 18 => (RescueSrc.soloBank_18, 85)
  | 19 => (RescueSrc.soloBank_19, 150)
  | 20 => (RescueSrc.soloBank_20, 250)
  | 21 => (RescueSrc.soloBank_21, 260)
  | 22 => (RescueSrc.soloBank_22, 380)
  | 23 => (RescueSrc.soloBank_23, 450)
  | 24 => (RescueSrc.soloBank_24, 0)
  | 25 => (RescueSrc.soloBank_25, 10)
  | 26 => (RescueSrc.soloBank_26, 35)
  | 27 => (RescueSrc.soloBank_27, 85)
  | 28 => (RescueSrc.soloBank_28, 150)
  | 29 => (RescueSrc.soloBank_29, 425)
  | 30 => (RescueSrc.soloBank_30, 450)
  | 31 => (RescueSrc.soloBank_31, 400)
  | 32 => (RescueSrc.soloBank_32, 500)
  | 33 => (RescueSrc.soloBank_33, 220)
  | 34 => (RescueSrc.soloBank_34, 220)
  | 35 => (RescueSrc.soloBank_35, 380)
  | 36 => (RescueSrc.soloBank_36, 250)
  | 37 => (RescueSrc.soloBank_37, 0)
  | 38 => (RescueSrc.soloBank_38, 10)
  | 39 => (RescueSrc.soloBank_39, 35)
  | 40 => (RescueSrc.soloBank_40, 85)
  | 41 => (RescueSrc.soloBank_41, 150)
  | 42 => (RescueSrc.soloBank_42, 625)
  | 43 => (RescueSrc.soloBank_43, 225)
  | 44 => (RescueSrc.soloBank_44, 0)
  | 45 => (RescueSrc.soloBank_45, 10)
  | 46 => (RescueSrc.soloBank_46, 35)
  | 47 => (RescueSrc.soloBank_47, 85)
  | 48 => (RescueSrc.soloBank_48, 150)
  | 49 => (RescueSrc.soloBank_49, 875)
  | 50 => (RescueSrc.soloBank_50, 225)
  | 51 => (RescueSrc.soloBank_51, 225)
  | 52 => (RescueSrc.soloBank_52, 575)
  | 53 => (RescueSrc.soloBank_53, 600)
  | 54 => (RescueSrc.soloBank_54, 280)
  | 55 => (RescueSrc.soloBank_55, 280)
  | 56 => (RescueSrc.soloBank_56, 175)
  | 57 => (RescueSrc.soloBank_57, 300)
  | 58 => (RescueSrc.soloBank_58, 350)
  | 59 => (RescueSrc.soloBank_59, 400)
  | 60 => (RescueSrc.soloBank_60, 700)
  | 61 => (RescueSrc.soloBank_61, 110)
  | 62 => (RescueSrc.soloBank_62, 150)
  | 63 => (RescueSrc.soloBank_63, 450)
  | 64 => (RescueSrc.soloBank_64, 450)
  | 65 => (RescueSrc.soloBank_65, 550)
  | 66 => (RescueSrc.soloBank_66, 600)
  | 67 => (RescueSrc.soloBank_67, 350)
  | 68 => (RescueSrc.soloBank_68, 400)
  | 69 => (RescueSrc.soloBank_69, 450)
  | 70 => (RescueSrc.soloBank_70, 350)
  | 71 => (RescueSrc.soloBank_71, 190)
  | 72 => (RescueSrc.soloBank_72, 210)
  | 73 => (RescueSrc.soloBank_73, 25)
  | 74 => (RescueSrc.soloBank_74, 60)
  | 75 => (RescueSrc.soloBank_75, 120)
  | 76 => (RescueSrc.soloBank_76, 280)
  | _ => (RescueSrc.soloBank_0, 0)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .h1p  => (auxBank1, aux1Reserve)
  | .w4   => (PairBanks.reqW4.bank, 375)
  | .d4   => (PairBanks.reqD4.bank, 521)
  | .wd   => (PairBanks.bankWDeep, PairBanks.resWDeep)
  | .dd   => (PairBanks.bankDDeep, PairBanks.resDDeep)
  | .solo idx => soloStage idx

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2428) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (_root_.Lower6960.HelperSource.cutoffCount (helperBank k).shape 179662 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  fin_cases k <;> dsimp [helperCutoff, helperBank, Helper5.bankAt, helperReserve,
    _root_.Lower6960.HelperSource.cutoffCount] <;> omega

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (_root_.Lower6960.HelperSource.cutoffCount (helperBank k).shape 179662 h (helperReserve k) - 1), ¬ G ∣ Q := by
  have hcut : _root_.Lower6960.HelperSource.cutoffCount (helperBank k).shape 179662 h (helperReserve k) - 1 =
      helperCutoff k h := by fin_cases k <;> rfl
  rw [hcut]; exact hav

structure EarlyEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  stop : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  c0 : ℕ
  c1 : ℕ
  eStop : ℕ
  vStop : ℕ
  baseTotal : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

/-- The first wide bank has smaller seed degree at height 2371. Spend part of
the resulting prefix savings on the increased curve tariffs. Each entry is
still checked against the actual tariffs by EarlySpec.ok or NormalSpec.ok. -/
def EarlyEntry.totalCap (e : EarlyEntry) : ℕ := e.baseTotal + 80000000000000

def EarlyEntry.toSpec (e : EarlyEntry) : EarlySpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.stop, e.fee + 40000000000000, e.lossCap + 30000000000000, e.ptCap, e.c0, e.c1,
   e.eStop, e.vStop, e.totalCap, e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def EarlyEntry.ok (e : EarlyEntry) : Bool := e.toSpec.ok

def dummyEarly : EarlyEntry := ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩

structure NormalEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  baseFee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  eStop : ℕ
  vStop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def NormalEntry.fee (e : NormalEntry) : ℕ := e.baseFee + 40000000000000

def NormalEntry.toSpec (e : NormalEntry) : NormalSpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.fee, e.lossCap + 30000000000000, e.ptCap, e.eStop, e.vStop,
   e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def NormalEntry.ok (e : NormalEntry) : Bool := e.toSpec.ok

def dummyNorm : NormalEntry := ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩

end Koala6976.Band2351.RescuePlans
