import ProximityPrize.SubmissionLower.Band2283_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band2283_RescueSrc
import ProximityPrize.SubmissionLower.Order2_6972Small

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Stage Catalogue & Entry Structures (`Band2283_RescuePlansCore`)

Compact 9-constructor `StageId` (`h0, hR, h1p, w4, d4, wd, dd, k3, solo (Fin 56)`),
`stageOfId`, `stageAllowed`, `EarlyEntry`, `NormalEntry`, and helper avoidance lemmas.
-/

namespace Koala6972.Band2283.RescuePlans

open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6972.Band2283.Helper5 (helperBank helperReserve helperCutoff auxBank1 aux1Reserve aux1Cutoff)
open Koala6972.Band2283.RescueSpecsCore (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Koala6972.Band2283.NormalMerge (NormalPiece)
open Far6969RescueGeometry (Model Family word)

inductive StageId where
  | h0 (k : Fin 5)
  | hR (k : Fin 5)
  | h1p
  | w4
  | d4
  | wd
  | dd
  | k3
  | solo (idx : Fin 56)
  deriving DecidableEq

def soloStage (idx : Fin 56) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankS2_0 17000, 0)
  | 1 => (RescueSrc.bankS2_1 34000, 10)
  | 2 => (RescueSrc.bankS2_2 52000, 25)
  | 3 => (RescueSrc.bankS2_3 113000, 65)
  | 4 => (RescueSrc.bankS2_4 171000, 110)
  | 5 => (RescueSrc.bankS2_6 465000, 300)
  | 6 => (RescueSrc.bankS2_6 382000, 450)
  | 7 => (RescueSrc.bankS2_6 350000, 625)
  | 8 => (RescueSrc.bankS2_6 335000, 800)
  | 9 => (RescueSrc.bankS3_0 30000, 0)
  | 10 => (RescueSrc.bankS3_1 55000, 10)
  | 11 => (RescueSrc.bankS3_2 133000, 35)
  | 12 => (RescueSrc.bankS3_3 303000, 85)
  | 13 => (RescueSrc.bankS3_4 455000, 150)
  | 14 => (RescueSrc.bankS3_5 695000, 225)
  | 15 => (RescueSrc.bankS3_0 22000, 0)
  | 16 => (RescueSrc.bankS3_1 41000, 10)
  | 17 => (RescueSrc.bankS3_2 93000, 35)
  | 18 => (RescueSrc.bankS3_3 202000, 85)
  | 19 => (RescueSrc.bankS3_4 320000, 150)
  | 20 => (RescueSrc.bankS3_5 600000, 250)
  | 21 => (RescueSrc.bankS3_5 510000, 300)
  | 22 => (RescueSrc.bankS3_5 430000, 380)
  | 23 => (RescueSrc.bankS3_5 370000, 450)
  | 24 => (RescueSrc.bankS3_0 22500, 0)
  | 25 => (RescueSrc.bankS3_1 45000, 10)
  | 26 => (RescueSrc.bankS3_2 95000, 35)
  | 27 => (RescueSrc.bankS3_3 195000, 85)
  | 28 => (RescueSrc.bankS3_4 335000, 150)
  | 29 => (RescueSrc.bankS3_5 995000, 425)
  | 30 => (RescueSrc.bankS3_5 855000, 450)
  | 31 => (RescueSrc.bankS3_5 445000, 400)
  | 32 => (RescueSrc.bankS3_5 350000, 500)
  | 33 => (PairBanks.bankP5 137000, 220)
  | 34 => (PairBanks.bankP5 125000, 220)
  | 35 => (RescueSrc.bankM16 245000, 380)
  | 36 => (PairBanks.bankP5 107000, 250)
  | 37 => (RescueSrc.bankS3_0 16500, 0)
  | 38 => (RescueSrc.bankS3_1 33500, 10)
  | 39 => (RescueSrc.bankS3_2 69000, 35)
  | 40 => (RescueSrc.bankS3_3 140000, 85)
  | 41 => (RescueSrc.bankS3_4 246000, 150)
  | 42 => (RescueSrc.bankS3_5 810000, 625)
  | 43 => (RescueSrc.bankS3_5 550000, 225)
  | 44 => (RescueSrc.bankS3_0 14000, 0)
  | 45 => (RescueSrc.bankS3_1 30500, 10)
  | 46 => (RescueSrc.bankS3_2 59500, 35)
  | 47 => (RescueSrc.bankS3_3 119000, 85)
  | 48 => (RescueSrc.bankS3_4 211000, 150)
  | 49 => (RescueSrc.bankS3_5 855000, 875)
  | 50 => (RescueSrc.bankS3_5 550000, 225)
  | 51 => (RescueSrc.bankS3_5 550000, 225)
  | 52 => (RescueSrc.bankS3_5 310000, 575)
  | 53 => (RescueSrc.bankS3_5 290000, 600)
  | 54 => (PairBanks.bankP5 330000, 280)
  | 55 => (PairBanks.bankP5 170000, 280)
  | _ => (RescueSrc.bankS2_0 17000, 0)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .h1p  => (auxBank1, aux1Reserve)
  | .w4   => (PairBanks.reqW4.bank, 369)
  | .d4   => (PairBanks.reqD4.bank, 522)
  | .wd   => (PairBanks.bankWDeep, PairBanks.resWDeep)
  | .dd   => (PairBanks.bankDDeep, PairBanks.resDDeep)
  | .k3   => (HelperForbid.bankK3, 20)
  | .solo idx => soloStage idx

/-- Exact decidable stage permission predicate for `(amask, wMode, dMode, hh1p, a, slo, allowS2)`.
`wMode = 1` grants `w4`, `wMode = 2` grants `wd` (and `dMode` similarly for `d4`/`dd`). -/
def stageAllowed (amask wMode dMode : ℕ) (hh1p : Bool) (a slo : ℕ) (allowS2 : Bool) : StageId → Bool
  | .h0 k => ((amask >>> k.val) &&& 1) == 1
  | .hR k => ((amask >>> k.val) &&& 1) == 1
  | .h1p  => hh1p
  | .w4   => wMode == 1
  | .d4   => dMode == 1
  | .wd   => wMode == 2
  | .dd   => dMode == 2
  | .k3   =>
    (a == 2 && Nat.ble 41 slo) || (a == 3 && Nat.ble 39 slo) ||
    (a == 4 && Nat.ble 31 slo) || (a == 5 && Nat.ble 17 slo) ||
    (Nat.ble 6 a && Nat.ble 1 slo)
  | .solo idx =>
    let n := idx.val
    if n < 5 then allowS2 && a == 2 && Nat.ble 31 slo
    else if n == 5 then allowS2 && a == 2 && Nat.ble 31 slo
    else if n == 6 then allowS2 && a == 2 && Nat.ble 36 slo
    else if n == 7 then allowS2 && a == 2 && Nat.ble 42 slo
    else if n == 8 then allowS2 && a == 2 && Nat.ble 49 slo
    else if n < 15 then a == 3 && Nat.ble 24 slo
    else if n < 21 then a == 3 && Nat.ble 26 slo
    else if n == 21 then a == 3 && Nat.ble 29 slo
    else if n == 22 then a == 3 && Nat.ble 35 slo
    else if n == 23 then a == 3 && Nat.ble 40 slo
    else if n < 30 then a == 4 && Nat.ble 16 slo
    else if n == 30 then a == 4 && Nat.ble 20 slo
    else if n == 31 then a == 4 && Nat.ble 26 slo
    else if n == 32 then a == 4 && Nat.ble 34 slo
    else if n == 33 then a == 4 && Nat.ble 37 slo
    else if n == 34 then a == 4 && Nat.ble 38 slo
    else if n == 35 then a == 4 && Nat.ble 39 slo
    else if n == 36 then a == 4 && Nat.ble 44 slo
    else if n < 43 then a == 5 && Nat.ble 13 slo
    else if n == 43 then a == 5 && Nat.ble 9 slo
    else if n < 50 then a == 6 && Nat.ble 9 slo
    else if n == 50 then a == 6 && Nat.ble 7 slo
    else if n == 51 then a == 7 && Nat.ble 6 slo
    else if n == 52 then a == 3 && Nat.ble 43 slo
    else if n == 53 then a == 3 && Nat.ble 45 slo
    else if n == 54 then a == 5 && Nat.ble 25 slo
    else a == 5 && Nat.ble 35 slo

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2315) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179711 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  fin_cases k <;> dsimp [helperCutoff, helperBank, Helper5.bankAt, helperReserve,
    Lower6960.HelperSource.cutoffCount] <;> omega

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179711 h (helperReserve k) - 1), ¬ G ∣ Q := by
  have hcut : Lower6960.HelperSource.cutoffCount (helperBank k).shape 179711 h (helperReserve k) - 1 =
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
  totalCap : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def EarlyEntry.toSpec (e : EarlyEntry) : EarlySpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.stop, e.fee, e.lossCap, e.ptCap, e.c0, e.c1,
   e.eStop, e.vStop, e.totalCap, e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def EarlyEntry.ok (e : EarlyEntry) : Bool := e.toSpec.ok

def dummyEarly : EarlyEntry := ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩

structure NormalEntry where
  ids : List StageId
  a : ℕ
  s : ℕ
  fee : ℕ
  lossCap : ℕ
  ptCap : ℕ
  eStop : ℕ
  vStop : ℕ
  τNum : ℕ
  τDen : ℕ
  scaleNum : ℕ
  scaleDen : ℕ

def NormalEntry.toSpec (e : NormalEntry) : NormalSpec :=
  ⟨e.ids.map stageOfId, e.a, e.s, e.fee, e.lossCap, e.ptCap, e.eStop, e.vStop,
   e.τNum, e.τDen, e.scaleNum, e.scaleDen⟩

def NormalEntry.ok (e : NormalEntry) : Bool := e.toSpec.ok

def dummyNorm : NormalEntry := ⟨[], 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1⟩

end Koala6972.Band2283.RescuePlans
