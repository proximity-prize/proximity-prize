import ProximityPrize.SubmissionLower.Band73_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band73_RescueSrc
import ProximityPrize.SubmissionLower.Band73_O2Small

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Stage Catalogue & Entry Structures (`Band73_RescuePlansCore`)

Compact 10-constructor `StageId` (`h0, hR, h1p, w4, d4, wd, dd, k3, k3z, solo (Fin 56)`; `k3z` = the `k3` bank at
reserve 0, a reserve-0 opening stage for the classes where `k3` is allowed, needed by Case II `a = 2`, `s ≥ 49`),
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
  | k3z
  | solo (idx : Fin 56)
  deriving DecidableEq

def soloStage (idx : Fin 56) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankS2_0 17700, 0)
  | 1 => (RescueSrc.bankS2_1 34000, 6)
  | 2 => (RescueSrc.bankS2_2 52000, 19)
  | 3 => (RescueSrc.bankS2_3 113000, 57)
  | 4 => (RescueSrc.bankS2_4 171000, 92)
  | 5 => (RescueSrc.bankS2_6 465000, 274)
  | 6 => (RescueSrc.bankS2_6 382000, 435)
  | 7 => (RescueSrc.bankS2_6 350000, 616)
  | 8 => (RescueSrc.bankS2_6 335000, 800)
  | 9 => (RescueSrc.bankS3_0 43300, 0)
  | 10 => (RescueSrc.bankS3_1 55000, 7)
  | 11 => (RescueSrc.bankS3_2 133000, 29)
  | 12 => (RescueSrc.bankS3_3 303000, 73)
  | 13 => (RescueSrc.bankS3_4 455000, 128)
  | 14 => (RescueSrc.bankS3_5 695000, 196)
  | 15 => (RescueSrc.bankS3_0 26800, 0)
  | 16 => (RescueSrc.bankS3_1 41000, 7)
  | 17 => (RescueSrc.bankS3_2 93000, 29)
  | 18 => (RescueSrc.bankS3_3 202000, 73)
  | 19 => (RescueSrc.bankS3_4 320000, 128)
  | 20 => (RescueSrc.bankS3_5 600000, 221)
  | 21 => (RescueSrc.bankS3_5 510000, 273)
  | 22 => (RescueSrc.bankS3_5 430000, 380)
  | 23 => (RescueSrc.bankS3_5 370000, 450)
  | 24 => (RescueSrc.bankS3_0 23900, 0)
  | 25 => (RescueSrc.bankS3_1 45000, 7)
  | 26 => (RescueSrc.bankS3_2 95000, 30)
  | 27 => (RescueSrc.bankS3_3 195000, 74)
  | 28 => (RescueSrc.bankS3_4 335000, 129)
  | 29 => (RescueSrc.bankS3_5 995000, 399)
  | 30 => (RescueSrc.bankS3_5 855000, 420)
  | 31 => (RescueSrc.bankS3_5 445000, 380)
  | 32 => (RescueSrc.bankS3_5 350000, 495)
  | 33 => (PairBanks.bankP5 137000, 217)
  | 34 => (PairBanks.bankP5 125000, 217)
  | 35 => (RescueSrc.bankM16 245000, 366)
  | 36 => (PairBanks.bankP5 107000, 247)
  | 37 => (RescueSrc.bankS3_0 17100, 0)
  | 38 => (RescueSrc.bankS3_1 33500, 7)
  | 39 => (RescueSrc.bankS3_2 69000, 29)
  | 40 => (RescueSrc.bankS3_3 140000, 73)
  | 41 => (RescueSrc.bankS3_4 246000, 128)
  | 42 => (RescueSrc.bankS3_5 810000, 599)
  | 43 => (RescueSrc.bankS3_5 550000, 225)
  | 44 => (RescueSrc.bankS3_0 14500, 0)
  | 45 => (RescueSrc.bankS3_1 30500, 10)
  | 46 => (RescueSrc.bankS3_2 59500, 31)
  | 47 => (RescueSrc.bankS3_3 119000, 73)
  | 48 => (RescueSrc.bankS3_4 211000, 130)
  | 49 => (RescueSrc.bankS3_5 855000, 845)
  | 50 => (RescueSrc.bankS3_5 550000, 225)
  | 51 => (RescueSrc.bankS3_5 550000, 225)
  | 52 => (RescueSrc.bankS3_5 310000, 571)
  | 53 => (RescueSrc.bankS3_5 290000, 600)
  | 54 => (PairBanks.bankP5 330000, 280)
  | 55 => (PairBanks.bankP5 170000, 278)
  | _ => (RescueSrc.bankS2_0 17700, 0)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .h1p  => (auxBank1, aux1Reserve)
  | .w4   => (PairBanks.reqW4.bank, 369)
  | .d4   => (PairBanks.reqD4.bank, 522)
  | .wd   => (PairBanks.bankWDeep, PairBanks.resWDeep)
  | .dd   => (PairBanks.bankDDeep, PairBanks.resDDeep)
  | .k3   => (HelperForbid.bankK3, 18)
  | .k3z  => (HelperForbid.bankK3, 0)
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
  | .k3z  =>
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

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2371) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179701 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  fin_cases k <;> dsimp [helperCutoff, helperBank, Helper5.bankAt, helperReserve,
    Lower6960.HelperSource.cutoffCount] <;> omega

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179701 h (helperReserve k) - 1), ¬ G ∣ Q := by
  have hcut : Lower6960.HelperSource.cutoffCount (helperBank k).shape 179701 h (helperReserve k) - 1 =
      helperCutoff k h := by fin_cases k <;> rfl
  rw [hcut]; exact hav

/-- The `k3` bank at reserve `0` (stage `.k3z`) inherits every avoiding row of the `k3` stage: its cutoff is larger. -/
theorem avoids_k3_res0 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word HelperForbid.bankK3.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179701 h 18 - 1), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word HelperForbid.bankK3.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179701 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  dsimp [HelperForbid.bankK3, Lower6960.HelperSource.cutoffCount]
  omega

theorem stageOfId_k3z : stageOfId .k3z = (HelperForbid.bankK3, 0) := rfl
theorem stageOfId_k3 : stageOfId .k3 = (HelperForbid.bankK3, 18) := rfl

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
