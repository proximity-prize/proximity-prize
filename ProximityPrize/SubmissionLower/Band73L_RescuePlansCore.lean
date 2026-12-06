import ProximityPrize.SubmissionLower.Band73L_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band73L_RescueSrc
import ProximityPrize.SubmissionLower.Band73L_O2Small

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-!
# Stage Catalogue & Entry Structures (`Band73L_RescuePlansCore`)

Compact 11-constructor `StageId` (`h0, hR, h1p, w4, d4, wd, dd, k3, k3z, solo (Fin 56), cls (Fin 8)`; `k3z` = the `k3` bank at
reserve 0, a reserve-0 opening stage for the classes where `k3` is allowed, needed by Case II `a = 2`, `s ≥ 49`).
Low band [2271, 2291]: stage banks = C16 refit catalogue re-certified by research/c21/stages/stages21.py,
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
  | cls (idx : Fin 8)
  deriving DecidableEq

def soloStage (idx : Fin 56) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankR_2127_2959_664 29415, 0)
  | 1 => (RescueSrc.bankR_3269_4547_1021 41727, 6)
  | 2 => (RescueSrc.bankR_6647_9246_2076 93436, 25)
  | 3 => (RescueSrc.bankR_13297_18494_4153 203044, 62)
  | 4 => (RescueSrc.bankR_19945_27741_6229 250361, 90)
  | 5 => (RescueSrc.bankR_34678_48231_10830 518801, 186)
  | 6 => (RescueSrc.bankR_34683_48231_10830 426198, 377)
  | 7 => (RescueSrc.bankR_34688_48231_10830 390495, 589)
  | 8 => (RescueSrc.bankR_34693_48231_10830 373760, 799)
  | 9 => (RescueSrc.bankR_1757_2444_536 57099, 0)
  | 10 => (RescueSrc.bankR_3024_4206_922 89842, 7)
  | 11 => (RescueSrc.bankR_6048_8412_1845 177023, 25)
  | 12 => (RescueSrc.bankR_8263_11492_2521 338057, 45)
  | 13 => (RescueSrc.bankR_14872_20685_4537 413636, 75)
  | 14 => (RescueSrc.bankR_21481_29879_6554 344628, 46)
  | 15 => (RescueSrc.bankR_1757_2444_536 37041, 0)
  | 16 => (RescueSrc.bankR_2750_3824_838 60885, 7)
  | 17 => (RescueSrc.bankR_4544_6320_1386 114136, 20)
  | 18 => (RescueSrc.bankR_8263_11492_2521 225371, 47)
  | 19 => (RescueSrc.bankR_14872_20685_4537 290909, 77)
  | 20 => (RescueSrc.bankR_21482_29879_6554 297520, 64)
  | 21 => (RescueSrc.bankR_21484_29879_6554 379338, 166)
  | 22 => (RescueSrc.bankR_21487_29879_6554 266528, 258)
  | 23 => (RescueSrc.bankS3_5 370000, 450)
  | 24 => (RescueSrc.bankS3_0 29250, 0)
  | 25 => (RescueSrc.bankR_2066_2873_630 63223, 13)
  | 26 => (RescueSrc.bankR_4131_5745_1260 133471, 39)
  | 27 => (RescueSrc.bankR_8264_11492_2521 354545, 107)
  | 28 => (RescueSrc.bankR_14874_20685_4537 373760, 131)
  | 29 => (RescueSrc.bankR_21486_29879_6554 616735, 225)
  | 30 => (RescueSrc.bankR_21486_29879_6554 529958, 245)
  | 31 => (RescueSrc.bankR_21487_29879_6554 404545, 282)
  | 32 => (RescueSrc.bankR_21490_29879_6554 318181, 377)
  | 33 => (RescueSrc.bankR_8232_11446_2562 101900, 150)
  | 34 => (RescueSrc.bankR_8233_11446_2562 113636, 166)
  | 35 => (RescueSrc.bankR_13211_18367_3967 182231, 259)
  | 36 => (RescueSrc.bankR_8233_11446_2562 97272, 194)
  | 37 => (RescueSrc.bankS3_0 18975, 0)
  | 38 => (RescueSrc.bankR_2066_2873_630 37376, 14)
  | 39 => (RescueSrc.bankR_4132_5745_1260 96942, 60)
  | 40 => (RescueSrc.bankR_8265_11492_2521 254545, 162)
  | 41 => (RescueSrc.bankR_14878_20685_4537 447272, 297)
  | 42 => (RescueSrc.bankR_21487_29879_6554 401652, 268)
  | 43 => (RescueSrc.bankS3_5 550000, 225)
  | 44 => (RescueSrc.bankS3_0 16099, 0)
  | 45 => (RescueSrc.bankR_2066_2873_630 34028, 24)
  | 46 => (RescueSrc.bankR_4133_5745_1260 108181, 101)
  | 47 => (RescueSrc.bankR_21443_29807_6538 561191, 569)
  | 48 => (RescueSrc.bankR_21787_30285_6643 561682, 573)
  | 49 => (RescueSrc.bankR_21496_29879_6554 635950, 614)
  | 50 => (RescueSrc.bankS3_5 550000, 225)
  | 51 => (RescueSrc.bankS3_5 550000, 225)
  | 52 => (RescueSrc.bankR_21490_29879_6554 230578, 398)
  | 53 => (RescueSrc.bankR_21492_29879_6554 263636, 462)
  | 54 => (RescueSrc.bankR_8233_11446_2562 163636, 172)
  | 55 => (RescueSrc.bankR_8233_11446_2562 126446, 199)
  | _ => (RescueSrc.bankR_2127_2959_664 29415, 0)

/-- split3 per-seed class stages (C17 §B.4): class (a = 3, seed floor 27 + idx / 4), slot bank of solo 16..19
with the class reserve (rows `av_S3_j_a3_s27/s28` of RescueSrc, covers research/c21/plans/cls_rows.json). -/
def clsStage (idx : Fin 8) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankR_2750_3824_838 60885, 9)
  | 1 => (RescueSrc.bankR_4544_6320_1386 114136, 23)
  | 2 => (RescueSrc.bankR_8263_11492_2521 225371, 53)
  | 3 => (RescueSrc.bankR_14872_20685_4537 290909, 90)
  | 4 => (RescueSrc.bankR_2750_3824_838 60885, 11)
  | 5 => (RescueSrc.bankR_4544_6320_1386 114136, 27)
  | 6 => (RescueSrc.bankR_8263_11492_2521 225371, 58)
  | 7 => (RescueSrc.bankR_14872_20685_4537 290909, 103)
  | _ => (RescueSrc.bankR_2750_3824_838 60885, 9)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .h1p  => (auxBank1, aux1Reserve)
  | .w4   => (PairBanks.reqW4.bank, 266)
  | .d4   => (PairBanks.reqD4.bank, 367)
  | .wd   => (PairBanks.bankWDeep, PairBanks.resWDeep)
  | .dd   => (PairBanks.bankDDeep, PairBanks.resDDeep)
  | .k3   => (HelperForbid.bankK3, 50)
  | .k3z  => (HelperForbid.bankK3, 0)
  | .solo idx => soloStage idx
  | .cls idx => clsStage idx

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
  | .cls idx => a == 3 && Nat.ble (27 + idx.val / 4) slo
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

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2291) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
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
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179701 h 50 - 1), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word HelperForbid.bankK3.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179701 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  dsimp [HelperForbid.bankK3, Lower6960.HelperSource.cutoffCount]
  omega

theorem stageOfId_k3z : stageOfId .k3z = (HelperForbid.bankK3, 0) := rfl
theorem stageOfId_k3 : stageOfId .k3 = (HelperForbid.bankK3, 50) := rfl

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

end LowBand
