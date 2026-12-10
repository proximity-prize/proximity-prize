import ProximityPrize.SubmissionLower.Band74M_RescueSpecsCore
import ProximityPrize.SubmissionLower.Band74M_RescueSrc
import ProximityPrize.SubmissionLower.Band74M_O2Small

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala6974.Band74M.RescuePlans

open Polynomial Finset
open K1 (I K p)
open K1_14 (Jet L Shape jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open _root_.Lower6960 _root_.Research6969 Research6966
open Koala6974.Band74M.Helper5 (helperBank helperReserve helperCutoff auxBank1 aux1Reserve aux1Cutoff)
open Koala6974.Band74M.RescueSpecsCore (NormalSpec EarlySpec early_card_of_spec normal_piece_of_spec)
open Koala6974.Band74M.NormalMerge (NormalPiece)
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
  | k3_49
  | k3z
  | solo (idx : Fin 61)
  | cls (idx : Fin 8)
  deriving DecidableEq

def soloStage (idx : Fin 61) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankR_2127_2957_664 38411, 0)
  | 1 => (RescueSrc.bankR_3269_4544_1021 59099, 6)
  | 2 => (RescueSrc.bankR_6647_9241_2076 123101, 25)
  | 3 => (RescueSrc.bankR_13297_18483_4153 248201, 62)
  | 4 => (RescueSrc.bankR_19945_27725_6229 360411, 90)
  | 5 => (RescueSrc.bankR_37452_52052_11696 761000, 227)
  | 6 => (RescueSrc.bankR_45088_62637_14079 522089, 415)
  | 7 => (RescueSrc.bankR_37463_52052_11696 441809, 589)
  | 8 => (RescueSrc.bankR_40938_56864_12779 437024, 879)
  | 9 => (RescueSrc.bankR_2548_3540_777 69601, 0)
  | 10 => (RescueSrc.bankR_3931_5459_1199 118097, 7)
  | 11 => (RescueSrc.bankR_7862_10919_2398 239220, 25)
  | 12 => (RescueSrc.bankR_11981_16644_3655 379940, 45)
  | 13 => (RescueSrc.bankR_19334_26863_5898 567679, 75)
  | 14 => (RescueSrc.bankR_21481_29862_6554 422929, 46)
  | 15 => (RescueSrc.bankR_2073_2882_632 48814, 0)
  | 16 => (RescueSrc.bankR_3575_4966_1089 79393, 7)
  | 17 => (RescueSrc.bankR_5907_8203_1802 140417, 20)
  | 18 => (RescueSrc.bankR_10742_14925_3277 271331, 47)
  | 19 => (RescueSrc.bankR_17549_24387_5354 394901, 77)
  | 20 => (RescueSrc.bankR_21482_29862_6554 356548, 64)
  | 21 => (RescueSrc.bankR_31152_43275_9503 567311, 203)
  | 22 => (RescueSrc.bankR_27933_38782_8520 381967, 315)
  | 23 => (RescueSrc.bankR_28080_39017_8564 374925, 450)
  | 24 => (RescueSrc.bankR_1200_1669_366 32527, 0)
  | 25 => (RescueSrc.bankR_2066_2871_630 73946, 13)
  | 26 => (RescueSrc.bankR_4461_6201_1361 153930, 39)
  | 27 => (RescueSrc.bankR_10743_14925_3277 362021, 107)
  | 28 => (RescueSrc.bankR_14874_20673_4537 429974, 131)
  | 29 => (RescueSrc.bankR_25353_35227_7734 886106, 274)
  | 30 => (RescueSrc.bankR_25353_35227_7734 776436, 299)
  | 31 => (RescueSrc.bankR_23206_32246_7078 540369, 310)
  | 32 => (RescueSrc.bankR_27937_38782_8520 428299, 460)
  | 33 => (RescueSrc.bankR_9714_13494_3023 150448, 183)
  | 34 => (RescueSrc.bankR_10703_14856_3331 146981, 203)
  | 35 => (RescueSrc.bankR_17174_23839_5157 237623, 316)
  | 36 => (RescueSrc.bankR_10703_14856_3331 123767, 237)
  | 37 => (RescueSrc.bankR_1200_1669_366 19955, 0)
  | 38 => (RescueSrc.bankR_2066_2873_630 39610, 14)
  | 39 => (RescueSrc.bankR_4132_5745_1260 106869, 60)
  | 40 => (RescueSrc.bankR_10744_14916_3277 329238, 198)
  | 41 => (RescueSrc.bankR_19341_26847_5898 585583, 362)
  | 42 => (RescueSrc.bankR_21487_29862_6554 506404, 327)
  | 43 => (RescueSrc.bankR_26000_36132_7930 538313, 274)
  | 44 => (RescueSrc.bankR_1200_1669_366 16083, 0)
  | 45 => (RescueSrc.bankR_2066_2873_630 36062, 24)
  | 46 => (RescueSrc.bankR_4133_5745_1260 118221, 101)
  | 47 => (RescueSrc.bankR_23158_32169_7061 682695, 626)
  | 48 => (RescueSrc.bankR_25709_35705_7839 762468, 699)
  | 49 => (RescueSrc.bankR_25365_35227_7734 725357, 675)
  | 50 => (RescueSrc.bankR_26000_36132_7930 538313, 274)
  | 51 => (RescueSrc.bankR_26000_36132_7930 538313, 274)
  | 52 => (RescueSrc.bankR_21490_29862_6554 276326, 398)
  | 53 => (RescueSrc.bankR_23211_32246_7078 277524, 462)
  | 54 => (RescueSrc.bankR_9715_13494_3023 230474, 210)
  | 55 => (RescueSrc.bankR_10703_14856_3331 160221, 243)
  | 56 => (RescueSrc.bankR_55000_76472_16940 639591, 467)
  | 57 => (RescueSrc.bankR_55000_76472_16940 1451700, 605)
  | 58 => (RescueSrc.bankR_55000_76472_16940 1311837, 770)
  | 59 => (RescueSrc.bankR_55000_76472_16940 803516, 770)
  | 60 => (RescueSrc.bankR_55000_76472_16940 800000, 435)
  | _ => (RescueSrc.bankR_2127_2957_664 38411, 0)

def clsStage (idx : Fin 8) : P1_7.Bank × ℕ :=
  match idx.val with
  | 0 => (RescueSrc.bankR_2750_3823_838 71844, 6)
  | 1 => (RescueSrc.bankR_4544_6319_1386 134680, 18)
  | 2 => (RescueSrc.bankR_8263_11490_2521 292982, 43)
  | 3 => (RescueSrc.bankR_14872_20676_4537 378182, 80)
  | 4 => (RescueSrc.bankR_2750_3823_838 71844, 8)
  | 5 => (RescueSrc.bankR_4544_6319_1386 134680, 21)
  | 6 => (RescueSrc.bankR_8263_11490_2521 292982, 48)
  | 7 => (RescueSrc.bankR_14872_20682_4537 378182, 90)
  | _ => (RescueSrc.bankR_2750_3823_838 71844, 6)

def stageOfId : StageId → P1_7.Bank × ℕ
  | .h0 k => (helperBank k, 0)
  | .hR k => (helperBank k, helperReserve k)
  | .h1p  => (auxBank1, aux1Reserve)
  | .w4   => (PairBanks.reqW4.bank, 836)
  | .d4   => (PairBanks.reqD4.bank, 836)
  | .wd   => (PairBanks.bankWDeep, PairBanks.resWDeep)
  | .dd   => (PairBanks.bankDDeep, PairBanks.resDDeep)
  | .k3   => (HelperForbid.bankK3, 50)
  | .k3_49 => (HelperForbid.bankK3, 76)
  | .k3z  => (HelperForbid.bankK3, 0)
  | .solo idx => soloStage idx
  | .cls idx => clsStage idx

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
  | .k3_49 => a == 2 && Nat.ble 49 slo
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
    else if n == 8 then false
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
    else if n == 55 then a == 5 && Nat.ble 35 slo
    else if n == 56 then a == 3 && Nat.ble 33 slo
    else if n == 57 then a == 4 && Nat.ble 20 slo
    else if n == 58 then a == 4 && Nat.ble 26 slo
    else if n == 59 then a == 4 && Nat.ble 31 slo
    else a == 3 && Nat.ble 31 slo

theorem avoids_helper_res0 {h : ℕ} (hi : h ≤ 2290) {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179691 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  fin_cases k <;> dsimp [helperCutoff, helperBank, Helper5.bankAt, helperReserve,
    Lower6960.HelperSource.cutoffCount] <;> omega

theorem avoids_helper_resR {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (k : Fin 5) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word (helperBank k).shape (helperCutoff k h), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word (helperBank k).shape
      (Lower6960.HelperSource.cutoffCount (helperBank k).shape 179691 h (helperReserve k) - 1), ¬ G ∣ Q := by
  have hcut : Lower6960.HelperSource.cutoffCount (helperBank k).shape 179691 h (helperReserve k) - 1 =
      helperCutoff k h := by fin_cases k <;> rfl
  rw [hcut]; exact hav

theorem avoids_k3_res0 {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) {G : Jet}
    (hav : ∃ Q ∈ evaluated Crt word HelperForbid.bankK3.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179691 h 50 - 1), ¬ G ∣ Q) :
    ∃ Q ∈ evaluated Crt word HelperForbid.bankK3.shape
      (Lower6960.HelperSource.cutoffCount HelperForbid.bankK3.shape 179691 h 0 - 1), ¬ G ∣ Q := by
  obtain ⟨Q, hQ, hnd⟩ := hav
  refine ⟨Q, K1_14_1.evaluated_mono Crt word rfl rfl rfl le_rfl ?_ hQ, hnd⟩
  dsimp [HelperForbid.bankK3, Lower6960.HelperSource.cutoffCount]
  omega

theorem stageOfId_k3z : stageOfId .k3z = (HelperForbid.bankK3, 0) := rfl
theorem stageOfId_k3 : stageOfId .k3 = (HelperForbid.bankK3, 50) := rfl
theorem stageOfId_k3_49 : stageOfId .k3_49 = (HelperForbid.bankK3, 76) := rfl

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

end Koala6974.Band74M.RescuePlans

end Band74M
