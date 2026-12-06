import ProximityPrize.SubmissionLower.Z6969Pack0589_73
import ProximityPrize.SubmissionLower.Z6969PoleFast_73
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts_73
import ProximityPrize.SubmissionLower.Z6969Pack0632_73

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6972.Band2283.SpreadWide
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 530820⟩
def box : Fin 2 → ℕ := ![265410, 265410]
def nodes : ℕ := 794969684312064
def moment : ℕ := 8121946626507

private theorem node_cap : P1_7_1.nodeRows shape ≤ nodes := by
  have rank := P1_7_1_2.six_nodeRows shape (by decide) (by decide)
  have closed : 262144*P1_7_1_2.sixPerNode (shape.m-2*shape.J) shape.J = 6*nodes := by decide
  rw [closed] at rank
  omega

private theorem pole_cap : P1_7_1.groupedPoleMoment shape.B shape.J ≤ moment :=
  _root_.ZPoleFast.certified_of_fast 4145 900 8121946626507 (by decide) (by decide +kernel)

private theorem from_feeA {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2300) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179701)
    (cost : Nat.ble (ZSpreadFast.costSumF shape.m shape.B shape.J 179701 e a n 2292 2300) 1230531569 = true) :
    PadeCutoff.excluded 179701 h e a n shape box nodes moment := by
  have hcost : SpreadInterval.costSum shape 179701 e a n 2292 2300 ≤ 1230531569 :=
    ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt <;>
    decide +kernel

private theorem from_feeB {h : ℕ} (lower : 2301 ≤ h) (upper : h ≤ 2371) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2*131071*SpreadInterval.maxOrder shape e < shape.m*179701)
    (cost : Nat.ble (ZSpreadFast.costSumF shape.m shape.B shape.J 179701 e a n 2301 2371) 1231510622 = true) :
    PadeCutoff.excluded 179701 h e a n shape box nodes moment := by
  have hcost : SpreadInterval.costSum shape 179701 e a n 2301 2371 ≤ 1231510622 :=
    ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded (by decide) lower upper (by decide) (by decide)
    ap ep (by decide) full
  unfold SpreadInterval.Positive
  dsimp only
  constructor <;>
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt <;>
    decide +kernel

private theorem case25_8_22 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 8 22 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case25_9_23 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 9 23 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case25_10_24 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 10 24 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case25_11_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 11 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case25_13_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 13 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case25_14_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 25 14 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_8_23 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 8 23 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_9_24 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 9 24 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_10_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 10 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_11_26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 11 26 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_14_26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 14 26 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case26_15_26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 26 15 26 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_7_23 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 7 23 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_8_24 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 8 24 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_9_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 9 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_10_26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 10 26 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_11_27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 11 27 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_14_27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 14 27 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_15_27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 15 27 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case27_16_27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 27 16 27 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_6_25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 6 25 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_7_26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 7 26 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_8_27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 8 27 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_9_28 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 9 28 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_10_29 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 10 29 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_11_30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 11 30 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_16_30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 16 30 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_17_30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 17 30 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_18_30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 18 30 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case30_19_30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 30 19 30 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_5_31 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 5 31 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_6_32 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 6 32 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_7_33 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 7 33 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_8_34 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 8 34 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_9_35 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 9 35 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_10_36 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 10 36 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_11_37 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 11 37 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_12_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 12 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_20_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 20 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_21_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 21 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_22_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 22 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_23_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 23 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_24_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 24 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_25_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 25 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case38_26_38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 38 26 38 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_4_49 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 4 49 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_5_50 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 5 50 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_6_51 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 6 51 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_7_52 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 7 52 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_8_53 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 8 53 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_9_54 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 9 54 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_10_55 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 10 55 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_11_56 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 11 56 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_12_57 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 12 57 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_13_58 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 13 58 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_14_59 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 14 59 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_15_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 15 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_31_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 31 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_32_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 32 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_33_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 33 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_34_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 34 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_35_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 35 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_36_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 36 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_37_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 37 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_38_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 38 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_39_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 39 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_40_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 40 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_41_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 41 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_42_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 42 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_43_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 43 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_44_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 44 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

private theorem case60_45_60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) :
    PadeCutoff.excluded 179701 h 60 45 60 shape box nodes moment := by
  rcases Nat.lt_or_ge h 2301 with hlt | hge
  · apply from_feeA lower (by omega) _ _ _ (by decide) (by decide) (by decide)
    decide +kernel
  · apply from_feeB hge upper _ _ _ (by decide) (by decide) (by decide)
    decide +kernel

theorem classify25 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 25 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 11 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 11) :
      PadeCutoff.excluded 179701 h 25 a (25-11+a) shape box nodes moment := by
    interval_cases a
    · exact case25_8_22 lower upper
    · exact case25_9_23 lower upper
    · exact case25_10_24 lower upper
    · exact case25_11_25 lower upper
  have right (a : ℕ) (lo : 13 ≤ a) (hi : a ≤ 14) :
      PadeCutoff.excluded 179701 h 25 a 25 shape box nodes moment := by
    interval_cases a
    · exact case25_13_25 lower upper
    · exact case25_14_25 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=25) (c:=11) (amax:=7)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify26 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 26 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 7 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 11 := by
  have left (a : ℕ) (lo : 7 < a) (hi : a ≤ 11) :
      PadeCutoff.excluded 179701 h 26 a (26-11+a) shape box nodes moment := by
    interval_cases a
    · exact case26_8_23 lower upper
    · exact case26_9_24 lower upper
    · exact case26_10_25 lower upper
    · exact case26_11_26 lower upper
  have right (a : ℕ) (lo : 14 ≤ a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179701 h 26 a 26 shape box nodes moment := by
    interval_cases a
    · exact case26_14_26 lower upper
    · exact case26_15_26 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=26) (c:=11) (amax:=7)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify27 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 27 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 6 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 11 := by
  have left (a : ℕ) (lo : 6 < a) (hi : a ≤ 11) :
      PadeCutoff.excluded 179701 h 27 a (27-11+a) shape box nodes moment := by
    interval_cases a
    · exact case27_7_23 lower upper
    · exact case27_8_24 lower upper
    · exact case27_9_25 lower upper
    · exact case27_10_26 lower upper
    · exact case27_11_27 lower upper
  have right (a : ℕ) (lo : 14 ≤ a) (hi : a ≤ 16) :
      PadeCutoff.excluded 179701 h 27 a 27 shape box nodes moment := by
    interval_cases a
    · exact case27_14_27 lower upper
    · exact case27_15_27 lower upper
    · exact case27_16_27 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=27) (c:=11) (amax:=6)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify30 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 30 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 5 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 11 := by
  have left (a : ℕ) (lo : 5 < a) (hi : a ≤ 11) :
      PadeCutoff.excluded 179701 h 30 a (30-11+a) shape box nodes moment := by
    interval_cases a
    · exact case30_6_25 lower upper
    · exact case30_7_26 lower upper
    · exact case30_8_27 lower upper
    · exact case30_9_28 lower upper
    · exact case30_10_29 lower upper
    · exact case30_11_30 lower upper
  have right (a : ℕ) (lo : 16 ≤ a) (hi : a ≤ 19) :
      PadeCutoff.excluded 179701 h 30 a 30 shape box nodes moment := by
    interval_cases a
    · exact case30_16_30 lower upper
    · exact case30_17_30 lower upper
    · exact case30_18_30 lower upper
    · exact case30_19_30 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=30) (c:=11) (amax:=5)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify38 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 38 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 4 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 12 := by
  have left (a : ℕ) (lo : 4 < a) (hi : a ≤ 12) :
      PadeCutoff.excluded 179701 h 38 a (38-12+a) shape box nodes moment := by
    interval_cases a
    · exact case38_5_31 lower upper
    · exact case38_6_32 lower upper
    · exact case38_7_33 lower upper
    · exact case38_8_34 lower upper
    · exact case38_9_35 lower upper
    · exact case38_10_36 lower upper
    · exact case38_11_37 lower upper
    · exact case38_12_38 lower upper
  have right (a : ℕ) (lo : 20 ≤ a) (hi : a ≤ 26) :
      PadeCutoff.excluded 179701 h 38 a 38 shape box nodes moment := by
    interval_cases a
    · exact case38_20_38 lower upper
    · exact case38_21_38 lower upper
    · exact case38_22_38 lower upper
    · exact case38_23_38 lower upper
    · exact case38_24_38 lower upper
    · exact case38_25_38 lower upper
    · exact case38_26_38 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=38) (c:=12) (amax:=4)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

theorem classify60 {h : ℕ} (lower : 2292 ≤ h) (upper : h ≤ 2371) {D : PoleData h}
    (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179701 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 60 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ 3 ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) 15 := by
  have left (a : ℕ) (lo : 3 < a) (hi : a ≤ 15) :
      PadeCutoff.excluded 179701 h 60 a (60-15+a) shape box nodes moment := by
    interval_cases a
    · exact case60_4_49 lower upper
    · exact case60_5_50 lower upper
    · exact case60_6_51 lower upper
    · exact case60_7_52 lower upper
    · exact case60_8_53 lower upper
    · exact case60_9_54 lower upper
    · exact case60_10_55 lower upper
    · exact case60_11_56 lower upper
    · exact case60_12_57 lower upper
    · exact case60_13_58 lower upper
    · exact case60_14_59 lower upper
    · exact case60_15_60 lower upper
  have right (a : ℕ) (lo : 31 ≤ a) (hi : a ≤ 45) :
      PadeCutoff.excluded 179701 h 60 a 60 shape box nodes moment := by
    interval_cases a
    · exact case60_31_60 lower upper
    · exact case60_32_60 lower upper
    · exact case60_33_60 lower upper
    · exact case60_34_60 lower upper
    · exact case60_35_60 lower upper
    · exact case60_36_60 lower upper
    · exact case60_37_60 lower upper
    · exact case60_38_60 lower upper
    · exact case60_39_60 lower upper
    · exact case60_40_60 lower upper
    · exact case60_41_60 lower upper
    · exact case60_42_60 lower upper
    · exact case60_43_60 lower upper
    · exact case60_44_60 lower upper
    · exact case60_45_60 lower upper
  have fits : TerminalBanks.inside shape shape := by unfold TerminalBanks.inside; decide
  have width : shape.B*(131071-h) ≤ shape.m*179701 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  obtain ⟨g, proof, small | graph⟩ :=
    PadeCutoff.counted_packet (A:=179701) (e:=60) (c:=15) (amax:=3)
      (by omega) (by omega) (by change h < 2130706433; omega) Crt word box fits (by decide) (by decide)
      (by decide) (by decide) width node_cap pole_cap S live geo pass (by decide) (by decide) left right
  · exact (Nat.not_lt_of_ge (large.trans_eq (Research6966.NearTerminal.same_degree whole proof)) small).elim
  · exact graph

end Koala6972.Band2283.SpreadWide

namespace Koala6972.Band2283.Packet391k
noncomputable section
open Finset
open K1 (K)
open K1_14 (Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent)
open _root_.Lower6960 _root_.Research6969 Research6966
open Far6969RescueGeometry (Model Family OnSurface word)

/-- Prefix packet with terminal pass on `SpreadWide.shape = ⟨2978, 4145, 900, 530820⟩`. -/
structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (fee ord seed e v : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q ∈ parents, Parent q
  terminal : ∀ q ∈ parents, TerminalBanks.Pass Crt (word M) 179701 SpreadWide.shape q
  degree_cap : projected.natDegree ≤ e
  seed_cap : K1_14_4.seedDegree projected ≤ v
  bill : paid.card + ord * projected.natDegree + seed * K1_14_4.seedDegree projected ≤ fee
  cover : ∀ z ∈ Γ, z ∈ paid ∨ ∃ q ∈ parents, OnSurface F q z

end
end Koala6972.Band2283.Packet391k

namespace Koala6972.Band2283.Classification
noncomputable section
open Finset Polynomial
open K1_14 (L Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open Research6969.TransitionClassification (agreement)

/-- Band2283 classification table on `e ≥ 25` (6 bands, single `[2292, 2371]` interval, `U = 530820`):
  `b = 0`: `e = 25`      → `graphDegree ≤ 7`, `content = 11`
  `b = 1`: `e = 26`      → `graphDegree ≤ 7`, `content = 11`
  `b = 2`: `27 ≤ e ≤ 29` → `graphDegree ≤ 6`, `content = 11`
  `b = 3`: `30 ≤ e ≤ 37` → `graphDegree ≤ 5`, `content = 11`
  `b = 4`: `38 ≤ e ≤ 59` → `graphDegree ≤ 4`, `content = 12`
  `b = 5`: `60 ≤ e`      → `graphDegree ≤ 3`, `content = 15` -/
def grade : Fin 6 → ℕ
  | ⟨0, _⟩ => 25
  | ⟨1, _⟩ => 26
  | ⟨2, _⟩ => 27
  | ⟨3, _⟩ => 30
  | ⟨4, _⟩ => 38
  | ⟨5, _⟩ => 60

def content : Fin 6 → ℕ
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 11
  | ⟨3, _⟩ => 11
  | ⟨4, _⟩ => 12
  | ⟨5, _⟩ => 15

def maxGraph : Fin 6 → ℕ
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 3

def band (e : ℕ) : Fin 6 :=
  if e < 26 then 0
  else if e < 27 then 1
  else if e < 30 then 2
  else if e < 38 then 3
  else if e < 60 then 4
  else 5

theorem lower_bound {e : ℕ} (h : 25 ≤ e) : grade (band e) ≤ e := by
  unfold band
  split_ifs <;> (change _ ≤ e; simp only [grade]; omega)

theorem classify {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2292 ≤ h) (hi : h ≤ 2371) (b : Fin 6) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : grade b ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph b ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content b) := by
  fin_cases b
  · exact SpreadWide.classify25 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify26 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify27 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify30 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify38 lo hi Crt word S live geo pass whole (large.trans' (by decide))
  · exact SpreadWide.classify60 lo hi Crt word S live geo pass whole (large.trans' (by decide))

theorem graph_above_twenty_four {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2292 ≤ h) (hi : h ≤ 2371) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q) (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word agreement SpreadWide.shape q)
    {f : Equation} (whole : ProjectedProduct S f) (large : 25 ≤ f.natDegree) :
    ∃ G : Pade.Row SeedField, G.primitive ∧
      G.graphDegree ≤ maxGraph (band f.natDegree) ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) (content (band f.natDegree)) :=
  classify Crt word lo hi (band f.natDegree) S live geo pass whole (lower_bound large)

end
end Koala6972.Band2283.Classification
