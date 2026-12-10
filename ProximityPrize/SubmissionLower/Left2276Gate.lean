import ProximityPrize.SubmissionLower.Left2276GateDataBigDefs
import ProximityPrize.SubmissionLower.Left2276GateData0
import ProximityPrize.SubmissionLower.Left2276GateData1
import ProximityPrize.SubmissionLower.Left2276GateData2
import ProximityPrize.SubmissionLower.Left2276GateData3
import ProximityPrize.SubmissionLower.Left2276GateData4
import ProximityPrize.SubmissionLower.Left2276GateData5
import ProximityPrize.SubmissionLower.Left2276GateData6
import ProximityPrize.SubmissionLower.Left2276GateData7
import ProximityPrize.SubmissionLower.Left2276GateData8
import ProximityPrize.SubmissionLower.Left2276GateData9
import ProximityPrize.SubmissionLower.Left2276GateSpecs

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Unified Gate Dispatcher (All 43 Verified Dual-Bank Packets)
-/

namespace Koala6974.Left2276Gate

open P3 (K)
open K1_13 (Row Shape shape)
open Low6969GateCell (Gt)
open Koala6974.Left2276Base (Messages2276 SmallFactor2276 ProperCut4 primaryBox4 primaryBox12 layerNeed12)
open Koala6974.Left2276Prices (additiveBaseGen preciseFee1CGen)
open Koala6974.Left2276GateCore (sumLoss12 inBoxG tfBool ratioOK rayT2276 rayO2276 quote2276 price_T_12_2276 price_O_12_2276)
open Koala6974.Left2276GateSpecs (gateGt gateIs4 gateMatch gateQuote)
open Koala6974.Left2276GateData
open scoped Polynomial

private theorem sum_p0 : sumLoss12 lv_p0 < layerNeed12 := by decide +kernel
private theorem sum_p5 : sumLoss12 lv_p5 < layerNeed12 := by decide +kernel

theorem price_p0 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (hin : inBoxG G_p0 (shape f) = true)
    (hth : ratioOK (rayO2276 (shape f)) (Low6969GateCell.Gt.mat G_p0) = true) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + quote2276 G_p0 (shape f) :=
  price_O_12_2276 hm hf hon hl hproper hchar G_p0 (by simp only [Gt.Ok]; decide) rfl rfl (by decide) (by decide) (by decide)
    (by intro i k'; fin_cases i <;> fin_cases k' <;> decide)
    ws_p0 lv_p0 745 rfl (by decide) (by decide)
    (fun i hi => by if hlt : i < 143 then exact row_p0_a i (Nat.zero_le _) hlt else exact row_p0_b i (by omega) hi)
    632 114 (by decide) (by decide)
    (fun a h1 h2 h3 => by change a * 105 ≤ 12072 at h1; change a * 40 ≤ 5179 at h2; change a * 13 ≤ 1726 at h3; omega)
    (by decide) (by decide) (by decide) sum_p0 hin hth

theorem price_p5 {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (hin : inBoxG G_p5 (shape f) = true) (ht : tfBool (shape f) = true)
    (hth : ratioOK (rayT2276 (shape f)) (Low6969GateCell.Gt.mat G_p5) = true) :
    Γ.card ≤ additiveBaseGen (shape f) primaryBox4 l +
      preciseFee1CGen (shape f) primaryBox4 primaryBox12 l + quote2276 G_p5 (shape f) :=
  price_T_12_2276 hm hf hon hl hproper hchar G_p5 (by simp only [Gt.Ok]; decide) rfl rfl (by decide) (by decide) (by decide)
    (by decide) (by intro i k'; fin_cases i <;> fin_cases k' <;> decide)
    ws_p5 lv_p5 758 rfl (by decide) (by decide)
    (fun i hi => by if hlt : i < 158 then exact row_p5_a i (Nat.zero_le _) hlt else exact row_p5_b i (by omega) hi)
    672 87 (by decide) (by decide)
    (fun a h1 h2 h3 => by change a * 134 ≤ 12072 at h1; change a * 59 ≤ 5179 at h2; change a * 2 ≤ 1726 at h3; omega)
    (by decide) (by decide) (by decide) sum_p5 hin ht hth

theorem gate_price_of_id {w : P3.I → K} {Γ : Finset K} {s : K → Polynomial K} {f : Row 4} {l : ℕ}
    (hm : Messages2276 w Γ s) (hf : SmallFactor2276 f)
    (hon : ∀ γ ∈ Γ, K1_13.OnFactor f (K1_13.extend (s γ))) (hl : 0 < l)
    (hproper : ProperCut4 f Γ s l) (hchar : f.degreeOf 3 < K1.p)
    (pid : ℕ) (hmatch : gateMatch pid (shape f) = true) :
    Γ.card ≤ gateQuote pid (shape f) l := by
  have hlt : pid < 43 := by
    unfold gateMatch at hmatch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact hmatch.1.1.1
  have hparts : inBoxG (gateGt pid) (shape f) = true ∧
      ((gateGt pid).lift || tfBool (shape f)) = true ∧
      ratioOK (if (gateGt pid).lift then rayO2276 (shape f) else rayT2276 (shape f))
        (Low6969GateCell.Gt.mat (gateGt pid)) = true := by
    unfold gateMatch at hmatch
    simp only [Bool.and_eq_true] at hmatch
    exact ⟨hmatch.1.1.2, hmatch.1.2, hmatch.2⟩
  interval_cases pid
  · exact price_p0 hm hf hon hl hproper hchar hparts.1 hparts.2.2
  · exact price_p1 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p2 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p3 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p4 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p5 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p6 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p7 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p8 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p9 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p10 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p11 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p12 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p13 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p14 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p15 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p16 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p17 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p18 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p19 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p20 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p21 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p22 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p23 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p24 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p25 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p26 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p27 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p28 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p29 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p30 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p31 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p32 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p33 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p34 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p35 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p36 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p37 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p38 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p39 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p40 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p41 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2
  · exact price_p42 hm hf hon hl hproper hchar hparts.1 hparts.2.1 hparts.2.2

end Koala6974.Left2276Gate
