import ProximityPrize.SubmissionBinaryLower.PXLFirstBankExtension6416
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_0
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_1
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_2
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_3
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_4
import ProximityPrize.SubmissionBinaryLower.PXLJointGapTickets6416_5
import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (BadOn6407)
open B6401FactorBound (cLiftZ G_val)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def jointGapCut6416 (wf : ℕ) : ℕ := if wf≤5470000 then 27000 else 32800

theorem jointGapCut6416_le (wf : ℕ) : (jointGapCut6416 wf : ℤ)≤32800 := by
  unfold jointGapCut6416
  split <;> decide

theorem oldGapSubset6416 {α : Type*} (s : Finset α) (v : α→ℤ) (wf : ℕ) :
    (s.filter (fun i => 32800≤v i)).card≤(s.filter (fun i => (jointGapCut6416 wf:ℤ)≤v i)).card := by
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(jointGapCut6416_le wf).trans (Finset.mem_filter.mp hi).2⟩

theorem pxlLowLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5420000)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21142)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases h5403395 : f.WF≤5403395
  ·
    by_cases h5359114 : f.WF≤5359114
    ·
      by_cases h5309296 : f.WF≤5309296
      ·
        by_cases h5276085 : f.WF≤5276085
        ·
          by_cases h5253944 : f.WF≤5253944
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap0 499990000000000000 _ _ jointGap0_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5253944; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap0 999980000000000000 _ _ jointGap0_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5253944; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5265014 : f.WF≤5265014
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap1 499990000000000000 _ _ jointGap1_q1 f seed (by change 5253945≤f.WF; omega) (by change f.WF≤5265014; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap1 999980000000000000 _ _ jointGap1_q2 f seed (by change 5253945≤f.WF; omega) (by change f.WF≤5265014; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap2 499990000000000000 _ _ jointGap2_q1 f seed (by change 5265015≤f.WF; omega) (by change f.WF≤5276085; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap2 999980000000000000 _ _ jointGap2_q2 f seed (by change 5265015≤f.WF; omega) (by change f.WF≤5276085; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5287155 : f.WF≤5287155
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap3 499990000000000000 _ _ jointGap3_q1 f seed (by change 5276086≤f.WF; omega) (by change f.WF≤5287155; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap3 999980000000000000 _ _ jointGap3_q2 f seed (by change 5276086≤f.WF; omega) (by change f.WF≤5287155; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5298226 : f.WF≤5298226
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap4 499990000000000000 _ _ jointGap4_q1 f seed (by change 5287156≤f.WF; omega) (by change f.WF≤5298226; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap4 999980000000000000 _ _ jointGap4_q2 f seed (by change 5287156≤f.WF; omega) (by change f.WF≤5298226; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap5 499990000000000000 _ _ jointGap5_q1 f seed (by change 5298227≤f.WF; omega) (by change f.WF≤5309296; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap5 999980000000000000 _ _ jointGap5_q2 f seed (by change 5298227≤f.WF; omega) (by change f.WF≤5309296; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5336973 : f.WF≤5336973
        ·
          by_cases h5320367 : f.WF≤5320367
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap6 499990000000000000 _ _ jointGap6_q1 f seed (by change 5309297≤f.WF; omega) (by change f.WF≤5320367; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap6 999980000000000000 _ _ jointGap6_q2 f seed (by change 5309297≤f.WF; omega) (by change f.WF≤5320367; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5331437 : f.WF≤5331437
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap7 499990000000000000 _ _ jointGap7_q1 f seed (by change 5320368≤f.WF; omega) (by change f.WF≤5331437; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap7 999980000000000000 _ _ jointGap7_q2 f seed (by change 5320368≤f.WF; omega) (by change f.WF≤5331437; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap8 499990000000000000 _ _ jointGap8_q1 f seed (by change 5331438≤f.WF; omega) (by change f.WF≤5336973; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap8 999980000000000000 _ _ jointGap8_q2 f seed (by change 5331438≤f.WF; omega) (by change f.WF≤5336973; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5348043 : f.WF≤5348043
          ·
            by_cases h5342508 : f.WF≤5342508
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap9 499990000000000000 _ _ jointGap9_q1 f seed (by change 5336974≤f.WF; omega) (by change f.WF≤5342508; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap9 999980000000000000 _ _ jointGap9_q2 f seed (by change 5336974≤f.WF; omega) (by change f.WF≤5342508; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap10 499990000000000000 _ _ jointGap10_q1 f seed (by change 5342509≤f.WF; omega) (by change f.WF≤5348043; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap10 999980000000000000 _ _ jointGap10_q2 f seed (by change 5342509≤f.WF; omega) (by change f.WF≤5348043; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5353578 : f.WF≤5353578
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap11 499990000000000000 _ _ jointGap11_q1 f seed (by change 5348044≤f.WF; omega) (by change f.WF≤5353578; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap11 999980000000000000 _ _ jointGap11_q2 f seed (by change 5348044≤f.WF; omega) (by change f.WF≤5353578; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap12 499990000000000000 _ _ jointGap12_q1 f seed (by change 5353579≤f.WF; omega) (by change f.WF≤5359114; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap12 999980000000000000 _ _ jointGap12_q2 f seed (by change 5353579≤f.WF; omega) (by change f.WF≤5359114; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h5386790 : f.WF≤5386790
      ·
        by_cases h5375719 : f.WF≤5375719
        ·
          by_cases h5364649 : f.WF≤5364649
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap13 499990000000000000 _ _ jointGap13_q1 f seed (by change 5359115≤f.WF; omega) (by change f.WF≤5364649; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap13 999980000000000000 _ _ jointGap13_q2 f seed (by change 5359115≤f.WF; omega) (by change f.WF≤5364649; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5370184 : f.WF≤5370184
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap14 499990000000000000 _ _ jointGap14_q1 f seed (by change 5364650≤f.WF; omega) (by change f.WF≤5370184; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap14 999980000000000000 _ _ jointGap14_q2 f seed (by change 5364650≤f.WF; omega) (by change f.WF≤5370184; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap15 499990000000000000 _ _ jointGap15_q1 f seed (by change 5370185≤f.WF; omega) (by change f.WF≤5375719; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap15 999980000000000000 _ _ jointGap15_q2 f seed (by change 5370185≤f.WF; omega) (by change f.WF≤5375719; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5381255 : f.WF≤5381255
          ·
            by_cases h5378487 : f.WF≤5378487
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap16 499990000000000000 _ _ jointGap16_q1 f seed (by change 5375720≤f.WF; omega) (by change f.WF≤5378487; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap16 999980000000000000 _ _ jointGap16_q2 f seed (by change 5375720≤f.WF; omega) (by change f.WF≤5378487; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap17 499990000000000000 _ _ jointGap17_q1 f seed (by change 5378488≤f.WF; omega) (by change f.WF≤5381255; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap17 999980000000000000 _ _ jointGap17_q2 f seed (by change 5378488≤f.WF; omega) (by change f.WF≤5381255; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5384023 : f.WF≤5384023
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap18 499990000000000000 _ _ jointGap18_q1 f seed (by change 5381256≤f.WF; omega) (by change f.WF≤5384023; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap18 999980000000000000 _ _ jointGap18_q2 f seed (by change 5381256≤f.WF; omega) (by change f.WF≤5384023; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap19 499990000000000000 _ _ jointGap19_q1 f seed (by change 5384024≤f.WF; omega) (by change f.WF≤5386790; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap19 999980000000000000 _ _ jointGap19_q2 f seed (by change 5384024≤f.WF; omega) (by change f.WF≤5386790; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5395093 : f.WF≤5395093
        ·
          by_cases h5389558 : f.WF≤5389558
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap20 499990000000000000 _ _ jointGap20_q1 f seed (by change 5386791≤f.WF; omega) (by change f.WF≤5389558; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap20 999980000000000000 _ _ jointGap20_q2 f seed (by change 5386791≤f.WF; omega) (by change f.WF≤5389558; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5392325 : f.WF≤5392325
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap21 499990000000000000 _ _ jointGap21_q1 f seed (by change 5389559≤f.WF; omega) (by change f.WF≤5392325; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap21 999980000000000000 _ _ jointGap21_q2 f seed (by change 5389559≤f.WF; omega) (by change f.WF≤5392325; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap22 499990000000000000 _ _ jointGap22_q1 f seed (by change 5392326≤f.WF; omega) (by change f.WF≤5395093; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap22 999980000000000000 _ _ jointGap22_q2 f seed (by change 5392326≤f.WF; omega) (by change f.WF≤5395093; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5400628 : f.WF≤5400628
          ·
            by_cases h5397860 : f.WF≤5397860
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap23 499990000000000000 _ _ jointGap23_q1 f seed (by change 5395094≤f.WF; omega) (by change f.WF≤5397860; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap23 999980000000000000 _ _ jointGap23_q2 f seed (by change 5395094≤f.WF; omega) (by change f.WF≤5397860; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap24 499990000000000000 _ _ jointGap24_q1 f seed (by change 5397861≤f.WF; omega) (by change f.WF≤5400628; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap24 999980000000000000 _ _ jointGap24_q2 f seed (by change 5397861≤f.WF; omega) (by change f.WF≤5400628; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5402012 : f.WF≤5402012
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap25 499990000000000000 _ _ jointGap25_q1 f seed (by change 5400629≤f.WF; omega) (by change f.WF≤5402012; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap25 999980000000000000 _ _ jointGap25_q2 f seed (by change 5400629≤f.WF; omega) (by change f.WF≤5402012; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap26 499990000000000000 _ _ jointGap26_q1 f seed (by change 5402013≤f.WF; omega) (by change f.WF≤5403395; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap26 999980000000000000 _ _ jointGap26_q2 f seed (by change 5402013≤f.WF; omega) (by change f.WF≤5403395; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases h5415849 : f.WF≤5415849
    ·
      by_cases h5411006 : f.WF≤5411006
      ·
        by_cases h5407547 : f.WF≤5407547
        ·
          by_cases h5404779 : f.WF≤5404779
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap27 499990000000000000 _ _ jointGap27_q1 f seed (by change 5403396≤f.WF; omega) (by change f.WF≤5404779; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap27 999980000000000000 _ _ jointGap27_q2 f seed (by change 5403396≤f.WF; omega) (by change f.WF≤5404779; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5406163 : f.WF≤5406163
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap28 499990000000000000 _ _ jointGap28_q1 f seed (by change 5404780≤f.WF; omega) (by change f.WF≤5406163; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap28 999980000000000000 _ _ jointGap28_q2 f seed (by change 5404780≤f.WF; omega) (by change f.WF≤5406163; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap29 499990000000000000 _ _ jointGap29_q1 f seed (by change 5406164≤f.WF; omega) (by change f.WF≤5407547; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap29 999980000000000000 _ _ jointGap29_q2 f seed (by change 5406164≤f.WF; omega) (by change f.WF≤5407547; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5408930 : f.WF≤5408930
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap30 499990000000000000 _ _ jointGap30_q1 f seed (by change 5407548≤f.WF; omega) (by change f.WF≤5408930; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap30 999980000000000000 _ _ jointGap30_q2 f seed (by change 5407548≤f.WF; omega) (by change f.WF≤5408930; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5410314 : f.WF≤5410314
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap31 499990000000000000 _ _ jointGap31_q1 f seed (by change 5408931≤f.WF; omega) (by change f.WF≤5410314; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap31 999980000000000000 _ _ jointGap31_q2 f seed (by change 5408931≤f.WF; omega) (by change f.WF≤5410314; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap32 499990000000000000 _ _ jointGap32_q1 f seed (by change 5410315≤f.WF; omega) (by change f.WF≤5411006; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap32 999980000000000000 _ _ jointGap32_q2 f seed (by change 5410315≤f.WF; omega) (by change f.WF≤5411006; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5413082 : f.WF≤5413082
        ·
          by_cases h5411698 : f.WF≤5411698
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap33 499990000000000000 _ _ jointGap33_q1 f seed (by change 5411007≤f.WF; omega) (by change f.WF≤5411698; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap33 999980000000000000 _ _ jointGap33_q2 f seed (by change 5411007≤f.WF; omega) (by change f.WF≤5411698; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5412390 : f.WF≤5412390
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap34 499990000000000000 _ _ jointGap34_q1 f seed (by change 5411699≤f.WF; omega) (by change f.WF≤5412390; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap34 999980000000000000 _ _ jointGap34_q2 f seed (by change 5411699≤f.WF; omega) (by change f.WF≤5412390; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap35 499990000000000000 _ _ jointGap35_q1 f seed (by change 5412391≤f.WF; omega) (by change f.WF≤5413082; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap35 999980000000000000 _ _ jointGap35_q2 f seed (by change 5412391≤f.WF; omega) (by change f.WF≤5413082; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5414465 : f.WF≤5414465
          ·
            by_cases h5413774 : f.WF≤5413774
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap36 499990000000000000 _ _ jointGap36_q1 f seed (by change 5413083≤f.WF; omega) (by change f.WF≤5413774; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap36 999980000000000000 _ _ jointGap36_q2 f seed (by change 5413083≤f.WF; omega) (by change f.WF≤5413774; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap37 499990000000000000 _ _ jointGap37_q1 f seed (by change 5413775≤f.WF; omega) (by change f.WF≤5414465; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap37 999980000000000000 _ _ jointGap37_q2 f seed (by change 5413775≤f.WF; omega) (by change f.WF≤5414465; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5415157 : f.WF≤5415157
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap38 499990000000000000 _ _ jointGap38_q1 f seed (by change 5414466≤f.WF; omega) (by change f.WF≤5415157; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap38 999980000000000000 _ _ jointGap38_q2 f seed (by change 5414466≤f.WF; omega) (by change f.WF≤5415157; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap39 499990000000000000 _ _ jointGap39_q1 f seed (by change 5415158≤f.WF; omega) (by change f.WF≤5415849; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap39 999980000000000000 _ _ jointGap39_q2 f seed (by change 5415158≤f.WF; omega) (by change f.WF≤5415849; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h5418617 : f.WF≤5418617
      ·
        by_cases h5417233 : f.WF≤5417233
        ·
          by_cases h5416541 : f.WF≤5416541
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap40 499990000000000000 _ _ jointGap40_q1 f seed (by change 5415850≤f.WF; omega) (by change f.WF≤5416541; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap40 999980000000000000 _ _ jointGap40_q2 f seed (by change 5415850≤f.WF; omega) (by change f.WF≤5416541; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5416887 : f.WF≤5416887
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap41 499990000000000000 _ _ jointGap41_q1 f seed (by change 5416542≤f.WF; omega) (by change f.WF≤5416887; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap41 999980000000000000 _ _ jointGap41_q2 f seed (by change 5416542≤f.WF; omega) (by change f.WF≤5416887; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap42 499990000000000000 _ _ jointGap42_q1 f seed (by change 5416888≤f.WF; omega) (by change f.WF≤5417233; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap42 999980000000000000 _ _ jointGap42_q2 f seed (by change 5416888≤f.WF; omega) (by change f.WF≤5417233; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5417925 : f.WF≤5417925
          ·
            by_cases h5417579 : f.WF≤5417579
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap43 499990000000000000 _ _ jointGap43_q1 f seed (by change 5417234≤f.WF; omega) (by change f.WF≤5417579; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap43 999980000000000000 _ _ jointGap43_q2 f seed (by change 5417234≤f.WF; omega) (by change f.WF≤5417579; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap44 499990000000000000 _ _ jointGap44_q1 f seed (by change 5417580≤f.WF; omega) (by change f.WF≤5417925; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap44 999980000000000000 _ _ jointGap44_q2 f seed (by change 5417580≤f.WF; omega) (by change f.WF≤5417925; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5418271 : f.WF≤5418271
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap45 499990000000000000 _ _ jointGap45_q1 f seed (by change 5417926≤f.WF; omega) (by change f.WF≤5418271; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap45 999980000000000000 _ _ jointGap45_q2 f seed (by change 5417926≤f.WF; omega) (by change f.WF≤5418271; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap46 499990000000000000 _ _ jointGap46_q1 f seed (by change 5418272≤f.WF; omega) (by change f.WF≤5418617; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap46 999980000000000000 _ _ jointGap46_q2 f seed (by change 5418272≤f.WF; omega) (by change f.WF≤5418617; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5419309 : f.WF≤5419309
        ·
          by_cases h5418963 : f.WF≤5418963
          ·
            rcases hq with rfl|rfl
            · exact labels_of_ticket (Or.inl rfl) jointGap47 499990000000000000 _ _ jointGap47_q1 f seed (by change 5418618≤f.WF; omega) (by change f.WF≤5418963; omega) ncap S P Az deg onF many agree bad forced gap
            · exact labels_of_ticket (Or.inr rfl) jointGap47 999980000000000000 _ _ jointGap47_q2 f seed (by change 5418618≤f.WF; omega) (by change f.WF≤5418963; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5419136 : f.WF≤5419136
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap48 499990000000000000 _ _ jointGap48_q1 f seed (by change 5418964≤f.WF; omega) (by change f.WF≤5419136; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap48 999980000000000000 _ _ jointGap48_q2 f seed (by change 5418964≤f.WF; omega) (by change f.WF≤5419136; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap49 499990000000000000 _ _ jointGap49_q1 f seed (by change 5419137≤f.WF; omega) (by change f.WF≤5419309; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap49 999980000000000000 _ _ jointGap49_q2 f seed (by change 5419137≤f.WF; omega) (by change f.WF≤5419309; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5419655 : f.WF≤5419655
          ·
            by_cases h5419482 : f.WF≤5419482
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap50 499990000000000000 _ _ jointGap50_q1 f seed (by change 5419310≤f.WF; omega) (by change f.WF≤5419482; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap50 999980000000000000 _ _ jointGap50_q2 f seed (by change 5419310≤f.WF; omega) (by change f.WF≤5419482; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap51 499990000000000000 _ _ jointGap51_q1 f seed (by change 5419483≤f.WF; omega) (by change f.WF≤5419655; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap51 999980000000000000 _ _ jointGap51_q2 f seed (by change 5419483≤f.WF; omega) (by change f.WF≤5419655; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5419828 : f.WF≤5419828
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap52 499990000000000000 _ _ jointGap52_q1 f seed (by change 5419656≤f.WF; omega) (by change f.WF≤5419828; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap52 999980000000000000 _ _ jointGap52_q2 f seed (by change 5419656≤f.WF; omega) (by change f.WF≤5419828; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap53 499990000000000000 _ _ jointGap53_q1 f seed (by change 5419829≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap53 999980000000000000 _ _ jointGap53_q2 f seed (by change 5419829≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S P Az deg onF many agree bad forced gap
theorem pxlLowScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5420000)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21142)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases h5403395 : f.WF≤5403395
  ·
    by_cases h5359114 : f.WF≤5359114
    ·
      by_cases h5309296 : f.WF≤5309296
      ·
        by_cases h5276085 : f.WF≤5276085
        ·
          by_cases h5253944 : f.WF≤5253944
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap0 _ _ jointGap0_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5253944; omega) ncap S Az deg onF many agree forced gap).trans jointGap0_deg
          ·
            by_cases h5265014 : f.WF≤5265014
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap1 _ _ jointGap1_q1 (by decide) f lift seed (by change 5253945≤f.WF; omega) (by change f.WF≤5265014; omega) ncap S Az deg onF many agree forced gap).trans jointGap1_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap2 _ _ jointGap2_q1 (by decide) f lift seed (by change 5265015≤f.WF; omega) (by change f.WF≤5276085; omega) ncap S Az deg onF many agree forced gap).trans jointGap2_deg
        ·
          by_cases h5287155 : f.WF≤5287155
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap3 _ _ jointGap3_q1 (by decide) f lift seed (by change 5276086≤f.WF; omega) (by change f.WF≤5287155; omega) ncap S Az deg onF many agree forced gap).trans jointGap3_deg
          ·
            by_cases h5298226 : f.WF≤5298226
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap4 _ _ jointGap4_q1 (by decide) f lift seed (by change 5287156≤f.WF; omega) (by change f.WF≤5298226; omega) ncap S Az deg onF many agree forced gap).trans jointGap4_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap5 _ _ jointGap5_q1 (by decide) f lift seed (by change 5298227≤f.WF; omega) (by change f.WF≤5309296; omega) ncap S Az deg onF many agree forced gap).trans jointGap5_deg
      ·
        by_cases h5336973 : f.WF≤5336973
        ·
          by_cases h5320367 : f.WF≤5320367
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap6 _ _ jointGap6_q1 (by decide) f lift seed (by change 5309297≤f.WF; omega) (by change f.WF≤5320367; omega) ncap S Az deg onF many agree forced gap).trans jointGap6_deg
          ·
            by_cases h5331437 : f.WF≤5331437
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap7 _ _ jointGap7_q1 (by decide) f lift seed (by change 5320368≤f.WF; omega) (by change f.WF≤5331437; omega) ncap S Az deg onF many agree forced gap).trans jointGap7_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap8 _ _ jointGap8_q1 (by decide) f lift seed (by change 5331438≤f.WF; omega) (by change f.WF≤5336973; omega) ncap S Az deg onF many agree forced gap).trans jointGap8_deg
        ·
          by_cases h5348043 : f.WF≤5348043
          ·
            by_cases h5342508 : f.WF≤5342508
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap9 _ _ jointGap9_q1 (by decide) f lift seed (by change 5336974≤f.WF; omega) (by change f.WF≤5342508; omega) ncap S Az deg onF many agree forced gap).trans jointGap9_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap10 _ _ jointGap10_q1 (by decide) f lift seed (by change 5342509≤f.WF; omega) (by change f.WF≤5348043; omega) ncap S Az deg onF many agree forced gap).trans jointGap10_deg
          ·
            by_cases h5353578 : f.WF≤5353578
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap11 _ _ jointGap11_q1 (by decide) f lift seed (by change 5348044≤f.WF; omega) (by change f.WF≤5353578; omega) ncap S Az deg onF many agree forced gap).trans jointGap11_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap12 _ _ jointGap12_q1 (by decide) f lift seed (by change 5353579≤f.WF; omega) (by change f.WF≤5359114; omega) ncap S Az deg onF many agree forced gap).trans jointGap12_deg
    ·
      by_cases h5386790 : f.WF≤5386790
      ·
        by_cases h5375719 : f.WF≤5375719
        ·
          by_cases h5364649 : f.WF≤5364649
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap13 _ _ jointGap13_q1 (by decide) f lift seed (by change 5359115≤f.WF; omega) (by change f.WF≤5364649; omega) ncap S Az deg onF many agree forced gap).trans jointGap13_deg
          ·
            by_cases h5370184 : f.WF≤5370184
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap14 _ _ jointGap14_q1 (by decide) f lift seed (by change 5364650≤f.WF; omega) (by change f.WF≤5370184; omega) ncap S Az deg onF many agree forced gap).trans jointGap14_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap15 _ _ jointGap15_q1 (by decide) f lift seed (by change 5370185≤f.WF; omega) (by change f.WF≤5375719; omega) ncap S Az deg onF many agree forced gap).trans jointGap15_deg
        ·
          by_cases h5381255 : f.WF≤5381255
          ·
            by_cases h5378487 : f.WF≤5378487
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap16 _ _ jointGap16_q1 (by decide) f lift seed (by change 5375720≤f.WF; omega) (by change f.WF≤5378487; omega) ncap S Az deg onF many agree forced gap).trans jointGap16_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap17 _ _ jointGap17_q1 (by decide) f lift seed (by change 5378488≤f.WF; omega) (by change f.WF≤5381255; omega) ncap S Az deg onF many agree forced gap).trans jointGap17_deg
          ·
            by_cases h5384023 : f.WF≤5384023
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap18 _ _ jointGap18_q1 (by decide) f lift seed (by change 5381256≤f.WF; omega) (by change f.WF≤5384023; omega) ncap S Az deg onF many agree forced gap).trans jointGap18_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap19 _ _ jointGap19_q1 (by decide) f lift seed (by change 5384024≤f.WF; omega) (by change f.WF≤5386790; omega) ncap S Az deg onF many agree forced gap).trans jointGap19_deg
      ·
        by_cases h5395093 : f.WF≤5395093
        ·
          by_cases h5389558 : f.WF≤5389558
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap20 _ _ jointGap20_q1 (by decide) f lift seed (by change 5386791≤f.WF; omega) (by change f.WF≤5389558; omega) ncap S Az deg onF many agree forced gap).trans jointGap20_deg
          ·
            by_cases h5392325 : f.WF≤5392325
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap21 _ _ jointGap21_q1 (by decide) f lift seed (by change 5389559≤f.WF; omega) (by change f.WF≤5392325; omega) ncap S Az deg onF many agree forced gap).trans jointGap21_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap22 _ _ jointGap22_q1 (by decide) f lift seed (by change 5392326≤f.WF; omega) (by change f.WF≤5395093; omega) ncap S Az deg onF many agree forced gap).trans jointGap22_deg
        ·
          by_cases h5400628 : f.WF≤5400628
          ·
            by_cases h5397860 : f.WF≤5397860
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap23 _ _ jointGap23_q1 (by decide) f lift seed (by change 5395094≤f.WF; omega) (by change f.WF≤5397860; omega) ncap S Az deg onF many agree forced gap).trans jointGap23_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap24 _ _ jointGap24_q1 (by decide) f lift seed (by change 5397861≤f.WF; omega) (by change f.WF≤5400628; omega) ncap S Az deg onF many agree forced gap).trans jointGap24_deg
          ·
            by_cases h5402012 : f.WF≤5402012
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap25 _ _ jointGap25_q1 (by decide) f lift seed (by change 5400629≤f.WF; omega) (by change f.WF≤5402012; omega) ncap S Az deg onF many agree forced gap).trans jointGap25_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap26 _ _ jointGap26_q1 (by decide) f lift seed (by change 5402013≤f.WF; omega) (by change f.WF≤5403395; omega) ncap S Az deg onF many agree forced gap).trans jointGap26_deg
  ·
    by_cases h5415849 : f.WF≤5415849
    ·
      by_cases h5411006 : f.WF≤5411006
      ·
        by_cases h5407547 : f.WF≤5407547
        ·
          by_cases h5404779 : f.WF≤5404779
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap27 _ _ jointGap27_q1 (by decide) f lift seed (by change 5403396≤f.WF; omega) (by change f.WF≤5404779; omega) ncap S Az deg onF many agree forced gap).trans jointGap27_deg
          ·
            by_cases h5406163 : f.WF≤5406163
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap28 _ _ jointGap28_q1 (by decide) f lift seed (by change 5404780≤f.WF; omega) (by change f.WF≤5406163; omega) ncap S Az deg onF many agree forced gap).trans jointGap28_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap29 _ _ jointGap29_q1 (by decide) f lift seed (by change 5406164≤f.WF; omega) (by change f.WF≤5407547; omega) ncap S Az deg onF many agree forced gap).trans jointGap29_deg
        ·
          by_cases h5408930 : f.WF≤5408930
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap30 _ _ jointGap30_q1 (by decide) f lift seed (by change 5407548≤f.WF; omega) (by change f.WF≤5408930; omega) ncap S Az deg onF many agree forced gap).trans jointGap30_deg
          ·
            by_cases h5410314 : f.WF≤5410314
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap31 _ _ jointGap31_q1 (by decide) f lift seed (by change 5408931≤f.WF; omega) (by change f.WF≤5410314; omega) ncap S Az deg onF many agree forced gap).trans jointGap31_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap32 _ _ jointGap32_q1 (by decide) f lift seed (by change 5410315≤f.WF; omega) (by change f.WF≤5411006; omega) ncap S Az deg onF many agree forced gap).trans jointGap32_deg
      ·
        by_cases h5413082 : f.WF≤5413082
        ·
          by_cases h5411698 : f.WF≤5411698
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap33 _ _ jointGap33_q1 (by decide) f lift seed (by change 5411007≤f.WF; omega) (by change f.WF≤5411698; omega) ncap S Az deg onF many agree forced gap).trans jointGap33_deg
          ·
            by_cases h5412390 : f.WF≤5412390
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap34 _ _ jointGap34_q1 (by decide) f lift seed (by change 5411699≤f.WF; omega) (by change f.WF≤5412390; omega) ncap S Az deg onF many agree forced gap).trans jointGap34_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap35 _ _ jointGap35_q1 (by decide) f lift seed (by change 5412391≤f.WF; omega) (by change f.WF≤5413082; omega) ncap S Az deg onF many agree forced gap).trans jointGap35_deg
        ·
          by_cases h5414465 : f.WF≤5414465
          ·
            by_cases h5413774 : f.WF≤5413774
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap36 _ _ jointGap36_q1 (by decide) f lift seed (by change 5413083≤f.WF; omega) (by change f.WF≤5413774; omega) ncap S Az deg onF many agree forced gap).trans jointGap36_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap37 _ _ jointGap37_q1 (by decide) f lift seed (by change 5413775≤f.WF; omega) (by change f.WF≤5414465; omega) ncap S Az deg onF many agree forced gap).trans jointGap37_deg
          ·
            by_cases h5415157 : f.WF≤5415157
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap38 _ _ jointGap38_q1 (by decide) f lift seed (by change 5414466≤f.WF; omega) (by change f.WF≤5415157; omega) ncap S Az deg onF many agree forced gap).trans jointGap38_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap39 _ _ jointGap39_q1 (by decide) f lift seed (by change 5415158≤f.WF; omega) (by change f.WF≤5415849; omega) ncap S Az deg onF many agree forced gap).trans jointGap39_deg
    ·
      by_cases h5418617 : f.WF≤5418617
      ·
        by_cases h5417233 : f.WF≤5417233
        ·
          by_cases h5416541 : f.WF≤5416541
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap40 _ _ jointGap40_q1 (by decide) f lift seed (by change 5415850≤f.WF; omega) (by change f.WF≤5416541; omega) ncap S Az deg onF many agree forced gap).trans jointGap40_deg
          ·
            by_cases h5416887 : f.WF≤5416887
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap41 _ _ jointGap41_q1 (by decide) f lift seed (by change 5416542≤f.WF; omega) (by change f.WF≤5416887; omega) ncap S Az deg onF many agree forced gap).trans jointGap41_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap42 _ _ jointGap42_q1 (by decide) f lift seed (by change 5416888≤f.WF; omega) (by change f.WF≤5417233; omega) ncap S Az deg onF many agree forced gap).trans jointGap42_deg
        ·
          by_cases h5417925 : f.WF≤5417925
          ·
            by_cases h5417579 : f.WF≤5417579
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap43 _ _ jointGap43_q1 (by decide) f lift seed (by change 5417234≤f.WF; omega) (by change f.WF≤5417579; omega) ncap S Az deg onF many agree forced gap).trans jointGap43_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap44 _ _ jointGap44_q1 (by decide) f lift seed (by change 5417580≤f.WF; omega) (by change f.WF≤5417925; omega) ncap S Az deg onF many agree forced gap).trans jointGap44_deg
          ·
            by_cases h5418271 : f.WF≤5418271
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap45 _ _ jointGap45_q1 (by decide) f lift seed (by change 5417926≤f.WF; omega) (by change f.WF≤5418271; omega) ncap S Az deg onF many agree forced gap).trans jointGap45_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap46 _ _ jointGap46_q1 (by decide) f lift seed (by change 5418272≤f.WF; omega) (by change f.WF≤5418617; omega) ncap S Az deg onF many agree forced gap).trans jointGap46_deg
      ·
        by_cases h5419309 : f.WF≤5419309
        ·
          by_cases h5418963 : f.WF≤5418963
          ·
            exact (B6412ExactScalar.scalar_of_ticket jointGap47 _ _ jointGap47_q1 (by decide) f lift seed (by change 5418618≤f.WF; omega) (by change f.WF≤5418963; omega) ncap S Az deg onF many agree forced gap).trans jointGap47_deg
          ·
            by_cases h5419136 : f.WF≤5419136
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap48 _ _ jointGap48_q1 (by decide) f lift seed (by change 5418964≤f.WF; omega) (by change f.WF≤5419136; omega) ncap S Az deg onF many agree forced gap).trans jointGap48_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap49 _ _ jointGap49_q1 (by decide) f lift seed (by change 5419137≤f.WF; omega) (by change f.WF≤5419309; omega) ncap S Az deg onF many agree forced gap).trans jointGap49_deg
        ·
          by_cases h5419655 : f.WF≤5419655
          ·
            by_cases h5419482 : f.WF≤5419482
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap50 _ _ jointGap50_q1 (by decide) f lift seed (by change 5419310≤f.WF; omega) (by change f.WF≤5419482; omega) ncap S Az deg onF many agree forced gap).trans jointGap50_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap51 _ _ jointGap51_q1 (by decide) f lift seed (by change 5419483≤f.WF; omega) (by change f.WF≤5419655; omega) ncap S Az deg onF many agree forced gap).trans jointGap51_deg
          ·
            by_cases h5419828 : f.WF≤5419828
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap52 _ _ jointGap52_q1 (by decide) f lift seed (by change 5419656≤f.WF; omega) (by change f.WF≤5419828; omega) ncap S Az deg onF many agree forced gap).trans jointGap52_deg
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap53 _ _ jointGap53_q1 (by decide) f lift seed (by change 5419829≤f.WF; omega) (by change f.WF≤5420000; omega) ncap S Az deg onF many agree forced gap).trans jointGap53_deg
theorem pxlLowExtendedLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5420100)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21142)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases old : f.WF≤5420000
  · exact pxlLowLabels hq f seed low old ncap S P Az deg onF many agree bad forced gap
  · rcases hq with rfl|rfl
    · exact labels_of_ticket (Or.inl rfl) lowExtension6416 499990000000000000 _ _ lowExtension6416_q1 f seed (by change 5420001≤f.WF; omega) (by change f.WF≤5420100; omega) ncap S P Az deg onF many agree bad forced gap
    · exact labels_of_ticket (Or.inr rfl) lowExtension6416 999980000000000000 _ _ lowExtension6416_q2 f seed (by change 5420001≤f.WF; omega) (by change f.WF≤5420100; omega) ncap S P Az deg onF many agree bad forced gap

theorem pxlLowExtendedScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5420100)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21142)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases old : f.WF≤5420000
  · exact pxlLowScalar f lift seed low old ncap S Az deg onF many agree forced gap
  · exact (B6412ExactScalar.scalar_of_ticket lowExtension6416 _ _ lowExtension6416_q1 (by decide) f lift seed (by change 5420001≤f.WF; omega) (by change f.WF≤5420100; omega) ncap S Az deg onF many agree forced gap).trans lowExtension6416_deg

theorem jointSplitLabels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5242874≤f.WF) (high : f.WF≤5872020)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤21142)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481627≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,(jointGapCut6416 f.WF:ℤ)≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases small : f.WF≤5470000
  · simp only [jointGapCut6416,if_pos small,Nat.cast_ofNat] at gap
    by_cases h5455805 : f.WF≤5455805
    ·
      by_cases h5409671 : f.WF≤5409671
      ·
        by_cases h5349340 : f.WF≤5349340
        ·
          by_cases h5299655 : f.WF≤5299655
          ·
            by_cases h5271264 : f.WF≤5271264
            ·
              by_cases h5257069 : f.WF≤5257069
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap54 199999000000000000 _ _ jointGap54_q1 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5257069; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap54 399998000000000000 _ _ jointGap54_q2 f seed (by change 5242874≤f.WF; omega) (by change f.WF≤5257069; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap55 199999000000000000 _ _ jointGap55_q1 f seed (by change 5257070≤f.WF; omega) (by change f.WF≤5271264; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap55 399998000000000000 _ _ jointGap55_q2 f seed (by change 5257070≤f.WF; omega) (by change f.WF≤5271264; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5285460 : f.WF≤5285460
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap56 199999000000000000 _ _ jointGap56_q1 f seed (by change 5271265≤f.WF; omega) (by change f.WF≤5285460; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap56 399998000000000000 _ _ jointGap56_q2 f seed (by change 5271265≤f.WF; omega) (by change f.WF≤5285460; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap57 199999000000000000 _ _ jointGap57_q1 f seed (by change 5285461≤f.WF; omega) (by change f.WF≤5299655; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap57 399998000000000000 _ _ jointGap57_q2 f seed (by change 5285461≤f.WF; omega) (by change f.WF≤5299655; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5328046 : f.WF≤5328046
            ·
              by_cases h5313851 : f.WF≤5313851
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap58 199999000000000000 _ _ jointGap58_q1 f seed (by change 5299656≤f.WF; omega) (by change f.WF≤5313851; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap58 399998000000000000 _ _ jointGap58_q2 f seed (by change 5299656≤f.WF; omega) (by change f.WF≤5313851; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap59 199999000000000000 _ _ jointGap59_q1 f seed (by change 5313852≤f.WF; omega) (by change f.WF≤5328046; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap59 399998000000000000 _ _ jointGap59_q2 f seed (by change 5313852≤f.WF; omega) (by change f.WF≤5328046; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5342242 : f.WF≤5342242
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap60 199999000000000000 _ _ jointGap60_q1 f seed (by change 5328047≤f.WF; omega) (by change f.WF≤5342242; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap60 399998000000000000 _ _ jointGap60_q2 f seed (by change 5328047≤f.WF; omega) (by change f.WF≤5342242; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap61 199999000000000000 _ _ jointGap61_q1 f seed (by change 5342243≤f.WF; omega) (by change f.WF≤5349340; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap61 399998000000000000 _ _ jointGap61_q2 f seed (by change 5342243≤f.WF; omega) (by change f.WF≤5349340; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5377731 : f.WF≤5377731
          ·
            by_cases h5363535 : f.WF≤5363535
            ·
              by_cases h5356437 : f.WF≤5356437
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap62 199999000000000000 _ _ jointGap62_q1 f seed (by change 5349341≤f.WF; omega) (by change f.WF≤5356437; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap62 399998000000000000 _ _ jointGap62_q2 f seed (by change 5349341≤f.WF; omega) (by change f.WF≤5356437; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap63 199999000000000000 _ _ jointGap63_q1 f seed (by change 5356438≤f.WF; omega) (by change f.WF≤5363535; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap63 399998000000000000 _ _ jointGap63_q2 f seed (by change 5356438≤f.WF; omega) (by change f.WF≤5363535; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5370633 : f.WF≤5370633
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap64 199999000000000000 _ _ jointGap64_q1 f seed (by change 5363536≤f.WF; omega) (by change f.WF≤5370633; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap64 399998000000000000 _ _ jointGap64_q2 f seed (by change 5363536≤f.WF; omega) (by change f.WF≤5370633; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap65 199999000000000000 _ _ jointGap65_q1 f seed (by change 5370634≤f.WF; omega) (by change f.WF≤5377731; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap65 399998000000000000 _ _ jointGap65_q2 f seed (by change 5370634≤f.WF; omega) (by change f.WF≤5377731; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5391926 : f.WF≤5391926
            ·
              by_cases h5384828 : f.WF≤5384828
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap66 199999000000000000 _ _ jointGap66_q1 f seed (by change 5377732≤f.WF; omega) (by change f.WF≤5384828; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap66 399998000000000000 _ _ jointGap66_q2 f seed (by change 5377732≤f.WF; omega) (by change f.WF≤5384828; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap67 199999000000000000 _ _ jointGap67_q1 f seed (by change 5384829≤f.WF; omega) (by change f.WF≤5391926; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap67 399998000000000000 _ _ jointGap67_q2 f seed (by change 5384829≤f.WF; omega) (by change f.WF≤5391926; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5399024 : f.WF≤5399024
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap68 199999000000000000 _ _ jointGap68_q1 f seed (by change 5391927≤f.WF; omega) (by change f.WF≤5399024; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap68 399998000000000000 _ _ jointGap68_q2 f seed (by change 5391927≤f.WF; omega) (by change f.WF≤5399024; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                by_cases h5406122 : f.WF≤5406122
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap69 199999000000000000 _ _ jointGap69_q1 f seed (by change 5399025≤f.WF; omega) (by change f.WF≤5406122; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap69 399998000000000000 _ _ jointGap69_q2 f seed (by change 5399025≤f.WF; omega) (by change f.WF≤5406122; omega) ncap S P Az deg onF many agree bad forced gap
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap70 199999000000000000 _ _ jointGap70_q1 f seed (by change 5406123≤f.WF; omega) (by change f.WF≤5409671; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap70 399998000000000000 _ _ jointGap70_q2 f seed (by change 5406123≤f.WF; omega) (by change f.WF≤5409671; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5438062 : f.WF≤5438062
        ·
          by_cases h5423866 : f.WF≤5423866
          ·
            by_cases h5416768 : f.WF≤5416768
            ·
              by_cases h5413219 : f.WF≤5413219
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap71 199999000000000000 _ _ jointGap71_q1 f seed (by change 5409672≤f.WF; omega) (by change f.WF≤5413219; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap71 399998000000000000 _ _ jointGap71_q2 f seed (by change 5409672≤f.WF; omega) (by change f.WF≤5413219; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap72 199999000000000000 _ _ jointGap72_q1 f seed (by change 5413220≤f.WF; omega) (by change f.WF≤5416768; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap72 399998000000000000 _ _ jointGap72_q2 f seed (by change 5413220≤f.WF; omega) (by change f.WF≤5416768; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5420317 : f.WF≤5420317
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap73 199999000000000000 _ _ jointGap73_q1 f seed (by change 5416769≤f.WF; omega) (by change f.WF≤5420317; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap73 399998000000000000 _ _ jointGap73_q2 f seed (by change 5416769≤f.WF; omega) (by change f.WF≤5420317; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap74 199999000000000000 _ _ jointGap74_q1 f seed (by change 5420318≤f.WF; omega) (by change f.WF≤5423866; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap74 399998000000000000 _ _ jointGap74_q2 f seed (by change 5420318≤f.WF; omega) (by change f.WF≤5423866; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5430964 : f.WF≤5430964
            ·
              by_cases h5427415 : f.WF≤5427415
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap75 199999000000000000 _ _ jointGap75_q1 f seed (by change 5423867≤f.WF; omega) (by change f.WF≤5427415; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap75 399998000000000000 _ _ jointGap75_q2 f seed (by change 5423867≤f.WF; omega) (by change f.WF≤5427415; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap76 199999000000000000 _ _ jointGap76_q1 f seed (by change 5427416≤f.WF; omega) (by change f.WF≤5430964; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap76 399998000000000000 _ _ jointGap76_q2 f seed (by change 5427416≤f.WF; omega) (by change f.WF≤5430964; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5434513 : f.WF≤5434513
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap77 199999000000000000 _ _ jointGap77_q1 f seed (by change 5430965≤f.WF; omega) (by change f.WF≤5434513; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap77 399998000000000000 _ _ jointGap77_q2 f seed (by change 5430965≤f.WF; omega) (by change f.WF≤5434513; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap78 199999000000000000 _ _ jointGap78_q1 f seed (by change 5434514≤f.WF; omega) (by change f.WF≤5438062; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap78 399998000000000000 _ _ jointGap78_q2 f seed (by change 5434514≤f.WF; omega) (by change f.WF≤5438062; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5446934 : f.WF≤5446934
          ·
            by_cases h5443385 : f.WF≤5443385
            ·
              by_cases h5441610 : f.WF≤5441610
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap79 199999000000000000 _ _ jointGap79_q1 f seed (by change 5438063≤f.WF; omega) (by change f.WF≤5441610; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap79 399998000000000000 _ _ jointGap79_q2 f seed (by change 5438063≤f.WF; omega) (by change f.WF≤5441610; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap80 199999000000000000 _ _ jointGap80_q1 f seed (by change 5441611≤f.WF; omega) (by change f.WF≤5443385; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap80 399998000000000000 _ _ jointGap80_q2 f seed (by change 5441611≤f.WF; omega) (by change f.WF≤5443385; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5445159 : f.WF≤5445159
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap81 199999000000000000 _ _ jointGap81_q1 f seed (by change 5443386≤f.WF; omega) (by change f.WF≤5445159; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap81 399998000000000000 _ _ jointGap81_q2 f seed (by change 5443386≤f.WF; omega) (by change f.WF≤5445159; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap82 199999000000000000 _ _ jointGap82_q1 f seed (by change 5445160≤f.WF; omega) (by change f.WF≤5446934; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap82 399998000000000000 _ _ jointGap82_q2 f seed (by change 5445160≤f.WF; omega) (by change f.WF≤5446934; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5450483 : f.WF≤5450483
            ·
              by_cases h5448708 : f.WF≤5448708
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap83 199999000000000000 _ _ jointGap83_q1 f seed (by change 5446935≤f.WF; omega) (by change f.WF≤5448708; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap83 399998000000000000 _ _ jointGap83_q2 f seed (by change 5446935≤f.WF; omega) (by change f.WF≤5448708; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap84 199999000000000000 _ _ jointGap84_q1 f seed (by change 5448709≤f.WF; omega) (by change f.WF≤5450483; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap84 399998000000000000 _ _ jointGap84_q2 f seed (by change 5448709≤f.WF; omega) (by change f.WF≤5450483; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5452257 : f.WF≤5452257
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap85 199999000000000000 _ _ jointGap85_q1 f seed (by change 5450484≤f.WF; omega) (by change f.WF≤5452257; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap85 399998000000000000 _ _ jointGap85_q2 f seed (by change 5450484≤f.WF; omega) (by change f.WF≤5452257; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                by_cases h5454031 : f.WF≤5454031
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap86 199999000000000000 _ _ jointGap86_q1 f seed (by change 5452258≤f.WF; omega) (by change f.WF≤5454031; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap86 399998000000000000 _ _ jointGap86_q2 f seed (by change 5452258≤f.WF; omega) (by change f.WF≤5454031; omega) ncap S P Az deg onF many agree bad forced gap
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap87 199999000000000000 _ _ jointGap87_q1 f seed (by change 5454032≤f.WF; omega) (by change f.WF≤5455805; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap87 399998000000000000 _ _ jointGap87_q2 f seed (by change 5454032≤f.WF; omega) (by change f.WF≤5455805; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h5466896 : f.WF≤5466896
      ·
        by_cases h5462903 : f.WF≤5462903
        ·
          by_cases h5459354 : f.WF≤5459354
          ·
            by_cases h5457580 : f.WF≤5457580
            ·
              by_cases h5456693 : f.WF≤5456693
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap88 199999000000000000 _ _ jointGap88_q1 f seed (by change 5455806≤f.WF; omega) (by change f.WF≤5456693; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap88 399998000000000000 _ _ jointGap88_q2 f seed (by change 5455806≤f.WF; omega) (by change f.WF≤5456693; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap89 199999000000000000 _ _ jointGap89_q1 f seed (by change 5456694≤f.WF; omega) (by change f.WF≤5457580; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap89 399998000000000000 _ _ jointGap89_q2 f seed (by change 5456694≤f.WF; omega) (by change f.WF≤5457580; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5458467 : f.WF≤5458467
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap90 199999000000000000 _ _ jointGap90_q1 f seed (by change 5457581≤f.WF; omega) (by change f.WF≤5458467; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap90 399998000000000000 _ _ jointGap90_q2 f seed (by change 5457581≤f.WF; omega) (by change f.WF≤5458467; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap91 199999000000000000 _ _ jointGap91_q1 f seed (by change 5458468≤f.WF; omega) (by change f.WF≤5459354; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap91 399998000000000000 _ _ jointGap91_q2 f seed (by change 5458468≤f.WF; omega) (by change f.WF≤5459354; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5461129 : f.WF≤5461129
            ·
              by_cases h5460242 : f.WF≤5460242
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap92 199999000000000000 _ _ jointGap92_q1 f seed (by change 5459355≤f.WF; omega) (by change f.WF≤5460242; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap92 399998000000000000 _ _ jointGap92_q2 f seed (by change 5459355≤f.WF; omega) (by change f.WF≤5460242; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap93 199999000000000000 _ _ jointGap93_q1 f seed (by change 5460243≤f.WF; omega) (by change f.WF≤5461129; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap93 399998000000000000 _ _ jointGap93_q2 f seed (by change 5460243≤f.WF; omega) (by change f.WF≤5461129; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5462016 : f.WF≤5462016
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap94 199999000000000000 _ _ jointGap94_q1 f seed (by change 5461130≤f.WF; omega) (by change f.WF≤5462016; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap94 399998000000000000 _ _ jointGap94_q2 f seed (by change 5461130≤f.WF; omega) (by change f.WF≤5462016; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap95 199999000000000000 _ _ jointGap95_q1 f seed (by change 5462017≤f.WF; omega) (by change f.WF≤5462903; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap95 399998000000000000 _ _ jointGap95_q2 f seed (by change 5462017≤f.WF; omega) (by change f.WF≤5462903; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5464678 : f.WF≤5464678
          ·
            by_cases h5463791 : f.WF≤5463791
            ·
              by_cases h5463347 : f.WF≤5463347
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap96 199999000000000000 _ _ jointGap96_q1 f seed (by change 5462904≤f.WF; omega) (by change f.WF≤5463347; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap96 399998000000000000 _ _ jointGap96_q2 f seed (by change 5462904≤f.WF; omega) (by change f.WF≤5463347; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap97 199999000000000000 _ _ jointGap97_q1 f seed (by change 5463348≤f.WF; omega) (by change f.WF≤5463791; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap97 399998000000000000 _ _ jointGap97_q2 f seed (by change 5463348≤f.WF; omega) (by change f.WF≤5463791; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5464235 : f.WF≤5464235
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap98 199999000000000000 _ _ jointGap98_q1 f seed (by change 5463792≤f.WF; omega) (by change f.WF≤5464235; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap98 399998000000000000 _ _ jointGap98_q2 f seed (by change 5463792≤f.WF; omega) (by change f.WF≤5464235; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap99 199999000000000000 _ _ jointGap99_q1 f seed (by change 5464236≤f.WF; omega) (by change f.WF≤5464678; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap99 399998000000000000 _ _ jointGap99_q2 f seed (by change 5464236≤f.WF; omega) (by change f.WF≤5464678; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5465565 : f.WF≤5465565
            ·
              by_cases h5465122 : f.WF≤5465122
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap100 199999000000000000 _ _ jointGap100_q1 f seed (by change 5464679≤f.WF; omega) (by change f.WF≤5465122; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap100 399998000000000000 _ _ jointGap100_q2 f seed (by change 5464679≤f.WF; omega) (by change f.WF≤5465122; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap101 199999000000000000 _ _ jointGap101_q1 f seed (by change 5465123≤f.WF; omega) (by change f.WF≤5465565; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap101 399998000000000000 _ _ jointGap101_q2 f seed (by change 5465123≤f.WF; omega) (by change f.WF≤5465565; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5466009 : f.WF≤5466009
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap102 199999000000000000 _ _ jointGap102_q1 f seed (by change 5465566≤f.WF; omega) (by change f.WF≤5466009; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap102 399998000000000000 _ _ jointGap102_q2 f seed (by change 5465566≤f.WF; omega) (by change f.WF≤5466009; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                by_cases h5466452 : f.WF≤5466452
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap103 199999000000000000 _ _ jointGap103_q1 f seed (by change 5466010≤f.WF; omega) (by change f.WF≤5466452; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap103 399998000000000000 _ _ jointGap103_q2 f seed (by change 5466010≤f.WF; omega) (by change f.WF≤5466452; omega) ncap S P Az deg onF many agree bad forced gap
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap104 199999000000000000 _ _ jointGap104_q1 f seed (by change 5466453≤f.WF; omega) (by change f.WF≤5466896; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap104 399998000000000000 _ _ jointGap104_q2 f seed (by change 5466453≤f.WF; omega) (by change f.WF≤5466896; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5468892 : f.WF≤5468892
        ·
          by_cases h5468005 : f.WF≤5468005
          ·
            by_cases h5467561 : f.WF≤5467561
            ·
              by_cases h5467339 : f.WF≤5467339
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap105 199999000000000000 _ _ jointGap105_q1 f seed (by change 5466897≤f.WF; omega) (by change f.WF≤5467339; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap105 399998000000000000 _ _ jointGap105_q2 f seed (by change 5466897≤f.WF; omega) (by change f.WF≤5467339; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap106 199999000000000000 _ _ jointGap106_q1 f seed (by change 5467340≤f.WF; omega) (by change f.WF≤5467561; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap106 399998000000000000 _ _ jointGap106_q2 f seed (by change 5467340≤f.WF; omega) (by change f.WF≤5467561; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5467783 : f.WF≤5467783
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap107 199999000000000000 _ _ jointGap107_q1 f seed (by change 5467562≤f.WF; omega) (by change f.WF≤5467783; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap107 399998000000000000 _ _ jointGap107_q2 f seed (by change 5467562≤f.WF; omega) (by change f.WF≤5467783; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap108 199999000000000000 _ _ jointGap108_q1 f seed (by change 5467784≤f.WF; omega) (by change f.WF≤5468005; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap108 399998000000000000 _ _ jointGap108_q2 f seed (by change 5467784≤f.WF; omega) (by change f.WF≤5468005; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5468448 : f.WF≤5468448
            ·
              by_cases h5468226 : f.WF≤5468226
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap109 199999000000000000 _ _ jointGap109_q1 f seed (by change 5468006≤f.WF; omega) (by change f.WF≤5468226; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap109 399998000000000000 _ _ jointGap109_q2 f seed (by change 5468006≤f.WF; omega) (by change f.WF≤5468226; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap110 199999000000000000 _ _ jointGap110_q1 f seed (by change 5468227≤f.WF; omega) (by change f.WF≤5468448; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap110 399998000000000000 _ _ jointGap110_q2 f seed (by change 5468227≤f.WF; omega) (by change f.WF≤5468448; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5468670 : f.WF≤5468670
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap111 199999000000000000 _ _ jointGap111_q1 f seed (by change 5468449≤f.WF; omega) (by change f.WF≤5468670; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap111 399998000000000000 _ _ jointGap111_q2 f seed (by change 5468449≤f.WF; omega) (by change f.WF≤5468670; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap112 199999000000000000 _ _ jointGap112_q1 f seed (by change 5468671≤f.WF; omega) (by change f.WF≤5468892; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap112 399998000000000000 _ _ jointGap112_q2 f seed (by change 5468671≤f.WF; omega) (by change f.WF≤5468892; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5469446 : f.WF≤5469446
          ·
            by_cases h5469224 : f.WF≤5469224
            ·
              by_cases h5469113 : f.WF≤5469113
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap113 199999000000000000 _ _ jointGap113_q1 f seed (by change 5468893≤f.WF; omega) (by change f.WF≤5469113; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap113 399998000000000000 _ _ jointGap113_q2 f seed (by change 5468893≤f.WF; omega) (by change f.WF≤5469113; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap114 199999000000000000 _ _ jointGap114_q1 f seed (by change 5469114≤f.WF; omega) (by change f.WF≤5469224; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap114 399998000000000000 _ _ jointGap114_q2 f seed (by change 5469114≤f.WF; omega) (by change f.WF≤5469224; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5469335 : f.WF≤5469335
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap115 199999000000000000 _ _ jointGap115_q1 f seed (by change 5469225≤f.WF; omega) (by change f.WF≤5469335; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap115 399998000000000000 _ _ jointGap115_q2 f seed (by change 5469225≤f.WF; omega) (by change f.WF≤5469335; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap116 199999000000000000 _ _ jointGap116_q1 f seed (by change 5469336≤f.WF; omega) (by change f.WF≤5469446; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap116 399998000000000000 _ _ jointGap116_q2 f seed (by change 5469336≤f.WF; omega) (by change f.WF≤5469446; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5469668 : f.WF≤5469668
            ·
              by_cases h5469557 : f.WF≤5469557
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap117 199999000000000000 _ _ jointGap117_q1 f seed (by change 5469447≤f.WF; omega) (by change f.WF≤5469557; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap117 399998000000000000 _ _ jointGap117_q2 f seed (by change 5469447≤f.WF; omega) (by change f.WF≤5469557; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap118 199999000000000000 _ _ jointGap118_q1 f seed (by change 5469558≤f.WF; omega) (by change f.WF≤5469668; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap118 399998000000000000 _ _ jointGap118_q2 f seed (by change 5469558≤f.WF; omega) (by change f.WF≤5469668; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5469779 : f.WF≤5469779
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap119 199999000000000000 _ _ jointGap119_q1 f seed (by change 5469669≤f.WF; omega) (by change f.WF≤5469779; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap119 399998000000000000 _ _ jointGap119_q2 f seed (by change 5469669≤f.WF; omega) (by change f.WF≤5469779; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                by_cases h5469890 : f.WF≤5469890
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap120 199999000000000000 _ _ jointGap120_q1 f seed (by change 5469780≤f.WF; omega) (by change f.WF≤5469890; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap120 399998000000000000 _ _ jointGap120_q2 f seed (by change 5469780≤f.WF; omega) (by change f.WF≤5469890; omega) ncap S P Az deg onF many agree bad forced gap
                ·
                  rcases hq with rfl|rfl
                  · exact labels_of_ticket (Or.inl rfl) jointGap121 199999000000000000 _ _ jointGap121_q1 f seed (by change 5469891≤f.WF; omega) (by change f.WF≤5470000; omega) ncap S P Az deg onF many agree bad forced gap
                  · exact labels_of_ticket (Or.inr rfl) jointGap121 399998000000000000 _ _ jointGap121_q2 f seed (by change 5469891≤f.WF; omega) (by change f.WF≤5470000; omega) ncap S P Az deg onF many agree bad forced gap
  · simp only [jointGapCut6416,if_neg small,Nat.cast_ofNat] at gap
    by_cases h5521824 : f.WF≤5521824
    ·
      by_cases h5506120 : f.WF≤5506120
      ·
        by_cases h5491987 : f.WF≤5491987
        ·
          by_cases h5479423 : f.WF≤5479423
          ·
            by_cases h5473141 : f.WF≤5473141
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap122 199999000000000000 _ _ jointGap122_q1 f seed (by change 5470001≤f.WF; omega) (by change f.WF≤5473141; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap122 399998000000000000 _ _ jointGap122_q2 f seed (by change 5470001≤f.WF; omega) (by change f.WF≤5473141; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5476282 : f.WF≤5476282
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap123 199999000000000000 _ _ jointGap123_q1 f seed (by change 5473142≤f.WF; omega) (by change f.WF≤5476282; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap123 399998000000000000 _ _ jointGap123_q2 f seed (by change 5473142≤f.WF; omega) (by change f.WF≤5476282; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap124 199999000000000000 _ _ jointGap124_q1 f seed (by change 5476283≤f.WF; omega) (by change f.WF≤5479423; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap124 399998000000000000 _ _ jointGap124_q2 f seed (by change 5476283≤f.WF; omega) (by change f.WF≤5479423; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5485705 : f.WF≤5485705
            ·
              by_cases h5482564 : f.WF≤5482564
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap125 199999000000000000 _ _ jointGap125_q1 f seed (by change 5479424≤f.WF; omega) (by change f.WF≤5482564; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap125 399998000000000000 _ _ jointGap125_q2 f seed (by change 5479424≤f.WF; omega) (by change f.WF≤5482564; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap126 199999000000000000 _ _ jointGap126_q1 f seed (by change 5482565≤f.WF; omega) (by change f.WF≤5485705; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap126 399998000000000000 _ _ jointGap126_q2 f seed (by change 5482565≤f.WF; omega) (by change f.WF≤5485705; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5488846 : f.WF≤5488846
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap127 199999000000000000 _ _ jointGap127_q1 f seed (by change 5485706≤f.WF; omega) (by change f.WF≤5488846; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap127 399998000000000000 _ _ jointGap127_q2 f seed (by change 5485706≤f.WF; omega) (by change f.WF≤5488846; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap128 199999000000000000 _ _ jointGap128_q1 f seed (by change 5488847≤f.WF; omega) (by change f.WF≤5491987; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap128 399998000000000000 _ _ jointGap128_q2 f seed (by change 5488847≤f.WF; omega) (by change f.WF≤5491987; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5499839 : f.WF≤5499839
          ·
            by_cases h5495127 : f.WF≤5495127
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap129 199999000000000000 _ _ jointGap129_q1 f seed (by change 5491988≤f.WF; omega) (by change f.WF≤5495127; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap129 399998000000000000 _ _ jointGap129_q2 f seed (by change 5491988≤f.WF; omega) (by change f.WF≤5495127; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5498268 : f.WF≤5498268
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap130 199999000000000000 _ _ jointGap130_q1 f seed (by change 5495128≤f.WF; omega) (by change f.WF≤5498268; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap130 399998000000000000 _ _ jointGap130_q2 f seed (by change 5495128≤f.WF; omega) (by change f.WF≤5498268; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap131 199999000000000000 _ _ jointGap131_q1 f seed (by change 5498269≤f.WF; omega) (by change f.WF≤5499839; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap131 399998000000000000 _ _ jointGap131_q2 f seed (by change 5498269≤f.WF; omega) (by change f.WF≤5499839; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5502980 : f.WF≤5502980
            ·
              by_cases h5501409 : f.WF≤5501409
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap132 199999000000000000 _ _ jointGap132_q1 f seed (by change 5499840≤f.WF; omega) (by change f.WF≤5501409; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap132 399998000000000000 _ _ jointGap132_q2 f seed (by change 5499840≤f.WF; omega) (by change f.WF≤5501409; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap133 199999000000000000 _ _ jointGap133_q1 f seed (by change 5501410≤f.WF; omega) (by change f.WF≤5502980; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap133 399998000000000000 _ _ jointGap133_q2 f seed (by change 5501410≤f.WF; omega) (by change f.WF≤5502980; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5504550 : f.WF≤5504550
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap134 199999000000000000 _ _ jointGap134_q1 f seed (by change 5502981≤f.WF; omega) (by change f.WF≤5504550; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap134 399998000000000000 _ _ jointGap134_q2 f seed (by change 5502981≤f.WF; omega) (by change f.WF≤5504550; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap135 199999000000000000 _ _ jointGap135_q1 f seed (by change 5504551≤f.WF; omega) (by change f.WF≤5506120; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap135 399998000000000000 _ _ jointGap135_q2 f seed (by change 5504551≤f.WF; omega) (by change f.WF≤5506120; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5515543 : f.WF≤5515543
        ·
          by_cases h5510831 : f.WF≤5510831
          ·
            by_cases h5507690 : f.WF≤5507690
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap136 199999000000000000 _ _ jointGap136_q1 f seed (by change 5506121≤f.WF; omega) (by change f.WF≤5507690; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap136 399998000000000000 _ _ jointGap136_q2 f seed (by change 5506121≤f.WF; omega) (by change f.WF≤5507690; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5509261 : f.WF≤5509261
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap137 199999000000000000 _ _ jointGap137_q1 f seed (by change 5507691≤f.WF; omega) (by change f.WF≤5509261; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap137 399998000000000000 _ _ jointGap137_q2 f seed (by change 5507691≤f.WF; omega) (by change f.WF≤5509261; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap138 199999000000000000 _ _ jointGap138_q1 f seed (by change 5509262≤f.WF; omega) (by change f.WF≤5510831; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap138 399998000000000000 _ _ jointGap138_q2 f seed (by change 5509262≤f.WF; omega) (by change f.WF≤5510831; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5513972 : f.WF≤5513972
            ·
              by_cases h5512402 : f.WF≤5512402
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap139 199999000000000000 _ _ jointGap139_q1 f seed (by change 5510832≤f.WF; omega) (by change f.WF≤5512402; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap139 399998000000000000 _ _ jointGap139_q2 f seed (by change 5510832≤f.WF; omega) (by change f.WF≤5512402; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap140 199999000000000000 _ _ jointGap140_q1 f seed (by change 5512403≤f.WF; omega) (by change f.WF≤5513972; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap140 399998000000000000 _ _ jointGap140_q2 f seed (by change 5512403≤f.WF; omega) (by change f.WF≤5513972; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5514758 : f.WF≤5514758
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap141 199999000000000000 _ _ jointGap141_q1 f seed (by change 5513973≤f.WF; omega) (by change f.WF≤5514758; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap141 399998000000000000 _ _ jointGap141_q2 f seed (by change 5513973≤f.WF; omega) (by change f.WF≤5514758; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap142 199999000000000000 _ _ jointGap142_q1 f seed (by change 5514759≤f.WF; omega) (by change f.WF≤5515543; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap142 399998000000000000 _ _ jointGap142_q2 f seed (by change 5514759≤f.WF; omega) (by change f.WF≤5515543; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5518683 : f.WF≤5518683
          ·
            by_cases h5517113 : f.WF≤5517113
            ·
              by_cases h5516328 : f.WF≤5516328
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap143 199999000000000000 _ _ jointGap143_q1 f seed (by change 5515544≤f.WF; omega) (by change f.WF≤5516328; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap143 399998000000000000 _ _ jointGap143_q2 f seed (by change 5515544≤f.WF; omega) (by change f.WF≤5516328; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap144 199999000000000000 _ _ jointGap144_q1 f seed (by change 5516329≤f.WF; omega) (by change f.WF≤5517113; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap144 399998000000000000 _ _ jointGap144_q2 f seed (by change 5516329≤f.WF; omega) (by change f.WF≤5517113; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5517898 : f.WF≤5517898
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap145 199999000000000000 _ _ jointGap145_q1 f seed (by change 5517114≤f.WF; omega) (by change f.WF≤5517898; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap145 399998000000000000 _ _ jointGap145_q2 f seed (by change 5517114≤f.WF; omega) (by change f.WF≤5517898; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap146 199999000000000000 _ _ jointGap146_q1 f seed (by change 5517899≤f.WF; omega) (by change f.WF≤5518683; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap146 399998000000000000 _ _ jointGap146_q2 f seed (by change 5517899≤f.WF; omega) (by change f.WF≤5518683; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5520253 : f.WF≤5520253
            ·
              by_cases h5519468 : f.WF≤5519468
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap147 199999000000000000 _ _ jointGap147_q1 f seed (by change 5518684≤f.WF; omega) (by change f.WF≤5519468; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap147 399998000000000000 _ _ jointGap147_q2 f seed (by change 5518684≤f.WF; omega) (by change f.WF≤5519468; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap148 199999000000000000 _ _ jointGap148_q1 f seed (by change 5519469≤f.WF; omega) (by change f.WF≤5520253; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap148 399998000000000000 _ _ jointGap148_q2 f seed (by change 5519469≤f.WF; omega) (by change f.WF≤5520253; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5521039 : f.WF≤5521039
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap149 199999000000000000 _ _ jointGap149_q1 f seed (by change 5520254≤f.WF; omega) (by change f.WF≤5521039; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap149 399998000000000000 _ _ jointGap149_q2 f seed (by change 5520254≤f.WF; omega) (by change f.WF≤5521039; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap150 199999000000000000 _ _ jointGap150_q1 f seed (by change 5521040≤f.WF; omega) (by change f.WF≤5521824; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap150 399998000000000000 _ _ jointGap150_q2 f seed (by change 5521040≤f.WF; omega) (by change f.WF≤5521824; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases h5527321 : f.WF≤5527321
      ·
        by_cases h5524573 : f.WF≤5524573
        ·
          by_cases h5523002 : f.WF≤5523002
          ·
            by_cases h5522217 : f.WF≤5522217
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap151 199999000000000000 _ _ jointGap151_q1 f seed (by change 5521825≤f.WF; omega) (by change f.WF≤5522217; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap151 399998000000000000 _ _ jointGap151_q2 f seed (by change 5521825≤f.WF; omega) (by change f.WF≤5522217; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5522609 : f.WF≤5522609
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap152 199999000000000000 _ _ jointGap152_q1 f seed (by change 5522218≤f.WF; omega) (by change f.WF≤5522609; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap152 399998000000000000 _ _ jointGap152_q2 f seed (by change 5522218≤f.WF; omega) (by change f.WF≤5522609; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap153 199999000000000000 _ _ jointGap153_q1 f seed (by change 5522610≤f.WF; omega) (by change f.WF≤5523002; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap153 399998000000000000 _ _ jointGap153_q2 f seed (by change 5522610≤f.WF; omega) (by change f.WF≤5523002; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5523787 : f.WF≤5523787
            ·
              by_cases h5523394 : f.WF≤5523394
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap154 199999000000000000 _ _ jointGap154_q1 f seed (by change 5523003≤f.WF; omega) (by change f.WF≤5523394; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap154 399998000000000000 _ _ jointGap154_q2 f seed (by change 5523003≤f.WF; omega) (by change f.WF≤5523394; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap155 199999000000000000 _ _ jointGap155_q1 f seed (by change 5523395≤f.WF; omega) (by change f.WF≤5523787; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap155 399998000000000000 _ _ jointGap155_q2 f seed (by change 5523395≤f.WF; omega) (by change f.WF≤5523787; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5524180 : f.WF≤5524180
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap156 199999000000000000 _ _ jointGap156_q1 f seed (by change 5523788≤f.WF; omega) (by change f.WF≤5524180; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap156 399998000000000000 _ _ jointGap156_q2 f seed (by change 5523788≤f.WF; omega) (by change f.WF≤5524180; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap157 199999000000000000 _ _ jointGap157_q1 f seed (by change 5524181≤f.WF; omega) (by change f.WF≤5524573; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap157 399998000000000000 _ _ jointGap157_q2 f seed (by change 5524181≤f.WF; omega) (by change f.WF≤5524573; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5525750 : f.WF≤5525750
          ·
            by_cases h5524965 : f.WF≤5524965
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap158 199999000000000000 _ _ jointGap158_q1 f seed (by change 5524574≤f.WF; omega) (by change f.WF≤5524965; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap158 399998000000000000 _ _ jointGap158_q2 f seed (by change 5524574≤f.WF; omega) (by change f.WF≤5524965; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5525358 : f.WF≤5525358
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap159 199999000000000000 _ _ jointGap159_q1 f seed (by change 5524966≤f.WF; omega) (by change f.WF≤5525358; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap159 399998000000000000 _ _ jointGap159_q2 f seed (by change 5524966≤f.WF; omega) (by change f.WF≤5525358; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap160 199999000000000000 _ _ jointGap160_q1 f seed (by change 5525359≤f.WF; omega) (by change f.WF≤5525750; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap160 399998000000000000 _ _ jointGap160_q2 f seed (by change 5525359≤f.WF; omega) (by change f.WF≤5525750; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5526535 : f.WF≤5526535
            ·
              by_cases h5526143 : f.WF≤5526143
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap161 199999000000000000 _ _ jointGap161_q1 f seed (by change 5525751≤f.WF; omega) (by change f.WF≤5526143; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap161 399998000000000000 _ _ jointGap161_q2 f seed (by change 5525751≤f.WF; omega) (by change f.WF≤5526143; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap162 199999000000000000 _ _ jointGap162_q1 f seed (by change 5526144≤f.WF; omega) (by change f.WF≤5526535; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap162 399998000000000000 _ _ jointGap162_q2 f seed (by change 5526144≤f.WF; omega) (by change f.WF≤5526535; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5526928 : f.WF≤5526928
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap163 199999000000000000 _ _ jointGap163_q1 f seed (by change 5526536≤f.WF; omega) (by change f.WF≤5526928; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap163 399998000000000000 _ _ jointGap163_q2 f seed (by change 5526536≤f.WF; omega) (by change f.WF≤5526928; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap164 199999000000000000 _ _ jointGap164_q1 f seed (by change 5526929≤f.WF; omega) (by change f.WF≤5527321; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap164 399998000000000000 _ _ jointGap164_q2 f seed (by change 5526929≤f.WF; omega) (by change f.WF≤5527321; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases h5535957 : f.WF≤5535957
        ·
          by_cases h5528891 : f.WF≤5528891
          ·
            by_cases h5527714 : f.WF≤5527714
            ·
              rcases hq with rfl|rfl
              · exact labels_of_ticket (Or.inl rfl) jointGap165 199999000000000000 _ _ jointGap165_q1 f seed (by change 5527322≤f.WF; omega) (by change f.WF≤5527714; omega) ncap S P Az deg onF many agree bad forced gap
              · exact labels_of_ticket (Or.inr rfl) jointGap165 399998000000000000 _ _ jointGap165_q2 f seed (by change 5527322≤f.WF; omega) (by change f.WF≤5527714; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5528106 : f.WF≤5528106
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap166 199999000000000000 _ _ jointGap166_q1 f seed (by change 5527715≤f.WF; omega) (by change f.WF≤5528106; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap166 399998000000000000 _ _ jointGap166_q2 f seed (by change 5527715≤f.WF; omega) (by change f.WF≤5528106; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap167 199999000000000000 _ _ jointGap167_q1 f seed (by change 5528107≤f.WF; omega) (by change f.WF≤5528891; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap167 399998000000000000 _ _ jointGap167_q2 f seed (by change 5528107≤f.WF; omega) (by change f.WF≤5528891; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5531246 : f.WF≤5531246
            ·
              by_cases h5529676 : f.WF≤5529676
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap168 199999000000000000 _ _ jointGap168_q1 f seed (by change 5528892≤f.WF; omega) (by change f.WF≤5529676; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap168 399998000000000000 _ _ jointGap168_q2 f seed (by change 5528892≤f.WF; omega) (by change f.WF≤5529676; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap169 199999000000000000 _ _ jointGap169_q1 f seed (by change 5529677≤f.WF; omega) (by change f.WF≤5531246; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap169 399998000000000000 _ _ jointGap169_q2 f seed (by change 5529677≤f.WF; omega) (by change f.WF≤5531246; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5532816 : f.WF≤5532816
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap170 199999000000000000 _ _ jointGap170_q1 f seed (by change 5531247≤f.WF; omega) (by change f.WF≤5532816; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap170 399998000000000000 _ _ jointGap170_q2 f seed (by change 5531247≤f.WF; omega) (by change f.WF≤5532816; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap171 199999000000000000 _ _ jointGap171_q1 f seed (by change 5532817≤f.WF; omega) (by change f.WF≤5535957; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap171 399998000000000000 _ _ jointGap171_q2 f seed (by change 5532817≤f.WF; omega) (by change f.WF≤5535957; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          by_cases h5551661 : f.WF≤5551661
          ·
            by_cases h5542239 : f.WF≤5542239
            ·
              by_cases h5539098 : f.WF≤5539098
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap172 199999000000000000 _ _ jointGap172_q1 f seed (by change 5535958≤f.WF; omega) (by change f.WF≤5539098; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap172 399998000000000000 _ _ jointGap172_q2 f seed (by change 5535958≤f.WF; omega) (by change f.WF≤5539098; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap173 199999000000000000 _ _ jointGap173_q1 f seed (by change 5539099≤f.WF; omega) (by change f.WF≤5542239; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap173 399998000000000000 _ _ jointGap173_q2 f seed (by change 5539099≤f.WF; omega) (by change f.WF≤5542239; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5545379 : f.WF≤5545379
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap174 199999000000000000 _ _ jointGap174_q1 f seed (by change 5542240≤f.WF; omega) (by change f.WF≤5545379; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap174 399998000000000000 _ _ jointGap174_q2 f seed (by change 5542240≤f.WF; omega) (by change f.WF≤5545379; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap175 199999000000000000 _ _ jointGap175_q1 f seed (by change 5545380≤f.WF; omega) (by change f.WF≤5551661; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap175 399998000000000000 _ _ jointGap175_q2 f seed (by change 5545380≤f.WF; omega) (by change f.WF≤5551661; omega) ncap S P Az deg onF many agree bad forced gap
          ·
            by_cases h5570505 : f.WF≤5570505
            ·
              by_cases h5557942 : f.WF≤5557942
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap176 199999000000000000 _ _ jointGap176_q1 f seed (by change 5551662≤f.WF; omega) (by change f.WF≤5557942; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap176 399998000000000000 _ _ jointGap176_q2 f seed (by change 5551662≤f.WF; omega) (by change f.WF≤5557942; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap177 199999000000000000 _ _ jointGap177_q1 f seed (by change 5557943≤f.WF; omega) (by change f.WF≤5570505; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap177 399998000000000000 _ _ jointGap177_q2 f seed (by change 5557943≤f.WF; omega) (by change f.WF≤5570505; omega) ncap S P Az deg onF many agree bad forced gap
            ·
              by_cases h5671010 : f.WF≤5671010
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap178 199999000000000000 _ _ jointGap178_q1 f seed (by change 5570506≤f.WF; omega) (by change f.WF≤5671010; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap178 399998000000000000 _ _ jointGap178_q2 f seed (by change 5570506≤f.WF; omega) (by change f.WF≤5671010; omega) ncap S P Az deg onF many agree bad forced gap
              ·
                rcases hq with rfl|rfl
                · exact labels_of_ticket (Or.inl rfl) jointGap179 199999000000000000 _ _ jointGap179_q1 f seed (by change 5671011≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
                · exact labels_of_ticket (Or.inr rfl) jointGap179 399998000000000000 _ _ jointGap179_q2 f seed (by change 5671011≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S P Az deg onF many agree bad forced gap
theorem jointSplitScalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5242874 ≤ f.WF) (high : f.WF ≤ 5872020)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 21142)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481627 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, (jointGapCut6416 f.WF:ℤ) ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases small : f.WF≤5470000
  · simp only [jointGapCut6416,if_pos small,Nat.cast_ofNat] at gap
    by_cases h5455805 : f.WF≤5455805
    ·
      by_cases h5409671 : f.WF≤5409671
      ·
        by_cases h5349340 : f.WF≤5349340
        ·
          by_cases h5299655 : f.WF≤5299655
          ·
            by_cases h5271264 : f.WF≤5271264
            ·
              by_cases h5257069 : f.WF≤5257069
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap54 _ _ jointGap54_q1 (by decide) f lift seed (by change 5242874≤f.WF; omega) (by change f.WF≤5257069; omega) ncap S Az deg onF many agree forced gap).trans jointGap54_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap55 _ _ jointGap55_q1 (by decide) f lift seed (by change 5257070≤f.WF; omega) (by change f.WF≤5271264; omega) ncap S Az deg onF many agree forced gap).trans jointGap55_deg
            ·
              by_cases h5285460 : f.WF≤5285460
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap56 _ _ jointGap56_q1 (by decide) f lift seed (by change 5271265≤f.WF; omega) (by change f.WF≤5285460; omega) ncap S Az deg onF many agree forced gap).trans jointGap56_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap57 _ _ jointGap57_q1 (by decide) f lift seed (by change 5285461≤f.WF; omega) (by change f.WF≤5299655; omega) ncap S Az deg onF many agree forced gap).trans jointGap57_deg
          ·
            by_cases h5328046 : f.WF≤5328046
            ·
              by_cases h5313851 : f.WF≤5313851
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap58 _ _ jointGap58_q1 (by decide) f lift seed (by change 5299656≤f.WF; omega) (by change f.WF≤5313851; omega) ncap S Az deg onF many agree forced gap).trans jointGap58_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap59 _ _ jointGap59_q1 (by decide) f lift seed (by change 5313852≤f.WF; omega) (by change f.WF≤5328046; omega) ncap S Az deg onF many agree forced gap).trans jointGap59_deg
            ·
              by_cases h5342242 : f.WF≤5342242
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap60 _ _ jointGap60_q1 (by decide) f lift seed (by change 5328047≤f.WF; omega) (by change f.WF≤5342242; omega) ncap S Az deg onF many agree forced gap).trans jointGap60_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap61 _ _ jointGap61_q1 (by decide) f lift seed (by change 5342243≤f.WF; omega) (by change f.WF≤5349340; omega) ncap S Az deg onF many agree forced gap).trans jointGap61_deg
        ·
          by_cases h5377731 : f.WF≤5377731
          ·
            by_cases h5363535 : f.WF≤5363535
            ·
              by_cases h5356437 : f.WF≤5356437
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap62 _ _ jointGap62_q1 (by decide) f lift seed (by change 5349341≤f.WF; omega) (by change f.WF≤5356437; omega) ncap S Az deg onF many agree forced gap).trans jointGap62_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap63 _ _ jointGap63_q1 (by decide) f lift seed (by change 5356438≤f.WF; omega) (by change f.WF≤5363535; omega) ncap S Az deg onF many agree forced gap).trans jointGap63_deg
            ·
              by_cases h5370633 : f.WF≤5370633
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap64 _ _ jointGap64_q1 (by decide) f lift seed (by change 5363536≤f.WF; omega) (by change f.WF≤5370633; omega) ncap S Az deg onF many agree forced gap).trans jointGap64_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap65 _ _ jointGap65_q1 (by decide) f lift seed (by change 5370634≤f.WF; omega) (by change f.WF≤5377731; omega) ncap S Az deg onF many agree forced gap).trans jointGap65_deg
          ·
            by_cases h5391926 : f.WF≤5391926
            ·
              by_cases h5384828 : f.WF≤5384828
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap66 _ _ jointGap66_q1 (by decide) f lift seed (by change 5377732≤f.WF; omega) (by change f.WF≤5384828; omega) ncap S Az deg onF many agree forced gap).trans jointGap66_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap67 _ _ jointGap67_q1 (by decide) f lift seed (by change 5384829≤f.WF; omega) (by change f.WF≤5391926; omega) ncap S Az deg onF many agree forced gap).trans jointGap67_deg
            ·
              by_cases h5399024 : f.WF≤5399024
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap68 _ _ jointGap68_q1 (by decide) f lift seed (by change 5391927≤f.WF; omega) (by change f.WF≤5399024; omega) ncap S Az deg onF many agree forced gap).trans jointGap68_deg
              ·
                by_cases h5406122 : f.WF≤5406122
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap69 _ _ jointGap69_q1 (by decide) f lift seed (by change 5399025≤f.WF; omega) (by change f.WF≤5406122; omega) ncap S Az deg onF many agree forced gap).trans jointGap69_deg
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap70 _ _ jointGap70_q1 (by decide) f lift seed (by change 5406123≤f.WF; omega) (by change f.WF≤5409671; omega) ncap S Az deg onF many agree forced gap).trans jointGap70_deg
      ·
        by_cases h5438062 : f.WF≤5438062
        ·
          by_cases h5423866 : f.WF≤5423866
          ·
            by_cases h5416768 : f.WF≤5416768
            ·
              by_cases h5413219 : f.WF≤5413219
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap71 _ _ jointGap71_q1 (by decide) f lift seed (by change 5409672≤f.WF; omega) (by change f.WF≤5413219; omega) ncap S Az deg onF many agree forced gap).trans jointGap71_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap72 _ _ jointGap72_q1 (by decide) f lift seed (by change 5413220≤f.WF; omega) (by change f.WF≤5416768; omega) ncap S Az deg onF many agree forced gap).trans jointGap72_deg
            ·
              by_cases h5420317 : f.WF≤5420317
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap73 _ _ jointGap73_q1 (by decide) f lift seed (by change 5416769≤f.WF; omega) (by change f.WF≤5420317; omega) ncap S Az deg onF many agree forced gap).trans jointGap73_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap74 _ _ jointGap74_q1 (by decide) f lift seed (by change 5420318≤f.WF; omega) (by change f.WF≤5423866; omega) ncap S Az deg onF many agree forced gap).trans jointGap74_deg
          ·
            by_cases h5430964 : f.WF≤5430964
            ·
              by_cases h5427415 : f.WF≤5427415
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap75 _ _ jointGap75_q1 (by decide) f lift seed (by change 5423867≤f.WF; omega) (by change f.WF≤5427415; omega) ncap S Az deg onF many agree forced gap).trans jointGap75_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap76 _ _ jointGap76_q1 (by decide) f lift seed (by change 5427416≤f.WF; omega) (by change f.WF≤5430964; omega) ncap S Az deg onF many agree forced gap).trans jointGap76_deg
            ·
              by_cases h5434513 : f.WF≤5434513
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap77 _ _ jointGap77_q1 (by decide) f lift seed (by change 5430965≤f.WF; omega) (by change f.WF≤5434513; omega) ncap S Az deg onF many agree forced gap).trans jointGap77_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap78 _ _ jointGap78_q1 (by decide) f lift seed (by change 5434514≤f.WF; omega) (by change f.WF≤5438062; omega) ncap S Az deg onF many agree forced gap).trans jointGap78_deg
        ·
          by_cases h5446934 : f.WF≤5446934
          ·
            by_cases h5443385 : f.WF≤5443385
            ·
              by_cases h5441610 : f.WF≤5441610
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap79 _ _ jointGap79_q1 (by decide) f lift seed (by change 5438063≤f.WF; omega) (by change f.WF≤5441610; omega) ncap S Az deg onF many agree forced gap).trans jointGap79_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap80 _ _ jointGap80_q1 (by decide) f lift seed (by change 5441611≤f.WF; omega) (by change f.WF≤5443385; omega) ncap S Az deg onF many agree forced gap).trans jointGap80_deg
            ·
              by_cases h5445159 : f.WF≤5445159
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap81 _ _ jointGap81_q1 (by decide) f lift seed (by change 5443386≤f.WF; omega) (by change f.WF≤5445159; omega) ncap S Az deg onF many agree forced gap).trans jointGap81_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap82 _ _ jointGap82_q1 (by decide) f lift seed (by change 5445160≤f.WF; omega) (by change f.WF≤5446934; omega) ncap S Az deg onF many agree forced gap).trans jointGap82_deg
          ·
            by_cases h5450483 : f.WF≤5450483
            ·
              by_cases h5448708 : f.WF≤5448708
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap83 _ _ jointGap83_q1 (by decide) f lift seed (by change 5446935≤f.WF; omega) (by change f.WF≤5448708; omega) ncap S Az deg onF many agree forced gap).trans jointGap83_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap84 _ _ jointGap84_q1 (by decide) f lift seed (by change 5448709≤f.WF; omega) (by change f.WF≤5450483; omega) ncap S Az deg onF many agree forced gap).trans jointGap84_deg
            ·
              by_cases h5452257 : f.WF≤5452257
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap85 _ _ jointGap85_q1 (by decide) f lift seed (by change 5450484≤f.WF; omega) (by change f.WF≤5452257; omega) ncap S Az deg onF many agree forced gap).trans jointGap85_deg
              ·
                by_cases h5454031 : f.WF≤5454031
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap86 _ _ jointGap86_q1 (by decide) f lift seed (by change 5452258≤f.WF; omega) (by change f.WF≤5454031; omega) ncap S Az deg onF many agree forced gap).trans jointGap86_deg
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap87 _ _ jointGap87_q1 (by decide) f lift seed (by change 5454032≤f.WF; omega) (by change f.WF≤5455805; omega) ncap S Az deg onF many agree forced gap).trans jointGap87_deg
    ·
      by_cases h5466896 : f.WF≤5466896
      ·
        by_cases h5462903 : f.WF≤5462903
        ·
          by_cases h5459354 : f.WF≤5459354
          ·
            by_cases h5457580 : f.WF≤5457580
            ·
              by_cases h5456693 : f.WF≤5456693
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap88 _ _ jointGap88_q1 (by decide) f lift seed (by change 5455806≤f.WF; omega) (by change f.WF≤5456693; omega) ncap S Az deg onF many agree forced gap).trans jointGap88_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap89 _ _ jointGap89_q1 (by decide) f lift seed (by change 5456694≤f.WF; omega) (by change f.WF≤5457580; omega) ncap S Az deg onF many agree forced gap).trans jointGap89_deg
            ·
              by_cases h5458467 : f.WF≤5458467
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap90 _ _ jointGap90_q1 (by decide) f lift seed (by change 5457581≤f.WF; omega) (by change f.WF≤5458467; omega) ncap S Az deg onF many agree forced gap).trans jointGap90_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap91 _ _ jointGap91_q1 (by decide) f lift seed (by change 5458468≤f.WF; omega) (by change f.WF≤5459354; omega) ncap S Az deg onF many agree forced gap).trans jointGap91_deg
          ·
            by_cases h5461129 : f.WF≤5461129
            ·
              by_cases h5460242 : f.WF≤5460242
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap92 _ _ jointGap92_q1 (by decide) f lift seed (by change 5459355≤f.WF; omega) (by change f.WF≤5460242; omega) ncap S Az deg onF many agree forced gap).trans jointGap92_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap93 _ _ jointGap93_q1 (by decide) f lift seed (by change 5460243≤f.WF; omega) (by change f.WF≤5461129; omega) ncap S Az deg onF many agree forced gap).trans jointGap93_deg
            ·
              by_cases h5462016 : f.WF≤5462016
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap94 _ _ jointGap94_q1 (by decide) f lift seed (by change 5461130≤f.WF; omega) (by change f.WF≤5462016; omega) ncap S Az deg onF many agree forced gap).trans jointGap94_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap95 _ _ jointGap95_q1 (by decide) f lift seed (by change 5462017≤f.WF; omega) (by change f.WF≤5462903; omega) ncap S Az deg onF many agree forced gap).trans jointGap95_deg
        ·
          by_cases h5464678 : f.WF≤5464678
          ·
            by_cases h5463791 : f.WF≤5463791
            ·
              by_cases h5463347 : f.WF≤5463347
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap96 _ _ jointGap96_q1 (by decide) f lift seed (by change 5462904≤f.WF; omega) (by change f.WF≤5463347; omega) ncap S Az deg onF many agree forced gap).trans jointGap96_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap97 _ _ jointGap97_q1 (by decide) f lift seed (by change 5463348≤f.WF; omega) (by change f.WF≤5463791; omega) ncap S Az deg onF many agree forced gap).trans jointGap97_deg
            ·
              by_cases h5464235 : f.WF≤5464235
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap98 _ _ jointGap98_q1 (by decide) f lift seed (by change 5463792≤f.WF; omega) (by change f.WF≤5464235; omega) ncap S Az deg onF many agree forced gap).trans jointGap98_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap99 _ _ jointGap99_q1 (by decide) f lift seed (by change 5464236≤f.WF; omega) (by change f.WF≤5464678; omega) ncap S Az deg onF many agree forced gap).trans jointGap99_deg
          ·
            by_cases h5465565 : f.WF≤5465565
            ·
              by_cases h5465122 : f.WF≤5465122
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap100 _ _ jointGap100_q1 (by decide) f lift seed (by change 5464679≤f.WF; omega) (by change f.WF≤5465122; omega) ncap S Az deg onF many agree forced gap).trans jointGap100_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap101 _ _ jointGap101_q1 (by decide) f lift seed (by change 5465123≤f.WF; omega) (by change f.WF≤5465565; omega) ncap S Az deg onF many agree forced gap).trans jointGap101_deg
            ·
              by_cases h5466009 : f.WF≤5466009
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap102 _ _ jointGap102_q1 (by decide) f lift seed (by change 5465566≤f.WF; omega) (by change f.WF≤5466009; omega) ncap S Az deg onF many agree forced gap).trans jointGap102_deg
              ·
                by_cases h5466452 : f.WF≤5466452
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap103 _ _ jointGap103_q1 (by decide) f lift seed (by change 5466010≤f.WF; omega) (by change f.WF≤5466452; omega) ncap S Az deg onF many agree forced gap).trans jointGap103_deg
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap104 _ _ jointGap104_q1 (by decide) f lift seed (by change 5466453≤f.WF; omega) (by change f.WF≤5466896; omega) ncap S Az deg onF many agree forced gap).trans jointGap104_deg
      ·
        by_cases h5468892 : f.WF≤5468892
        ·
          by_cases h5468005 : f.WF≤5468005
          ·
            by_cases h5467561 : f.WF≤5467561
            ·
              by_cases h5467339 : f.WF≤5467339
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap105 _ _ jointGap105_q1 (by decide) f lift seed (by change 5466897≤f.WF; omega) (by change f.WF≤5467339; omega) ncap S Az deg onF many agree forced gap).trans jointGap105_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap106 _ _ jointGap106_q1 (by decide) f lift seed (by change 5467340≤f.WF; omega) (by change f.WF≤5467561; omega) ncap S Az deg onF many agree forced gap).trans jointGap106_deg
            ·
              by_cases h5467783 : f.WF≤5467783
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap107 _ _ jointGap107_q1 (by decide) f lift seed (by change 5467562≤f.WF; omega) (by change f.WF≤5467783; omega) ncap S Az deg onF many agree forced gap).trans jointGap107_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap108 _ _ jointGap108_q1 (by decide) f lift seed (by change 5467784≤f.WF; omega) (by change f.WF≤5468005; omega) ncap S Az deg onF many agree forced gap).trans jointGap108_deg
          ·
            by_cases h5468448 : f.WF≤5468448
            ·
              by_cases h5468226 : f.WF≤5468226
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap109 _ _ jointGap109_q1 (by decide) f lift seed (by change 5468006≤f.WF; omega) (by change f.WF≤5468226; omega) ncap S Az deg onF many agree forced gap).trans jointGap109_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap110 _ _ jointGap110_q1 (by decide) f lift seed (by change 5468227≤f.WF; omega) (by change f.WF≤5468448; omega) ncap S Az deg onF many agree forced gap).trans jointGap110_deg
            ·
              by_cases h5468670 : f.WF≤5468670
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap111 _ _ jointGap111_q1 (by decide) f lift seed (by change 5468449≤f.WF; omega) (by change f.WF≤5468670; omega) ncap S Az deg onF many agree forced gap).trans jointGap111_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap112 _ _ jointGap112_q1 (by decide) f lift seed (by change 5468671≤f.WF; omega) (by change f.WF≤5468892; omega) ncap S Az deg onF many agree forced gap).trans jointGap112_deg
        ·
          by_cases h5469446 : f.WF≤5469446
          ·
            by_cases h5469224 : f.WF≤5469224
            ·
              by_cases h5469113 : f.WF≤5469113
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap113 _ _ jointGap113_q1 (by decide) f lift seed (by change 5468893≤f.WF; omega) (by change f.WF≤5469113; omega) ncap S Az deg onF many agree forced gap).trans jointGap113_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap114 _ _ jointGap114_q1 (by decide) f lift seed (by change 5469114≤f.WF; omega) (by change f.WF≤5469224; omega) ncap S Az deg onF many agree forced gap).trans jointGap114_deg
            ·
              by_cases h5469335 : f.WF≤5469335
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap115 _ _ jointGap115_q1 (by decide) f lift seed (by change 5469225≤f.WF; omega) (by change f.WF≤5469335; omega) ncap S Az deg onF many agree forced gap).trans jointGap115_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap116 _ _ jointGap116_q1 (by decide) f lift seed (by change 5469336≤f.WF; omega) (by change f.WF≤5469446; omega) ncap S Az deg onF many agree forced gap).trans jointGap116_deg
          ·
            by_cases h5469668 : f.WF≤5469668
            ·
              by_cases h5469557 : f.WF≤5469557
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap117 _ _ jointGap117_q1 (by decide) f lift seed (by change 5469447≤f.WF; omega) (by change f.WF≤5469557; omega) ncap S Az deg onF many agree forced gap).trans jointGap117_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap118 _ _ jointGap118_q1 (by decide) f lift seed (by change 5469558≤f.WF; omega) (by change f.WF≤5469668; omega) ncap S Az deg onF many agree forced gap).trans jointGap118_deg
            ·
              by_cases h5469779 : f.WF≤5469779
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap119 _ _ jointGap119_q1 (by decide) f lift seed (by change 5469669≤f.WF; omega) (by change f.WF≤5469779; omega) ncap S Az deg onF many agree forced gap).trans jointGap119_deg
              ·
                by_cases h5469890 : f.WF≤5469890
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap120 _ _ jointGap120_q1 (by decide) f lift seed (by change 5469780≤f.WF; omega) (by change f.WF≤5469890; omega) ncap S Az deg onF many agree forced gap).trans jointGap120_deg
                ·
                  exact (B6412ExactScalar.scalar_of_ticket jointGap121 _ _ jointGap121_q1 (by decide) f lift seed (by change 5469891≤f.WF; omega) (by change f.WF≤5470000; omega) ncap S Az deg onF many agree forced gap).trans jointGap121_deg
  · simp only [jointGapCut6416,if_neg small,Nat.cast_ofNat] at gap
    by_cases h5521824 : f.WF≤5521824
    ·
      by_cases h5506120 : f.WF≤5506120
      ·
        by_cases h5491987 : f.WF≤5491987
        ·
          by_cases h5479423 : f.WF≤5479423
          ·
            by_cases h5473141 : f.WF≤5473141
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap122 _ _ jointGap122_q1 (by decide) f lift seed (by change 5470001≤f.WF; omega) (by change f.WF≤5473141; omega) ncap S Az deg onF many agree forced gap).trans jointGap122_deg
            ·
              by_cases h5476282 : f.WF≤5476282
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap123 _ _ jointGap123_q1 (by decide) f lift seed (by change 5473142≤f.WF; omega) (by change f.WF≤5476282; omega) ncap S Az deg onF many agree forced gap).trans jointGap123_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap124 _ _ jointGap124_q1 (by decide) f lift seed (by change 5476283≤f.WF; omega) (by change f.WF≤5479423; omega) ncap S Az deg onF many agree forced gap).trans jointGap124_deg
          ·
            by_cases h5485705 : f.WF≤5485705
            ·
              by_cases h5482564 : f.WF≤5482564
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap125 _ _ jointGap125_q1 (by decide) f lift seed (by change 5479424≤f.WF; omega) (by change f.WF≤5482564; omega) ncap S Az deg onF many agree forced gap).trans jointGap125_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap126 _ _ jointGap126_q1 (by decide) f lift seed (by change 5482565≤f.WF; omega) (by change f.WF≤5485705; omega) ncap S Az deg onF many agree forced gap).trans jointGap126_deg
            ·
              by_cases h5488846 : f.WF≤5488846
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap127 _ _ jointGap127_q1 (by decide) f lift seed (by change 5485706≤f.WF; omega) (by change f.WF≤5488846; omega) ncap S Az deg onF many agree forced gap).trans jointGap127_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap128 _ _ jointGap128_q1 (by decide) f lift seed (by change 5488847≤f.WF; omega) (by change f.WF≤5491987; omega) ncap S Az deg onF many agree forced gap).trans jointGap128_deg
        ·
          by_cases h5499839 : f.WF≤5499839
          ·
            by_cases h5495127 : f.WF≤5495127
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap129 _ _ jointGap129_q1 (by decide) f lift seed (by change 5491988≤f.WF; omega) (by change f.WF≤5495127; omega) ncap S Az deg onF many agree forced gap).trans jointGap129_deg
            ·
              by_cases h5498268 : f.WF≤5498268
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap130 _ _ jointGap130_q1 (by decide) f lift seed (by change 5495128≤f.WF; omega) (by change f.WF≤5498268; omega) ncap S Az deg onF many agree forced gap).trans jointGap130_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap131 _ _ jointGap131_q1 (by decide) f lift seed (by change 5498269≤f.WF; omega) (by change f.WF≤5499839; omega) ncap S Az deg onF many agree forced gap).trans jointGap131_deg
          ·
            by_cases h5502980 : f.WF≤5502980
            ·
              by_cases h5501409 : f.WF≤5501409
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap132 _ _ jointGap132_q1 (by decide) f lift seed (by change 5499840≤f.WF; omega) (by change f.WF≤5501409; omega) ncap S Az deg onF many agree forced gap).trans jointGap132_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap133 _ _ jointGap133_q1 (by decide) f lift seed (by change 5501410≤f.WF; omega) (by change f.WF≤5502980; omega) ncap S Az deg onF many agree forced gap).trans jointGap133_deg
            ·
              by_cases h5504550 : f.WF≤5504550
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap134 _ _ jointGap134_q1 (by decide) f lift seed (by change 5502981≤f.WF; omega) (by change f.WF≤5504550; omega) ncap S Az deg onF many agree forced gap).trans jointGap134_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap135 _ _ jointGap135_q1 (by decide) f lift seed (by change 5504551≤f.WF; omega) (by change f.WF≤5506120; omega) ncap S Az deg onF many agree forced gap).trans jointGap135_deg
      ·
        by_cases h5515543 : f.WF≤5515543
        ·
          by_cases h5510831 : f.WF≤5510831
          ·
            by_cases h5507690 : f.WF≤5507690
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap136 _ _ jointGap136_q1 (by decide) f lift seed (by change 5506121≤f.WF; omega) (by change f.WF≤5507690; omega) ncap S Az deg onF many agree forced gap).trans jointGap136_deg
            ·
              by_cases h5509261 : f.WF≤5509261
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap137 _ _ jointGap137_q1 (by decide) f lift seed (by change 5507691≤f.WF; omega) (by change f.WF≤5509261; omega) ncap S Az deg onF many agree forced gap).trans jointGap137_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap138 _ _ jointGap138_q1 (by decide) f lift seed (by change 5509262≤f.WF; omega) (by change f.WF≤5510831; omega) ncap S Az deg onF many agree forced gap).trans jointGap138_deg
          ·
            by_cases h5513972 : f.WF≤5513972
            ·
              by_cases h5512402 : f.WF≤5512402
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap139 _ _ jointGap139_q1 (by decide) f lift seed (by change 5510832≤f.WF; omega) (by change f.WF≤5512402; omega) ncap S Az deg onF many agree forced gap).trans jointGap139_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap140 _ _ jointGap140_q1 (by decide) f lift seed (by change 5512403≤f.WF; omega) (by change f.WF≤5513972; omega) ncap S Az deg onF many agree forced gap).trans jointGap140_deg
            ·
              by_cases h5514758 : f.WF≤5514758
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap141 _ _ jointGap141_q1 (by decide) f lift seed (by change 5513973≤f.WF; omega) (by change f.WF≤5514758; omega) ncap S Az deg onF many agree forced gap).trans jointGap141_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap142 _ _ jointGap142_q1 (by decide) f lift seed (by change 5514759≤f.WF; omega) (by change f.WF≤5515543; omega) ncap S Az deg onF many agree forced gap).trans jointGap142_deg
        ·
          by_cases h5518683 : f.WF≤5518683
          ·
            by_cases h5517113 : f.WF≤5517113
            ·
              by_cases h5516328 : f.WF≤5516328
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap143 _ _ jointGap143_q1 (by decide) f lift seed (by change 5515544≤f.WF; omega) (by change f.WF≤5516328; omega) ncap S Az deg onF many agree forced gap).trans jointGap143_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap144 _ _ jointGap144_q1 (by decide) f lift seed (by change 5516329≤f.WF; omega) (by change f.WF≤5517113; omega) ncap S Az deg onF many agree forced gap).trans jointGap144_deg
            ·
              by_cases h5517898 : f.WF≤5517898
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap145 _ _ jointGap145_q1 (by decide) f lift seed (by change 5517114≤f.WF; omega) (by change f.WF≤5517898; omega) ncap S Az deg onF many agree forced gap).trans jointGap145_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap146 _ _ jointGap146_q1 (by decide) f lift seed (by change 5517899≤f.WF; omega) (by change f.WF≤5518683; omega) ncap S Az deg onF many agree forced gap).trans jointGap146_deg
          ·
            by_cases h5520253 : f.WF≤5520253
            ·
              by_cases h5519468 : f.WF≤5519468
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap147 _ _ jointGap147_q1 (by decide) f lift seed (by change 5518684≤f.WF; omega) (by change f.WF≤5519468; omega) ncap S Az deg onF many agree forced gap).trans jointGap147_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap148 _ _ jointGap148_q1 (by decide) f lift seed (by change 5519469≤f.WF; omega) (by change f.WF≤5520253; omega) ncap S Az deg onF many agree forced gap).trans jointGap148_deg
            ·
              by_cases h5521039 : f.WF≤5521039
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap149 _ _ jointGap149_q1 (by decide) f lift seed (by change 5520254≤f.WF; omega) (by change f.WF≤5521039; omega) ncap S Az deg onF many agree forced gap).trans jointGap149_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap150 _ _ jointGap150_q1 (by decide) f lift seed (by change 5521040≤f.WF; omega) (by change f.WF≤5521824; omega) ncap S Az deg onF many agree forced gap).trans jointGap150_deg
    ·
      by_cases h5527321 : f.WF≤5527321
      ·
        by_cases h5524573 : f.WF≤5524573
        ·
          by_cases h5523002 : f.WF≤5523002
          ·
            by_cases h5522217 : f.WF≤5522217
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap151 _ _ jointGap151_q1 (by decide) f lift seed (by change 5521825≤f.WF; omega) (by change f.WF≤5522217; omega) ncap S Az deg onF many agree forced gap).trans jointGap151_deg
            ·
              by_cases h5522609 : f.WF≤5522609
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap152 _ _ jointGap152_q1 (by decide) f lift seed (by change 5522218≤f.WF; omega) (by change f.WF≤5522609; omega) ncap S Az deg onF many agree forced gap).trans jointGap152_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap153 _ _ jointGap153_q1 (by decide) f lift seed (by change 5522610≤f.WF; omega) (by change f.WF≤5523002; omega) ncap S Az deg onF many agree forced gap).trans jointGap153_deg
          ·
            by_cases h5523787 : f.WF≤5523787
            ·
              by_cases h5523394 : f.WF≤5523394
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap154 _ _ jointGap154_q1 (by decide) f lift seed (by change 5523003≤f.WF; omega) (by change f.WF≤5523394; omega) ncap S Az deg onF many agree forced gap).trans jointGap154_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap155 _ _ jointGap155_q1 (by decide) f lift seed (by change 5523395≤f.WF; omega) (by change f.WF≤5523787; omega) ncap S Az deg onF many agree forced gap).trans jointGap155_deg
            ·
              by_cases h5524180 : f.WF≤5524180
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap156 _ _ jointGap156_q1 (by decide) f lift seed (by change 5523788≤f.WF; omega) (by change f.WF≤5524180; omega) ncap S Az deg onF many agree forced gap).trans jointGap156_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap157 _ _ jointGap157_q1 (by decide) f lift seed (by change 5524181≤f.WF; omega) (by change f.WF≤5524573; omega) ncap S Az deg onF many agree forced gap).trans jointGap157_deg
        ·
          by_cases h5525750 : f.WF≤5525750
          ·
            by_cases h5524965 : f.WF≤5524965
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap158 _ _ jointGap158_q1 (by decide) f lift seed (by change 5524574≤f.WF; omega) (by change f.WF≤5524965; omega) ncap S Az deg onF many agree forced gap).trans jointGap158_deg
            ·
              by_cases h5525358 : f.WF≤5525358
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap159 _ _ jointGap159_q1 (by decide) f lift seed (by change 5524966≤f.WF; omega) (by change f.WF≤5525358; omega) ncap S Az deg onF many agree forced gap).trans jointGap159_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap160 _ _ jointGap160_q1 (by decide) f lift seed (by change 5525359≤f.WF; omega) (by change f.WF≤5525750; omega) ncap S Az deg onF many agree forced gap).trans jointGap160_deg
          ·
            by_cases h5526535 : f.WF≤5526535
            ·
              by_cases h5526143 : f.WF≤5526143
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap161 _ _ jointGap161_q1 (by decide) f lift seed (by change 5525751≤f.WF; omega) (by change f.WF≤5526143; omega) ncap S Az deg onF many agree forced gap).trans jointGap161_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap162 _ _ jointGap162_q1 (by decide) f lift seed (by change 5526144≤f.WF; omega) (by change f.WF≤5526535; omega) ncap S Az deg onF many agree forced gap).trans jointGap162_deg
            ·
              by_cases h5526928 : f.WF≤5526928
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap163 _ _ jointGap163_q1 (by decide) f lift seed (by change 5526536≤f.WF; omega) (by change f.WF≤5526928; omega) ncap S Az deg onF many agree forced gap).trans jointGap163_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap164 _ _ jointGap164_q1 (by decide) f lift seed (by change 5526929≤f.WF; omega) (by change f.WF≤5527321; omega) ncap S Az deg onF many agree forced gap).trans jointGap164_deg
      ·
        by_cases h5535957 : f.WF≤5535957
        ·
          by_cases h5528891 : f.WF≤5528891
          ·
            by_cases h5527714 : f.WF≤5527714
            ·
              exact (B6412ExactScalar.scalar_of_ticket jointGap165 _ _ jointGap165_q1 (by decide) f lift seed (by change 5527322≤f.WF; omega) (by change f.WF≤5527714; omega) ncap S Az deg onF many agree forced gap).trans jointGap165_deg
            ·
              by_cases h5528106 : f.WF≤5528106
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap166 _ _ jointGap166_q1 (by decide) f lift seed (by change 5527715≤f.WF; omega) (by change f.WF≤5528106; omega) ncap S Az deg onF many agree forced gap).trans jointGap166_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap167 _ _ jointGap167_q1 (by decide) f lift seed (by change 5528107≤f.WF; omega) (by change f.WF≤5528891; omega) ncap S Az deg onF many agree forced gap).trans jointGap167_deg
          ·
            by_cases h5531246 : f.WF≤5531246
            ·
              by_cases h5529676 : f.WF≤5529676
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap168 _ _ jointGap168_q1 (by decide) f lift seed (by change 5528892≤f.WF; omega) (by change f.WF≤5529676; omega) ncap S Az deg onF many agree forced gap).trans jointGap168_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap169 _ _ jointGap169_q1 (by decide) f lift seed (by change 5529677≤f.WF; omega) (by change f.WF≤5531246; omega) ncap S Az deg onF many agree forced gap).trans jointGap169_deg
            ·
              by_cases h5532816 : f.WF≤5532816
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap170 _ _ jointGap170_q1 (by decide) f lift seed (by change 5531247≤f.WF; omega) (by change f.WF≤5532816; omega) ncap S Az deg onF many agree forced gap).trans jointGap170_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap171 _ _ jointGap171_q1 (by decide) f lift seed (by change 5532817≤f.WF; omega) (by change f.WF≤5535957; omega) ncap S Az deg onF many agree forced gap).trans jointGap171_deg
        ·
          by_cases h5551661 : f.WF≤5551661
          ·
            by_cases h5542239 : f.WF≤5542239
            ·
              by_cases h5539098 : f.WF≤5539098
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap172 _ _ jointGap172_q1 (by decide) f lift seed (by change 5535958≤f.WF; omega) (by change f.WF≤5539098; omega) ncap S Az deg onF many agree forced gap).trans jointGap172_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap173 _ _ jointGap173_q1 (by decide) f lift seed (by change 5539099≤f.WF; omega) (by change f.WF≤5542239; omega) ncap S Az deg onF many agree forced gap).trans jointGap173_deg
            ·
              by_cases h5545379 : f.WF≤5545379
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap174 _ _ jointGap174_q1 (by decide) f lift seed (by change 5542240≤f.WF; omega) (by change f.WF≤5545379; omega) ncap S Az deg onF many agree forced gap).trans jointGap174_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap175 _ _ jointGap175_q1 (by decide) f lift seed (by change 5545380≤f.WF; omega) (by change f.WF≤5551661; omega) ncap S Az deg onF many agree forced gap).trans jointGap175_deg
          ·
            by_cases h5570505 : f.WF≤5570505
            ·
              by_cases h5557942 : f.WF≤5557942
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap176 _ _ jointGap176_q1 (by decide) f lift seed (by change 5551662≤f.WF; omega) (by change f.WF≤5557942; omega) ncap S Az deg onF many agree forced gap).trans jointGap176_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap177 _ _ jointGap177_q1 (by decide) f lift seed (by change 5557943≤f.WF; omega) (by change f.WF≤5570505; omega) ncap S Az deg onF many agree forced gap).trans jointGap177_deg
            ·
              by_cases h5671010 : f.WF≤5671010
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap178 _ _ jointGap178_q1 (by decide) f lift seed (by change 5570506≤f.WF; omega) (by change f.WF≤5671010; omega) ncap S Az deg onF many agree forced gap).trans jointGap178_deg
              ·
                exact (B6412ExactScalar.scalar_of_ticket jointGap179 _ _ jointGap179_q1 (by decide) f lift seed (by change 5671011≤f.WF; omega) (by change f.WF≤5872020; omega) ncap S Az deg onF many agree forced gap).trans jointGap179_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
