import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank15
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank16
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor B6402MixedDegree
open B6407HybridP64 (BadOn6407)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem RaisedBand2R1S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5516282≤f.WF) (high : f.WF≤5520505)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27500≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤200490000000000000*q := by
  by_cases split5518841 : f.WF≤5518841
  ·
    by_cases split5517817 : f.WF≤5517817
    ·
      by_cases split5517305 : f.WF≤5517305
      ·
        by_cases split5516793 : f.WF≤5516793
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan318 _ _ _ gapPlan318_q1 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan318 _ _ _ gapPlan318_q2 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan319 _ _ _ gapPlan319_q1 f seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan319 _ _ _ gapPlan319_q2 f seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5517561 : f.WF≤5517561
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan320 _ _ _ gapPlan320_q1 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan320 _ _ _ gapPlan320_q2 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan321 _ _ _ gapPlan321_q1 f seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan321 _ _ _ gapPlan321_q2 f seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5518329 : f.WF≤5518329
      ·
        by_cases split5518073 : f.WF≤5518073
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan322 _ _ _ gapPlan322_q1 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan322 _ _ _ gapPlan322_q2 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan323 _ _ _ gapPlan323_q1 f seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan323 _ _ _ gapPlan323_q2 f seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5518585 : f.WF≤5518585
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan324 _ _ _ gapPlan324_q1 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan324 _ _ _ gapPlan324_q2 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan325 _ _ _ gapPlan325_q1 f seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan325 _ _ _ gapPlan325_q2 f seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5519865 : f.WF≤5519865
    ·
      by_cases split5519353 : f.WF≤5519353
      ·
        by_cases split5519097 : f.WF≤5519097
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan326 _ _ _ gapPlan326_q1 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan326 _ _ _ gapPlan326_q2 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan327 _ _ _ gapPlan327_q1 f seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan327 _ _ _ gapPlan327_q2 f seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5519609 : f.WF≤5519609
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan328 _ _ _ gapPlan328_q1 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan328 _ _ _ gapPlan328_q2 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan329 _ _ _ gapPlan329_q1 f seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan329 _ _ _ gapPlan329_q2 f seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5520249 : f.WF≤5520249
      ·
        by_cases split5520121 : f.WF≤5520121
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan330 _ _ _ gapPlan330_q1 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan330 _ _ _ gapPlan330_q2 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan331 _ _ _ gapPlan331_q1 f seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520249; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan331 _ _ _ gapPlan331_q2 f seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520249; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5520377 : f.WF≤5520377
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan332 _ _ _ gapPlan332_q1 f seed (by change 5520250≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan332 _ _ _ gapPlan332_q2 f seed (by change 5520250≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan333 _ _ _ gapPlan333_q1 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan333 _ _ _ gapPlan333_q2 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S P Az deg onF many agree bad forced gap
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6412GapBank
open B6412LargeGap
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (cLiftZ G_val)
open B6412LargeGap
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2800000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem RaisedBand2R1S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5516282 ≤ f.WF) (high : f.WF ≤ 5520505)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27500 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5518841 : f.WF≤5518841
  ·
    by_cases split5517817 : f.WF≤5517817
    ·
      by_cases split5517305 : f.WF≤5517305
      ·
        by_cases split5516793 : f.WF≤5516793
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan318 _ _ gapPlan318_q1 (by decide) f lift seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan318_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan319 _ _ gapPlan319_q1 (by decide) f lift seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan319_deg
      ·
        by_cases split5517561 : f.WF≤5517561
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan320 _ _ gapPlan320_q1 (by decide) f lift seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan320_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan321 _ _ gapPlan321_q1 (by decide) f lift seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan321_deg
    ·
      by_cases split5518329 : f.WF≤5518329
      ·
        by_cases split5518073 : f.WF≤5518073
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan322 _ _ gapPlan322_q1 (by decide) f lift seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S Az deg onF many agree forced gap).trans gapPlan322_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan323 _ _ gapPlan323_q1 (by decide) f lift seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan323_deg
      ·
        by_cases split5518585 : f.WF≤5518585
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan324 _ _ gapPlan324_q1 (by decide) f lift seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S Az deg onF many agree forced gap).trans gapPlan324_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan325 _ _ gapPlan325_q1 (by decide) f lift seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S Az deg onF many agree forced gap).trans gapPlan325_deg
  ·
    by_cases split5519865 : f.WF≤5519865
    ·
      by_cases split5519353 : f.WF≤5519353
      ·
        by_cases split5519097 : f.WF≤5519097
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan326 _ _ gapPlan326_q1 (by decide) f lift seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan326_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan327 _ _ gapPlan327_q1 (by decide) f lift seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S Az deg onF many agree forced gap).trans gapPlan327_deg
      ·
        by_cases split5519609 : f.WF≤5519609
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan328 _ _ gapPlan328_q1 (by decide) f lift seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S Az deg onF many agree forced gap).trans gapPlan328_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan329 _ _ gapPlan329_q1 (by decide) f lift seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan329_deg
    ·
      by_cases split5520249 : f.WF≤5520249
      ·
        by_cases split5520121 : f.WF≤5520121
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan330 _ _ gapPlan330_q1 (by decide) f lift seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S Az deg onF many agree forced gap).trans gapPlan330_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan331 _ _ gapPlan331_q1 (by decide) f lift seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520249; omega) ncap S Az deg onF many agree forced gap).trans gapPlan331_deg
      ·
        by_cases split5520377 : f.WF≤5520377
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan332 _ _ gapPlan332_q1 (by decide) f lift seed (by change 5520250≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan332_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan333 _ _ gapPlan333_q1 (by decide) f lift seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S Az deg onF many agree forced gap).trans gapPlan333_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
