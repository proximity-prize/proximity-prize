import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank10
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank11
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
theorem OriginalBand2R1S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5516282≤f.WF) (high : f.WF≤5520633)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases split5518841 : f.WF≤5518841
  ·
    by_cases split5517817 : f.WF≤5517817
    ·
      by_cases split5517305 : f.WF≤5517305
      ·
        by_cases split5516793 : f.WF≤5516793
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan211 _ _ _ gapPlan211_q1 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan211 _ _ _ gapPlan211_q2 f seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan212 _ _ _ gapPlan212_q1 f seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan212 _ _ _ gapPlan212_q2 f seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5517561 : f.WF≤5517561
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan213 _ _ _ gapPlan213_q1 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan213 _ _ _ gapPlan213_q2 f seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan214 _ _ _ gapPlan214_q1 f seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan214 _ _ _ gapPlan214_q2 f seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5518329 : f.WF≤5518329
      ·
        by_cases split5518073 : f.WF≤5518073
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan215 _ _ _ gapPlan215_q1 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan215 _ _ _ gapPlan215_q2 f seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan216 _ _ _ gapPlan216_q1 f seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan216 _ _ _ gapPlan216_q2 f seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5518585 : f.WF≤5518585
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan217 _ _ _ gapPlan217_q1 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan217 _ _ _ gapPlan217_q2 f seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan218 _ _ _ gapPlan218_q1 f seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan218 _ _ _ gapPlan218_q2 f seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5519865 : f.WF≤5519865
    ·
      by_cases split5519353 : f.WF≤5519353
      ·
        by_cases split5519097 : f.WF≤5519097
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan219 _ _ _ gapPlan219_q1 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan219 _ _ _ gapPlan219_q2 f seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan220 _ _ _ gapPlan220_q1 f seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan220 _ _ _ gapPlan220_q2 f seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5519609 : f.WF≤5519609
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan221 _ _ _ gapPlan221_q1 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan221 _ _ _ gapPlan221_q2 f seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan222 _ _ _ gapPlan222_q1 f seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan222 _ _ _ gapPlan222_q2 f seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5520377 : f.WF≤5520377
      ·
        by_cases split5520121 : f.WF≤5520121
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan223 _ _ _ gapPlan223_q1 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan223 _ _ _ gapPlan223_q2 f seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan224 _ _ _ gapPlan224_q1 f seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan224 _ _ _ gapPlan224_q2 f seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5520505 : f.WF≤5520505
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan225 _ _ _ gapPlan225_q1 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan225 _ _ _ gapPlan225_q2 f seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan226 _ _ _ gapPlan226_q1 f seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan226 _ _ _ gapPlan226_q2 f seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R1S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5516282 ≤ f.WF) (high : f.WF ≤ 5520633)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5518841 : f.WF≤5518841
  ·
    by_cases split5517817 : f.WF≤5517817
    ·
      by_cases split5517305 : f.WF≤5517305
      ·
        by_cases split5516793 : f.WF≤5516793
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan211 _ _ gapPlan211_q1 (by decide) f lift seed (by change 5516282≤f.WF; omega) (by change f.WF≤5516793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan211_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan212 _ _ gapPlan212_q1 (by decide) f lift seed (by change 5516794≤f.WF; omega) (by change f.WF≤5517305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan212_deg
      ·
        by_cases split5517561 : f.WF≤5517561
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan213 _ _ gapPlan213_q1 (by decide) f lift seed (by change 5517306≤f.WF; omega) (by change f.WF≤5517561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan213_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan214 _ _ gapPlan214_q1 (by decide) f lift seed (by change 5517562≤f.WF; omega) (by change f.WF≤5517817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan214_deg
    ·
      by_cases split5518329 : f.WF≤5518329
      ·
        by_cases split5518073 : f.WF≤5518073
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan215 _ _ gapPlan215_q1 (by decide) f lift seed (by change 5517818≤f.WF; omega) (by change f.WF≤5518073; omega) ncap S Az deg onF many agree forced gap).trans gapPlan215_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan216 _ _ gapPlan216_q1 (by decide) f lift seed (by change 5518074≤f.WF; omega) (by change f.WF≤5518329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan216_deg
      ·
        by_cases split5518585 : f.WF≤5518585
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan217 _ _ gapPlan217_q1 (by decide) f lift seed (by change 5518330≤f.WF; omega) (by change f.WF≤5518585; omega) ncap S Az deg onF many agree forced gap).trans gapPlan217_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan218 _ _ gapPlan218_q1 (by decide) f lift seed (by change 5518586≤f.WF; omega) (by change f.WF≤5518841; omega) ncap S Az deg onF many agree forced gap).trans gapPlan218_deg
  ·
    by_cases split5519865 : f.WF≤5519865
    ·
      by_cases split5519353 : f.WF≤5519353
      ·
        by_cases split5519097 : f.WF≤5519097
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan219 _ _ gapPlan219_q1 (by decide) f lift seed (by change 5518842≤f.WF; omega) (by change f.WF≤5519097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan219_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan220 _ _ gapPlan220_q1 (by decide) f lift seed (by change 5519098≤f.WF; omega) (by change f.WF≤5519353; omega) ncap S Az deg onF many agree forced gap).trans gapPlan220_deg
      ·
        by_cases split5519609 : f.WF≤5519609
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan221 _ _ gapPlan221_q1 (by decide) f lift seed (by change 5519354≤f.WF; omega) (by change f.WF≤5519609; omega) ncap S Az deg onF many agree forced gap).trans gapPlan221_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan222 _ _ gapPlan222_q1 (by decide) f lift seed (by change 5519610≤f.WF; omega) (by change f.WF≤5519865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan222_deg
    ·
      by_cases split5520377 : f.WF≤5520377
      ·
        by_cases split5520121 : f.WF≤5520121
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan223 _ _ gapPlan223_q1 (by decide) f lift seed (by change 5519866≤f.WF; omega) (by change f.WF≤5520121; omega) ncap S Az deg onF many agree forced gap).trans gapPlan223_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan224 _ _ gapPlan224_q1 (by decide) f lift seed (by change 5520122≤f.WF; omega) (by change f.WF≤5520377; omega) ncap S Az deg onF many agree forced gap).trans gapPlan224_deg
      ·
        by_cases split5520505 : f.WF≤5520505
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan225 _ _ gapPlan225_q1 (by decide) f lift seed (by change 5520378≤f.WF; omega) (by change f.WF≤5520505; omega) ncap S Az deg onF many agree forced gap).trans gapPlan225_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan226 _ _ gapPlan226_q1 (by decide) f lift seed (by change 5520506≤f.WF; omega) (by change f.WF≤5520633; omega) ncap S Az deg onF many agree forced gap).trans gapPlan226_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
