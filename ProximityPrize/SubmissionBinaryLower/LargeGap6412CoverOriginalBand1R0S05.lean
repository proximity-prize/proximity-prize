import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank04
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
theorem OriginalBand1R0S05Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5450746≤f.WF) (high : f.WF≤5451257)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases split5451033 : f.WF≤5451033
  ·
    by_cases split5450905 : f.WF≤5450905
    ·
      by_cases split5450809 : f.WF≤5450809
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan80 _ _ _ gapPlan80_q1 f seed (by change 5450746≤f.WF; omega) (by change f.WF≤5450809; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan80 _ _ _ gapPlan80_q2 f seed (by change 5450746≤f.WF; omega) (by change f.WF≤5450809; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5450873 : f.WF≤5450873
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan81 _ _ _ gapPlan81_q1 f seed (by change 5450810≤f.WF; omega) (by change f.WF≤5450873; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan81 _ _ _ gapPlan81_q2 f seed (by change 5450810≤f.WF; omega) (by change f.WF≤5450873; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan82 _ _ _ gapPlan82_q1 f seed (by change 5450874≤f.WF; omega) (by change f.WF≤5450905; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan82 _ _ _ gapPlan82_q2 f seed (by change 5450874≤f.WF; omega) (by change f.WF≤5450905; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5450969 : f.WF≤5450969
      ·
        by_cases split5450937 : f.WF≤5450937
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan83 _ _ _ gapPlan83_q1 f seed (by change 5450906≤f.WF; omega) (by change f.WF≤5450937; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan83 _ _ _ gapPlan83_q2 f seed (by change 5450906≤f.WF; omega) (by change f.WF≤5450937; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan84 _ _ _ gapPlan84_q1 f seed (by change 5450938≤f.WF; omega) (by change f.WF≤5450969; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan84 _ _ _ gapPlan84_q2 f seed (by change 5450938≤f.WF; omega) (by change f.WF≤5450969; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5451001 : f.WF≤5451001
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan85 _ _ _ gapPlan85_q1 f seed (by change 5450970≤f.WF; omega) (by change f.WF≤5451001; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan85 _ _ _ gapPlan85_q2 f seed (by change 5450970≤f.WF; omega) (by change f.WF≤5451001; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan86 _ _ _ gapPlan86_q1 f seed (by change 5451002≤f.WF; omega) (by change f.WF≤5451033; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan86 _ _ _ gapPlan86_q2 f seed (by change 5451002≤f.WF; omega) (by change f.WF≤5451033; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5451161 : f.WF≤5451161
    ·
      by_cases split5451097 : f.WF≤5451097
      ·
        by_cases split5451065 : f.WF≤5451065
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan87 _ _ _ gapPlan87_q1 f seed (by change 5451034≤f.WF; omega) (by change f.WF≤5451065; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan87 _ _ _ gapPlan87_q2 f seed (by change 5451034≤f.WF; omega) (by change f.WF≤5451065; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan88 _ _ _ gapPlan88_q1 f seed (by change 5451066≤f.WF; omega) (by change f.WF≤5451097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan88 _ _ _ gapPlan88_q2 f seed (by change 5451066≤f.WF; omega) (by change f.WF≤5451097; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5451129 : f.WF≤5451129
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan89 _ _ _ gapPlan89_q1 f seed (by change 5451098≤f.WF; omega) (by change f.WF≤5451129; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan89 _ _ _ gapPlan89_q2 f seed (by change 5451098≤f.WF; omega) (by change f.WF≤5451129; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan90 _ _ _ gapPlan90_q1 f seed (by change 5451130≤f.WF; omega) (by change f.WF≤5451161; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan90 _ _ _ gapPlan90_q2 f seed (by change 5451130≤f.WF; omega) (by change f.WF≤5451161; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5451225 : f.WF≤5451225
      ·
        by_cases split5451193 : f.WF≤5451193
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan91 _ _ _ gapPlan91_q1 f seed (by change 5451162≤f.WF; omega) (by change f.WF≤5451193; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan91 _ _ _ gapPlan91_q2 f seed (by change 5451162≤f.WF; omega) (by change f.WF≤5451193; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan92 _ _ _ gapPlan92_q1 f seed (by change 5451194≤f.WF; omega) (by change f.WF≤5451225; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan92 _ _ _ gapPlan92_q2 f seed (by change 5451194≤f.WF; omega) (by change f.WF≤5451225; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5451241 : f.WF≤5451241
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan93 _ _ _ gapPlan93_q1 f seed (by change 5451226≤f.WF; omega) (by change f.WF≤5451241; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan93 _ _ _ gapPlan93_q2 f seed (by change 5451226≤f.WF; omega) (by change f.WF≤5451241; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan94 _ _ _ gapPlan94_q1 f seed (by change 5451242≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan94 _ _ _ gapPlan94_q2 f seed (by change 5451242≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0S05Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5450746 ≤ f.WF) (high : f.WF ≤ 5451257)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5451033 : f.WF≤5451033
  ·
    by_cases split5450905 : f.WF≤5450905
    ·
      by_cases split5450809 : f.WF≤5450809
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan80 _ _ gapPlan80_q1 (by decide) f lift seed (by change 5450746≤f.WF; omega) (by change f.WF≤5450809; omega) ncap S Az deg onF many agree forced gap).trans gapPlan80_deg
      ·
        by_cases split5450873 : f.WF≤5450873
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan81 _ _ gapPlan81_q1 (by decide) f lift seed (by change 5450810≤f.WF; omega) (by change f.WF≤5450873; omega) ncap S Az deg onF many agree forced gap).trans gapPlan81_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan82 _ _ gapPlan82_q1 (by decide) f lift seed (by change 5450874≤f.WF; omega) (by change f.WF≤5450905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan82_deg
    ·
      by_cases split5450969 : f.WF≤5450969
      ·
        by_cases split5450937 : f.WF≤5450937
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan83 _ _ gapPlan83_q1 (by decide) f lift seed (by change 5450906≤f.WF; omega) (by change f.WF≤5450937; omega) ncap S Az deg onF many agree forced gap).trans gapPlan83_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan84 _ _ gapPlan84_q1 (by decide) f lift seed (by change 5450938≤f.WF; omega) (by change f.WF≤5450969; omega) ncap S Az deg onF many agree forced gap).trans gapPlan84_deg
      ·
        by_cases split5451001 : f.WF≤5451001
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan85 _ _ gapPlan85_q1 (by decide) f lift seed (by change 5450970≤f.WF; omega) (by change f.WF≤5451001; omega) ncap S Az deg onF many agree forced gap).trans gapPlan85_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan86 _ _ gapPlan86_q1 (by decide) f lift seed (by change 5451002≤f.WF; omega) (by change f.WF≤5451033; omega) ncap S Az deg onF many agree forced gap).trans gapPlan86_deg
  ·
    by_cases split5451161 : f.WF≤5451161
    ·
      by_cases split5451097 : f.WF≤5451097
      ·
        by_cases split5451065 : f.WF≤5451065
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan87 _ _ gapPlan87_q1 (by decide) f lift seed (by change 5451034≤f.WF; omega) (by change f.WF≤5451065; omega) ncap S Az deg onF many agree forced gap).trans gapPlan87_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan88 _ _ gapPlan88_q1 (by decide) f lift seed (by change 5451066≤f.WF; omega) (by change f.WF≤5451097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan88_deg
      ·
        by_cases split5451129 : f.WF≤5451129
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan89 _ _ gapPlan89_q1 (by decide) f lift seed (by change 5451098≤f.WF; omega) (by change f.WF≤5451129; omega) ncap S Az deg onF many agree forced gap).trans gapPlan89_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan90 _ _ gapPlan90_q1 (by decide) f lift seed (by change 5451130≤f.WF; omega) (by change f.WF≤5451161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan90_deg
    ·
      by_cases split5451225 : f.WF≤5451225
      ·
        by_cases split5451193 : f.WF≤5451193
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan91 _ _ gapPlan91_q1 (by decide) f lift seed (by change 5451162≤f.WF; omega) (by change f.WF≤5451193; omega) ncap S Az deg onF many agree forced gap).trans gapPlan91_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan92 _ _ gapPlan92_q1 (by decide) f lift seed (by change 5451194≤f.WF; omega) (by change f.WF≤5451225; omega) ncap S Az deg onF many agree forced gap).trans gapPlan92_deg
      ·
        by_cases split5451241 : f.WF≤5451241
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan93 _ _ gapPlan93_q1 (by decide) f lift seed (by change 5451226≤f.WF; omega) (by change f.WF≤5451241; omega) ncap S Az deg onF many agree forced gap).trans gapPlan93_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan94 _ _ gapPlan94_q1 (by decide) f lift seed (by change 5451242≤f.WF; omega) (by change f.WF≤5451257; omega) ncap S Az deg onF many agree forced gap).trans gapPlan94_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
