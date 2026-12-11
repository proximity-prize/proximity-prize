import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank12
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
theorem OriginalBand2R2S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5523450≤f.WF) (high : f.WF≤5567481)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,27000≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤199999000000000000*q := by
  by_cases split5528569 : f.WF≤5528569
  ·
    by_cases split5524985 : f.WF≤5524985
    ·
      by_cases split5523961 : f.WF≤5523961
      ·
        by_cases split5523705 : f.WF≤5523705
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan240 _ _ _ gapPlan240_q1 f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5523705; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan240 _ _ _ gapPlan240_q2 f seed (by change 5523450≤f.WF; omega) (by change f.WF≤5523705; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan241 _ _ _ gapPlan241_q1 f seed (by change 5523706≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan241 _ _ _ gapPlan241_q2 f seed (by change 5523706≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5524473 : f.WF≤5524473
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan242 _ _ _ gapPlan242_q1 f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan242 _ _ _ gapPlan242_q2 f seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan243 _ _ _ gapPlan243_q1 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan243 _ _ _ gapPlan243_q2 f seed (by change 5524474≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5526521 : f.WF≤5526521
      ·
        by_cases split5525497 : f.WF≤5525497
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan244 _ _ _ gapPlan244_q1 f seed (by change 5524986≤f.WF; omega) (by change f.WF≤5525497; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan244 _ _ _ gapPlan244_q2 f seed (by change 5524986≤f.WF; omega) (by change f.WF≤5525497; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan245 _ _ _ gapPlan245_q1 f seed (by change 5525498≤f.WF; omega) (by change f.WF≤5526521; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan245 _ _ _ gapPlan245_q2 f seed (by change 5525498≤f.WF; omega) (by change f.WF≤5526521; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5527545 : f.WF≤5527545
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan246 _ _ _ gapPlan246_q1 f seed (by change 5526522≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan246 _ _ _ gapPlan246_q2 f seed (by change 5526522≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan247 _ _ _ gapPlan247_q1 f seed (by change 5527546≤f.WF; omega) (by change f.WF≤5528569; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan247 _ _ _ gapPlan247_q2 f seed (by change 5527546≤f.WF; omega) (by change f.WF≤5528569; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5538809 : f.WF≤5538809
    ·
      by_cases split5532665 : f.WF≤5532665
      ·
        by_cases split5530617 : f.WF≤5530617
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan248 _ _ _ gapPlan248_q1 f seed (by change 5528570≤f.WF; omega) (by change f.WF≤5530617; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan248 _ _ _ gapPlan248_q2 f seed (by change 5528570≤f.WF; omega) (by change f.WF≤5530617; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan249 _ _ _ gapPlan249_q1 f seed (by change 5530618≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan249 _ _ _ gapPlan249_q2 f seed (by change 5530618≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5534713 : f.WF≤5534713
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan250 _ _ _ gapPlan250_q1 f seed (by change 5532666≤f.WF; omega) (by change f.WF≤5534713; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan250 _ _ _ gapPlan250_q2 f seed (by change 5532666≤f.WF; omega) (by change f.WF≤5534713; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan251 _ _ _ gapPlan251_q1 f seed (by change 5534714≤f.WF; omega) (by change f.WF≤5538809; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan251 _ _ _ gapPlan251_q2 f seed (by change 5534714≤f.WF; omega) (by change f.WF≤5538809; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5551097 : f.WF≤5551097
      ·
        by_cases split5542905 : f.WF≤5542905
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan252 _ _ _ gapPlan252_q1 f seed (by change 5538810≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan252 _ _ _ gapPlan252_q2 f seed (by change 5538810≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan253 _ _ _ gapPlan253_q1 f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan253 _ _ _ gapPlan253_q2 f seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5559289 : f.WF≤5559289
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan254 _ _ _ gapPlan254_q1 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan254 _ _ _ gapPlan254_q2 f seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan255 _ _ _ gapPlan255_q1 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan255 _ _ _ gapPlan255_q2 f seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R2S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5523450 ≤ f.WF) (high : f.WF ≤ 5567481)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5528569 : f.WF≤5528569
  ·
    by_cases split5524985 : f.WF≤5524985
    ·
      by_cases split5523961 : f.WF≤5523961
      ·
        by_cases split5523705 : f.WF≤5523705
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan240 _ _ gapPlan240_q1 (by decide) f lift seed (by change 5523450≤f.WF; omega) (by change f.WF≤5523705; omega) ncap S Az deg onF many agree forced gap).trans gapPlan240_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan241 _ _ gapPlan241_q1 (by decide) f lift seed (by change 5523706≤f.WF; omega) (by change f.WF≤5523961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan241_deg
      ·
        by_cases split5524473 : f.WF≤5524473
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan242 _ _ gapPlan242_q1 (by decide) f lift seed (by change 5523962≤f.WF; omega) (by change f.WF≤5524473; omega) ncap S Az deg onF many agree forced gap).trans gapPlan242_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan243 _ _ gapPlan243_q1 (by decide) f lift seed (by change 5524474≤f.WF; omega) (by change f.WF≤5524985; omega) ncap S Az deg onF many agree forced gap).trans gapPlan243_deg
    ·
      by_cases split5526521 : f.WF≤5526521
      ·
        by_cases split5525497 : f.WF≤5525497
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan244 _ _ gapPlan244_q1 (by decide) f lift seed (by change 5524986≤f.WF; omega) (by change f.WF≤5525497; omega) ncap S Az deg onF many agree forced gap).trans gapPlan244_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan245 _ _ gapPlan245_q1 (by decide) f lift seed (by change 5525498≤f.WF; omega) (by change f.WF≤5526521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan245_deg
      ·
        by_cases split5527545 : f.WF≤5527545
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan246 _ _ gapPlan246_q1 (by decide) f lift seed (by change 5526522≤f.WF; omega) (by change f.WF≤5527545; omega) ncap S Az deg onF many agree forced gap).trans gapPlan246_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan247 _ _ gapPlan247_q1 (by decide) f lift seed (by change 5527546≤f.WF; omega) (by change f.WF≤5528569; omega) ncap S Az deg onF many agree forced gap).trans gapPlan247_deg
  ·
    by_cases split5538809 : f.WF≤5538809
    ·
      by_cases split5532665 : f.WF≤5532665
      ·
        by_cases split5530617 : f.WF≤5530617
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan248 _ _ gapPlan248_q1 (by decide) f lift seed (by change 5528570≤f.WF; omega) (by change f.WF≤5530617; omega) ncap S Az deg onF many agree forced gap).trans gapPlan248_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan249 _ _ gapPlan249_q1 (by decide) f lift seed (by change 5530618≤f.WF; omega) (by change f.WF≤5532665; omega) ncap S Az deg onF many agree forced gap).trans gapPlan249_deg
      ·
        by_cases split5534713 : f.WF≤5534713
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan250 _ _ gapPlan250_q1 (by decide) f lift seed (by change 5532666≤f.WF; omega) (by change f.WF≤5534713; omega) ncap S Az deg onF many agree forced gap).trans gapPlan250_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan251 _ _ gapPlan251_q1 (by decide) f lift seed (by change 5534714≤f.WF; omega) (by change f.WF≤5538809; omega) ncap S Az deg onF many agree forced gap).trans gapPlan251_deg
    ·
      by_cases split5551097 : f.WF≤5551097
      ·
        by_cases split5542905 : f.WF≤5542905
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan252 _ _ gapPlan252_q1 (by decide) f lift seed (by change 5538810≤f.WF; omega) (by change f.WF≤5542905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan252_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan253 _ _ gapPlan253_q1 (by decide) f lift seed (by change 5542906≤f.WF; omega) (by change f.WF≤5551097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan253_deg
      ·
        by_cases split5559289 : f.WF≤5559289
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan254 _ _ gapPlan254_q1 (by decide) f lift seed (by change 5551098≤f.WF; omega) (by change f.WF≤5559289; omega) ncap S Az deg onF many agree forced gap).trans gapPlan254_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan255 _ _ gapPlan255_q1 (by decide) f lift seed (by change 5559290≤f.WF; omega) (by change f.WF≤5567481; omega) ncap S Az deg onF many agree forced gap).trans gapPlan255_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
