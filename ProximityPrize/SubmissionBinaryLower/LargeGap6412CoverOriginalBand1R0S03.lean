import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank02
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank03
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
theorem OriginalBand1R0S03Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5443578≤f.WF) (high : f.WF≤5449209)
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
  by_cases split5447161 : f.WF≤5447161
  ·
    by_cases split5445625 : f.WF≤5445625
    ·
      by_cases split5444601 : f.WF≤5444601
      ·
        by_cases split5444089 : f.WF≤5444089
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan48 _ _ _ gapPlan48_q1 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5444089; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan48 _ _ _ gapPlan48_q2 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5444089; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan49 _ _ _ gapPlan49_q1 f seed (by change 5444090≤f.WF; omega) (by change f.WF≤5444601; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan49 _ _ _ gapPlan49_q2 f seed (by change 5444090≤f.WF; omega) (by change f.WF≤5444601; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5445113 : f.WF≤5445113
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan50 _ _ _ gapPlan50_q1 f seed (by change 5444602≤f.WF; omega) (by change f.WF≤5445113; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan50 _ _ _ gapPlan50_q2 f seed (by change 5444602≤f.WF; omega) (by change f.WF≤5445113; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan51 _ _ _ gapPlan51_q1 f seed (by change 5445114≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan51 _ _ _ gapPlan51_q2 f seed (by change 5445114≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5446649 : f.WF≤5446649
      ·
        by_cases split5446137 : f.WF≤5446137
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan52 _ _ _ gapPlan52_q1 f seed (by change 5445626≤f.WF; omega) (by change f.WF≤5446137; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan52 _ _ _ gapPlan52_q2 f seed (by change 5445626≤f.WF; omega) (by change f.WF≤5446137; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan53 _ _ _ gapPlan53_q1 f seed (by change 5446138≤f.WF; omega) (by change f.WF≤5446649; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan53 _ _ _ gapPlan53_q2 f seed (by change 5446138≤f.WF; omega) (by change f.WF≤5446649; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5446905 : f.WF≤5446905
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan54 _ _ _ gapPlan54_q1 f seed (by change 5446650≤f.WF; omega) (by change f.WF≤5446905; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan54 _ _ _ gapPlan54_q2 f seed (by change 5446650≤f.WF; omega) (by change f.WF≤5446905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan55 _ _ _ gapPlan55_q1 f seed (by change 5446906≤f.WF; omega) (by change f.WF≤5447161; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan55 _ _ _ gapPlan55_q2 f seed (by change 5446906≤f.WF; omega) (by change f.WF≤5447161; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5448185 : f.WF≤5448185
    ·
      by_cases split5447673 : f.WF≤5447673
      ·
        by_cases split5447417 : f.WF≤5447417
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan56 _ _ _ gapPlan56_q1 f seed (by change 5447162≤f.WF; omega) (by change f.WF≤5447417; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan56 _ _ _ gapPlan56_q2 f seed (by change 5447162≤f.WF; omega) (by change f.WF≤5447417; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan57 _ _ _ gapPlan57_q1 f seed (by change 5447418≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan57 _ _ _ gapPlan57_q2 f seed (by change 5447418≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5447929 : f.WF≤5447929
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan58 _ _ _ gapPlan58_q1 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5447929; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan58 _ _ _ gapPlan58_q2 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5447929; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan59 _ _ _ gapPlan59_q1 f seed (by change 5447930≤f.WF; omega) (by change f.WF≤5448185; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan59 _ _ _ gapPlan59_q2 f seed (by change 5447930≤f.WF; omega) (by change f.WF≤5448185; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5448697 : f.WF≤5448697
      ·
        by_cases split5448441 : f.WF≤5448441
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan60 _ _ _ gapPlan60_q1 f seed (by change 5448186≤f.WF; omega) (by change f.WF≤5448441; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan60 _ _ _ gapPlan60_q2 f seed (by change 5448186≤f.WF; omega) (by change f.WF≤5448441; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan61 _ _ _ gapPlan61_q1 f seed (by change 5448442≤f.WF; omega) (by change f.WF≤5448697; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan61 _ _ _ gapPlan61_q2 f seed (by change 5448442≤f.WF; omega) (by change f.WF≤5448697; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5448953 : f.WF≤5448953
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan62 _ _ _ gapPlan62_q1 f seed (by change 5448698≤f.WF; omega) (by change f.WF≤5448953; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan62 _ _ _ gapPlan62_q2 f seed (by change 5448698≤f.WF; omega) (by change f.WF≤5448953; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan63 _ _ _ gapPlan63_q1 f seed (by change 5448954≤f.WF; omega) (by change f.WF≤5449209; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan63 _ _ _ gapPlan63_q2 f seed (by change 5448954≤f.WF; omega) (by change f.WF≤5449209; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R0S03Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5443578 ≤ f.WF) (high : f.WF ≤ 5449209)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5447161 : f.WF≤5447161
  ·
    by_cases split5445625 : f.WF≤5445625
    ·
      by_cases split5444601 : f.WF≤5444601
      ·
        by_cases split5444089 : f.WF≤5444089
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan48 _ _ gapPlan48_q1 (by decide) f lift seed (by change 5443578≤f.WF; omega) (by change f.WF≤5444089; omega) ncap S Az deg onF many agree forced gap).trans gapPlan48_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan49 _ _ gapPlan49_q1 (by decide) f lift seed (by change 5444090≤f.WF; omega) (by change f.WF≤5444601; omega) ncap S Az deg onF many agree forced gap).trans gapPlan49_deg
      ·
        by_cases split5445113 : f.WF≤5445113
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan50 _ _ gapPlan50_q1 (by decide) f lift seed (by change 5444602≤f.WF; omega) (by change f.WF≤5445113; omega) ncap S Az deg onF many agree forced gap).trans gapPlan50_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan51 _ _ gapPlan51_q1 (by decide) f lift seed (by change 5445114≤f.WF; omega) (by change f.WF≤5445625; omega) ncap S Az deg onF many agree forced gap).trans gapPlan51_deg
    ·
      by_cases split5446649 : f.WF≤5446649
      ·
        by_cases split5446137 : f.WF≤5446137
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan52 _ _ gapPlan52_q1 (by decide) f lift seed (by change 5445626≤f.WF; omega) (by change f.WF≤5446137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan52_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan53 _ _ gapPlan53_q1 (by decide) f lift seed (by change 5446138≤f.WF; omega) (by change f.WF≤5446649; omega) ncap S Az deg onF many agree forced gap).trans gapPlan53_deg
      ·
        by_cases split5446905 : f.WF≤5446905
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan54 _ _ gapPlan54_q1 (by decide) f lift seed (by change 5446650≤f.WF; omega) (by change f.WF≤5446905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan54_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan55 _ _ gapPlan55_q1 (by decide) f lift seed (by change 5446906≤f.WF; omega) (by change f.WF≤5447161; omega) ncap S Az deg onF many agree forced gap).trans gapPlan55_deg
  ·
    by_cases split5448185 : f.WF≤5448185
    ·
      by_cases split5447673 : f.WF≤5447673
      ·
        by_cases split5447417 : f.WF≤5447417
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan56 _ _ gapPlan56_q1 (by decide) f lift seed (by change 5447162≤f.WF; omega) (by change f.WF≤5447417; omega) ncap S Az deg onF many agree forced gap).trans gapPlan56_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan57 _ _ gapPlan57_q1 (by decide) f lift seed (by change 5447418≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S Az deg onF many agree forced gap).trans gapPlan57_deg
      ·
        by_cases split5447929 : f.WF≤5447929
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan58 _ _ gapPlan58_q1 (by decide) f lift seed (by change 5447674≤f.WF; omega) (by change f.WF≤5447929; omega) ncap S Az deg onF many agree forced gap).trans gapPlan58_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan59 _ _ gapPlan59_q1 (by decide) f lift seed (by change 5447930≤f.WF; omega) (by change f.WF≤5448185; omega) ncap S Az deg onF many agree forced gap).trans gapPlan59_deg
    ·
      by_cases split5448697 : f.WF≤5448697
      ·
        by_cases split5448441 : f.WF≤5448441
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan60 _ _ gapPlan60_q1 (by decide) f lift seed (by change 5448186≤f.WF; omega) (by change f.WF≤5448441; omega) ncap S Az deg onF many agree forced gap).trans gapPlan60_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan61 _ _ gapPlan61_q1 (by decide) f lift seed (by change 5448442≤f.WF; omega) (by change f.WF≤5448697; omega) ncap S Az deg onF many agree forced gap).trans gapPlan61_deg
      ·
        by_cases split5448953 : f.WF≤5448953
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan62 _ _ gapPlan62_q1 (by decide) f lift seed (by change 5448698≤f.WF; omega) (by change f.WF≤5448953; omega) ncap S Az deg onF many agree forced gap).trans gapPlan62_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan63 _ _ gapPlan63_q1 (by decide) f lift seed (by change 5448954≤f.WF; omega) (by change f.WF≤5449209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan63_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
