import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank12
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank13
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
theorem OriginalBand2R2S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5567482≤f.WF) (high : f.WF≤5698553)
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
  by_cases split5633017 : f.WF≤5633017
  ·
    by_cases split5600249 : f.WF≤5600249
    ·
      by_cases split5583865 : f.WF≤5583865
      ·
        by_cases split5575673 : f.WF≤5575673
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan256 _ _ _ gapPlan256_q1 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5575673; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan256 _ _ _ gapPlan256_q2 f seed (by change 5567482≤f.WF; omega) (by change f.WF≤5575673; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan257 _ _ _ gapPlan257_q1 f seed (by change 5575674≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan257 _ _ _ gapPlan257_q2 f seed (by change 5575674≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5592057 : f.WF≤5592057
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan258 _ _ _ gapPlan258_q1 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5592057; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan258 _ _ _ gapPlan258_q2 f seed (by change 5583866≤f.WF; omega) (by change f.WF≤5592057; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan259 _ _ _ gapPlan259_q1 f seed (by change 5592058≤f.WF; omega) (by change f.WF≤5600249; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan259 _ _ _ gapPlan259_q2 f seed (by change 5592058≤f.WF; omega) (by change f.WF≤5600249; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5616633 : f.WF≤5616633
      ·
        by_cases split5608441 : f.WF≤5608441
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan260 _ _ _ gapPlan260_q1 f seed (by change 5600250≤f.WF; omega) (by change f.WF≤5608441; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan260 _ _ _ gapPlan260_q2 f seed (by change 5600250≤f.WF; omega) (by change f.WF≤5608441; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan261 _ _ _ gapPlan261_q1 f seed (by change 5608442≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan261 _ _ _ gapPlan261_q2 f seed (by change 5608442≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5624825 : f.WF≤5624825
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan262 _ _ _ gapPlan262_q1 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5624825; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan262 _ _ _ gapPlan262_q2 f seed (by change 5616634≤f.WF; omega) (by change f.WF≤5624825; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan263 _ _ _ gapPlan263_q1 f seed (by change 5624826≤f.WF; omega) (by change f.WF≤5633017; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan263 _ _ _ gapPlan263_q2 f seed (by change 5624826≤f.WF; omega) (by change f.WF≤5633017; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5665785 : f.WF≤5665785
    ·
      by_cases split5649401 : f.WF≤5649401
      ·
        by_cases split5641209 : f.WF≤5641209
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan264 _ _ _ gapPlan264_q1 f seed (by change 5633018≤f.WF; omega) (by change f.WF≤5641209; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan264 _ _ _ gapPlan264_q2 f seed (by change 5633018≤f.WF; omega) (by change f.WF≤5641209; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan265 _ _ _ gapPlan265_q1 f seed (by change 5641210≤f.WF; omega) (by change f.WF≤5649401; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan265 _ _ _ gapPlan265_q2 f seed (by change 5641210≤f.WF; omega) (by change f.WF≤5649401; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5657593 : f.WF≤5657593
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan266 _ _ _ gapPlan266_q1 f seed (by change 5649402≤f.WF; omega) (by change f.WF≤5657593; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan266 _ _ _ gapPlan266_q2 f seed (by change 5649402≤f.WF; omega) (by change f.WF≤5657593; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan267 _ _ _ gapPlan267_q1 f seed (by change 5657594≤f.WF; omega) (by change f.WF≤5665785; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan267 _ _ _ gapPlan267_q2 f seed (by change 5657594≤f.WF; omega) (by change f.WF≤5665785; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5682169 : f.WF≤5682169
      ·
        by_cases split5673977 : f.WF≤5673977
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan268 _ _ _ gapPlan268_q1 f seed (by change 5665786≤f.WF; omega) (by change f.WF≤5673977; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan268 _ _ _ gapPlan268_q2 f seed (by change 5665786≤f.WF; omega) (by change f.WF≤5673977; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan269 _ _ _ gapPlan269_q1 f seed (by change 5673978≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan269 _ _ _ gapPlan269_q2 f seed (by change 5673978≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5690361 : f.WF≤5690361
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan270 _ _ _ gapPlan270_q1 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5690361; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan270 _ _ _ gapPlan270_q2 f seed (by change 5682170≤f.WF; omega) (by change f.WF≤5690361; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan271 _ _ _ gapPlan271_q1 f seed (by change 5690362≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan271 _ _ _ gapPlan271_q2 f seed (by change 5690362≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R2S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5567482 ≤ f.WF) (high : f.WF ≤ 5698553)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5633017 : f.WF≤5633017
  ·
    by_cases split5600249 : f.WF≤5600249
    ·
      by_cases split5583865 : f.WF≤5583865
      ·
        by_cases split5575673 : f.WF≤5575673
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan256 _ _ gapPlan256_q1 (by decide) f lift seed (by change 5567482≤f.WF; omega) (by change f.WF≤5575673; omega) ncap S Az deg onF many agree forced gap).trans gapPlan256_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan257 _ _ gapPlan257_q1 (by decide) f lift seed (by change 5575674≤f.WF; omega) (by change f.WF≤5583865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan257_deg
      ·
        by_cases split5592057 : f.WF≤5592057
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan258 _ _ gapPlan258_q1 (by decide) f lift seed (by change 5583866≤f.WF; omega) (by change f.WF≤5592057; omega) ncap S Az deg onF many agree forced gap).trans gapPlan258_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan259 _ _ gapPlan259_q1 (by decide) f lift seed (by change 5592058≤f.WF; omega) (by change f.WF≤5600249; omega) ncap S Az deg onF many agree forced gap).trans gapPlan259_deg
    ·
      by_cases split5616633 : f.WF≤5616633
      ·
        by_cases split5608441 : f.WF≤5608441
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan260 _ _ gapPlan260_q1 (by decide) f lift seed (by change 5600250≤f.WF; omega) (by change f.WF≤5608441; omega) ncap S Az deg onF many agree forced gap).trans gapPlan260_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan261 _ _ gapPlan261_q1 (by decide) f lift seed (by change 5608442≤f.WF; omega) (by change f.WF≤5616633; omega) ncap S Az deg onF many agree forced gap).trans gapPlan261_deg
      ·
        by_cases split5624825 : f.WF≤5624825
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan262 _ _ gapPlan262_q1 (by decide) f lift seed (by change 5616634≤f.WF; omega) (by change f.WF≤5624825; omega) ncap S Az deg onF many agree forced gap).trans gapPlan262_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan263 _ _ gapPlan263_q1 (by decide) f lift seed (by change 5624826≤f.WF; omega) (by change f.WF≤5633017; omega) ncap S Az deg onF many agree forced gap).trans gapPlan263_deg
  ·
    by_cases split5665785 : f.WF≤5665785
    ·
      by_cases split5649401 : f.WF≤5649401
      ·
        by_cases split5641209 : f.WF≤5641209
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan264 _ _ gapPlan264_q1 (by decide) f lift seed (by change 5633018≤f.WF; omega) (by change f.WF≤5641209; omega) ncap S Az deg onF many agree forced gap).trans gapPlan264_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan265 _ _ gapPlan265_q1 (by decide) f lift seed (by change 5641210≤f.WF; omega) (by change f.WF≤5649401; omega) ncap S Az deg onF many agree forced gap).trans gapPlan265_deg
      ·
        by_cases split5657593 : f.WF≤5657593
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan266 _ _ gapPlan266_q1 (by decide) f lift seed (by change 5649402≤f.WF; omega) (by change f.WF≤5657593; omega) ncap S Az deg onF many agree forced gap).trans gapPlan266_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan267 _ _ gapPlan267_q1 (by decide) f lift seed (by change 5657594≤f.WF; omega) (by change f.WF≤5665785; omega) ncap S Az deg onF many agree forced gap).trans gapPlan267_deg
    ·
      by_cases split5682169 : f.WF≤5682169
      ·
        by_cases split5673977 : f.WF≤5673977
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan268 _ _ gapPlan268_q1 (by decide) f lift seed (by change 5665786≤f.WF; omega) (by change f.WF≤5673977; omega) ncap S Az deg onF many agree forced gap).trans gapPlan268_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan269 _ _ gapPlan269_q1 (by decide) f lift seed (by change 5673978≤f.WF; omega) (by change f.WF≤5682169; omega) ncap S Az deg onF many agree forced gap).trans gapPlan269_deg
      ·
        by_cases split5690361 : f.WF≤5690361
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan270 _ _ gapPlan270_q1 (by decide) f lift seed (by change 5682170≤f.WF; omega) (by change f.WF≤5690361; omega) ncap S Az deg onF many agree forced gap).trans gapPlan270_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan271 _ _ gapPlan271_q1 (by decide) f lift seed (by change 5690362≤f.WF; omega) (by change f.WF≤5698553; omega) ncap S Az deg onF many agree forced gap).trans gapPlan271_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
