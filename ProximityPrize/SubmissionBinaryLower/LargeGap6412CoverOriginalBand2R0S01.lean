import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank06
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank07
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
theorem OriginalBand2R0S01Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5373946≤f.WF) (high : f.WF≤5468153)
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
  by_cases split5435385 : f.WF≤5435385
  ·
    by_cases split5406713 : f.WF≤5406713
    ·
      by_cases split5390329 : f.WF≤5390329
      ·
        by_cases split5382137 : f.WF≤5382137
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan125 _ _ _ gapPlan125_q1 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan125 _ _ _ gapPlan125_q2 f seed (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan126 _ _ _ gapPlan126_q1 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan126 _ _ _ gapPlan126_q2 f seed (by change 5382138≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5398521 : f.WF≤5398521
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan127 _ _ _ gapPlan127_q1 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan127 _ _ _ gapPlan127_q2 f seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan128 _ _ _ gapPlan128_q1 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan128 _ _ _ gapPlan128_q2 f seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5423097 : f.WF≤5423097
      ·
        by_cases split5414905 : f.WF≤5414905
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan129 _ _ _ gapPlan129_q1 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan129 _ _ _ gapPlan129_q2 f seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan130 _ _ _ gapPlan130_q1 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan130 _ _ _ gapPlan130_q2 f seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5431289 : f.WF≤5431289
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan131 _ _ _ gapPlan131_q1 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan131 _ _ _ gapPlan131_q2 f seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan132 _ _ _ gapPlan132_q1 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan132 _ _ _ gapPlan132_q2 f seed (by change 5431290≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5451769 : f.WF≤5451769
    ·
      by_cases split5443577 : f.WF≤5443577
      ·
        by_cases split5439481 : f.WF≤5439481
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan133 _ _ _ gapPlan133_q1 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan133 _ _ _ gapPlan133_q2 f seed (by change 5435386≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan134 _ _ _ gapPlan134_q1 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan134 _ _ _ gapPlan134_q2 f seed (by change 5439482≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5447673 : f.WF≤5447673
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan135 _ _ _ gapPlan135_q1 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan135 _ _ _ gapPlan135_q2 f seed (by change 5443578≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan136 _ _ _ gapPlan136_q1 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan136 _ _ _ gapPlan136_q2 f seed (by change 5447674≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5459961 : f.WF≤5459961
      ·
        by_cases split5455865 : f.WF≤5455865
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan137 _ _ _ gapPlan137_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan137 _ _ _ gapPlan137_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan138 _ _ _ gapPlan138_q1 f seed (by change 5455866≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan138 _ _ _ gapPlan138_q2 f seed (by change 5455866≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5464057 : f.WF≤5464057
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan139 _ _ _ gapPlan139_q1 f seed (by change 5459962≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan139 _ _ _ gapPlan139_q2 f seed (by change 5459962≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan140 _ _ _ gapPlan140_q1 f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan140 _ _ _ gapPlan140_q2 f seed (by change 5464058≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S01Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5373946 ≤ f.WF) (high : f.WF ≤ 5468153)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5435385 : f.WF≤5435385
  ·
    by_cases split5406713 : f.WF≤5406713
    ·
      by_cases split5390329 : f.WF≤5390329
      ·
        by_cases split5382137 : f.WF≤5382137
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan125 _ _ gapPlan125_q1 (by decide) f lift seed (by change 5373946≤f.WF; omega) (by change f.WF≤5382137; omega) ncap S Az deg onF many agree forced gap).trans gapPlan125_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan126 _ _ gapPlan126_q1 (by decide) f lift seed (by change 5382138≤f.WF; omega) (by change f.WF≤5390329; omega) ncap S Az deg onF many agree forced gap).trans gapPlan126_deg
      ·
        by_cases split5398521 : f.WF≤5398521
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan127 _ _ gapPlan127_q1 (by decide) f lift seed (by change 5390330≤f.WF; omega) (by change f.WF≤5398521; omega) ncap S Az deg onF many agree forced gap).trans gapPlan127_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan128 _ _ gapPlan128_q1 (by decide) f lift seed (by change 5398522≤f.WF; omega) (by change f.WF≤5406713; omega) ncap S Az deg onF many agree forced gap).trans gapPlan128_deg
    ·
      by_cases split5423097 : f.WF≤5423097
      ·
        by_cases split5414905 : f.WF≤5414905
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan129 _ _ gapPlan129_q1 (by decide) f lift seed (by change 5406714≤f.WF; omega) (by change f.WF≤5414905; omega) ncap S Az deg onF many agree forced gap).trans gapPlan129_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan130 _ _ gapPlan130_q1 (by decide) f lift seed (by change 5414906≤f.WF; omega) (by change f.WF≤5423097; omega) ncap S Az deg onF many agree forced gap).trans gapPlan130_deg
      ·
        by_cases split5431289 : f.WF≤5431289
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan131 _ _ gapPlan131_q1 (by decide) f lift seed (by change 5423098≤f.WF; omega) (by change f.WF≤5431289; omega) ncap S Az deg onF many agree forced gap).trans gapPlan131_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan132 _ _ gapPlan132_q1 (by decide) f lift seed (by change 5431290≤f.WF; omega) (by change f.WF≤5435385; omega) ncap S Az deg onF many agree forced gap).trans gapPlan132_deg
  ·
    by_cases split5451769 : f.WF≤5451769
    ·
      by_cases split5443577 : f.WF≤5443577
      ·
        by_cases split5439481 : f.WF≤5439481
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan133 _ _ gapPlan133_q1 (by decide) f lift seed (by change 5435386≤f.WF; omega) (by change f.WF≤5439481; omega) ncap S Az deg onF many agree forced gap).trans gapPlan133_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan134 _ _ gapPlan134_q1 (by decide) f lift seed (by change 5439482≤f.WF; omega) (by change f.WF≤5443577; omega) ncap S Az deg onF many agree forced gap).trans gapPlan134_deg
      ·
        by_cases split5447673 : f.WF≤5447673
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan135 _ _ gapPlan135_q1 (by decide) f lift seed (by change 5443578≤f.WF; omega) (by change f.WF≤5447673; omega) ncap S Az deg onF many agree forced gap).trans gapPlan135_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan136 _ _ gapPlan136_q1 (by decide) f lift seed (by change 5447674≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan136_deg
    ·
      by_cases split5459961 : f.WF≤5459961
      ·
        by_cases split5455865 : f.WF≤5455865
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan137 _ _ gapPlan137_q1 (by decide) f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5455865; omega) ncap S Az deg onF many agree forced gap).trans gapPlan137_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan138 _ _ gapPlan138_q1 (by decide) f lift seed (by change 5455866≤f.WF; omega) (by change f.WF≤5459961; omega) ncap S Az deg onF many agree forced gap).trans gapPlan138_deg
      ·
        by_cases split5464057 : f.WF≤5464057
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan139 _ _ gapPlan139_q1 (by decide) f lift seed (by change 5459962≤f.WF; omega) (by change f.WF≤5464057; omega) ncap S Az deg onF many agree forced gap).trans gapPlan139_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan140 _ _ gapPlan140_q1 (by decide) f lift seed (by change 5464058≤f.WF; omega) (by change f.WF≤5468153; omega) ncap S Az deg onF many agree forced gap).trans gapPlan140_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
