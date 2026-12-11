import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank04
import ProximityPrize.SubmissionBinaryLower.LargeGap6412Bank05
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
theorem OriginalBand1R1S00Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5451258≤f.WF) (high : f.WF≤5454042)
    (ncap : (Finset.univ.filter fun i => f.k i=3).card≤15940)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (onF : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,1481948≤(Az z).card)
    (agree : ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (forced : ∀ z∈S,∀ i,f.k i=3 → i∈Az z)
    (gap : ∀ z∈S,20972≤B6401FactorBound.G_val f.WF f.k (Az z)) :
    S.card≤499990000000000000*q := by
  by_cases split5453049 : f.WF≤5453049
  ·
    by_cases split5452025 : f.WF≤5452025
    ·
      by_cases split5451513 : f.WF≤5451513
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan95 _ _ _ gapPlan95_q1 f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan95 _ _ _ gapPlan95_q2 f seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5451769 : f.WF≤5451769
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan96 _ _ _ gapPlan96_q1 f seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan96 _ _ _ gapPlan96_q2 f seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan97 _ _ _ gapPlan97_q1 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan97 _ _ _ gapPlan97_q2 f seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5452537 : f.WF≤5452537
      ·
        by_cases split5452281 : f.WF≤5452281
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan98 _ _ _ gapPlan98_q1 f seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan98 _ _ _ gapPlan98_q2 f seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan99 _ _ _ gapPlan99_q1 f seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan99 _ _ _ gapPlan99_q2 f seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5452793 : f.WF≤5452793
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan100 _ _ _ gapPlan100_q1 f seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan100 _ _ _ gapPlan100_q2 f seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan101 _ _ _ gapPlan101_q1 f seed (by change 5452794≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan101 _ _ _ gapPlan101_q2 f seed (by change 5452794≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5453561 : f.WF≤5453561
    ·
      by_cases split5453305 : f.WF≤5453305
      ·
        rcases hq with rfl|rfl
        · exact labels_of_ticket (Or.inl rfl) gapPlan102 _ _ _ gapPlan102_q1 f seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S P Az deg onF many agree bad forced gap
        · exact labels_of_ticket (Or.inr rfl) gapPlan102 _ _ _ gapPlan102_q2 f seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5453433 : f.WF≤5453433
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan103 _ _ _ gapPlan103_q1 f seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan103 _ _ _ gapPlan103_q2 f seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan104 _ _ _ gapPlan104_q1 f seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan104 _ _ _ gapPlan104_q2 f seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5453817 : f.WF≤5453817
      ·
        by_cases split5453689 : f.WF≤5453689
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan105 _ _ _ gapPlan105_q1 f seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan105 _ _ _ gapPlan105_q2 f seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan106 _ _ _ gapPlan106_q1 f seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan106 _ _ _ gapPlan106_q2 f seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5453930 : f.WF≤5453930
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan107 _ _ _ gapPlan107_q1 f seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan107 _ _ _ gapPlan107_q2 f seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan108 _ _ _ gapPlan108_q1 f seed (by change 5453931≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan108 _ _ _ gapPlan108_q2 f seed (by change 5453931≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand1R1S00Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5451258 ≤ f.WF) (high : f.WF ≤ 5454042)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 20972 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5453049 : f.WF≤5453049
  ·
    by_cases split5452025 : f.WF≤5452025
    ·
      by_cases split5451513 : f.WF≤5451513
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan95 _ _ gapPlan95_q1 (by decide) f lift seed (by change 5451258≤f.WF; omega) (by change f.WF≤5451513; omega) ncap S Az deg onF many agree forced gap).trans gapPlan95_deg
      ·
        by_cases split5451769 : f.WF≤5451769
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan96 _ _ gapPlan96_q1 (by decide) f lift seed (by change 5451514≤f.WF; omega) (by change f.WF≤5451769; omega) ncap S Az deg onF many agree forced gap).trans gapPlan96_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan97 _ _ gapPlan97_q1 (by decide) f lift seed (by change 5451770≤f.WF; omega) (by change f.WF≤5452025; omega) ncap S Az deg onF many agree forced gap).trans gapPlan97_deg
    ·
      by_cases split5452537 : f.WF≤5452537
      ·
        by_cases split5452281 : f.WF≤5452281
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan98 _ _ gapPlan98_q1 (by decide) f lift seed (by change 5452026≤f.WF; omega) (by change f.WF≤5452281; omega) ncap S Az deg onF many agree forced gap).trans gapPlan98_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan99 _ _ gapPlan99_q1 (by decide) f lift seed (by change 5452282≤f.WF; omega) (by change f.WF≤5452537; omega) ncap S Az deg onF many agree forced gap).trans gapPlan99_deg
      ·
        by_cases split5452793 : f.WF≤5452793
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan100 _ _ gapPlan100_q1 (by decide) f lift seed (by change 5452538≤f.WF; omega) (by change f.WF≤5452793; omega) ncap S Az deg onF many agree forced gap).trans gapPlan100_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan101 _ _ gapPlan101_q1 (by decide) f lift seed (by change 5452794≤f.WF; omega) (by change f.WF≤5453049; omega) ncap S Az deg onF many agree forced gap).trans gapPlan101_deg
  ·
    by_cases split5453561 : f.WF≤5453561
    ·
      by_cases split5453305 : f.WF≤5453305
      ·
        exact (B6412ExactScalar.scalar_of_ticket gapPlan102 _ _ gapPlan102_q1 (by decide) f lift seed (by change 5453050≤f.WF; omega) (by change f.WF≤5453305; omega) ncap S Az deg onF many agree forced gap).trans gapPlan102_deg
      ·
        by_cases split5453433 : f.WF≤5453433
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan103 _ _ gapPlan103_q1 (by decide) f lift seed (by change 5453306≤f.WF; omega) (by change f.WF≤5453433; omega) ncap S Az deg onF many agree forced gap).trans gapPlan103_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan104 _ _ gapPlan104_q1 (by decide) f lift seed (by change 5453434≤f.WF; omega) (by change f.WF≤5453561; omega) ncap S Az deg onF many agree forced gap).trans gapPlan104_deg
    ·
      by_cases split5453817 : f.WF≤5453817
      ·
        by_cases split5453689 : f.WF≤5453689
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan105 _ _ gapPlan105_q1 (by decide) f lift seed (by change 5453562≤f.WF; omega) (by change f.WF≤5453689; omega) ncap S Az deg onF many agree forced gap).trans gapPlan105_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan106 _ _ gapPlan106_q1 (by decide) f lift seed (by change 5453690≤f.WF; omega) (by change f.WF≤5453817; omega) ncap S Az deg onF many agree forced gap).trans gapPlan106_deg
      ·
        by_cases split5453930 : f.WF≤5453930
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan107 _ _ gapPlan107_q1 (by decide) f lift seed (by change 5453818≤f.WF; omega) (by change f.WF≤5453930; omega) ncap S Az deg onF many agree forced gap).trans gapPlan107_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan108 _ _ gapPlan108_q1 (by decide) f lift seed (by change 5453931≤f.WF; omega) (by change f.WF≤5454042; omega) ncap S Az deg onF many agree forced gap).trans gapPlan108_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
