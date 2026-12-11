import ProximityPrize.SubmissionBinaryLower.LargeGap6412ScalarExact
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
theorem OriginalBand2R0S02Labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2)
    (f : Model u₀ u₁ q) (seed : mixed q f.F≤40*q)
    (low : 5468154≤f.WF) (high : f.WF≤5498873)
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
  by_cases split5486585 : f.WF≤5486585
  ·
    by_cases split5478393 : f.WF≤5478393
    ·
      by_cases split5474297 : f.WF≤5474297
      ·
        by_cases split5472249 : f.WF≤5472249
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan141 _ _ _ gapPlan141_q1 f seed (by change 5468154≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan141 _ _ _ gapPlan141_q2 f seed (by change 5468154≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan142 _ _ _ gapPlan142_q1 f seed (by change 5472250≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan142 _ _ _ gapPlan142_q2 f seed (by change 5472250≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5476345 : f.WF≤5476345
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan143 _ _ _ gapPlan143_q1 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan143 _ _ _ gapPlan143_q2 f seed (by change 5474298≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan144 _ _ _ gapPlan144_q1 f seed (by change 5476346≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan144 _ _ _ gapPlan144_q2 f seed (by change 5476346≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5482489 : f.WF≤5482489
      ·
        by_cases split5480441 : f.WF≤5480441
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan145 _ _ _ gapPlan145_q1 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan145 _ _ _ gapPlan145_q2 f seed (by change 5478394≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan146 _ _ _ gapPlan146_q1 f seed (by change 5480442≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan146 _ _ _ gapPlan146_q2 f seed (by change 5480442≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5484537 : f.WF≤5484537
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan147 _ _ _ gapPlan147_q1 f seed (by change 5482490≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan147 _ _ _ gapPlan147_q2 f seed (by change 5482490≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan148 _ _ _ gapPlan148_q1 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan148 _ _ _ gapPlan148_q2 f seed (by change 5484538≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S P Az deg onF many agree bad forced gap
  ·
    by_cases split5494777 : f.WF≤5494777
    ·
      by_cases split5490681 : f.WF≤5490681
      ·
        by_cases split5488633 : f.WF≤5488633
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan149 _ _ _ gapPlan149_q1 f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5488633; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan149 _ _ _ gapPlan149_q2 f seed (by change 5486586≤f.WF; omega) (by change f.WF≤5488633; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan150 _ _ _ gapPlan150_q1 f seed (by change 5488634≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan150 _ _ _ gapPlan150_q2 f seed (by change 5488634≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5492729 : f.WF≤5492729
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan151 _ _ _ gapPlan151_q1 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan151 _ _ _ gapPlan151_q2 f seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan152 _ _ _ gapPlan152_q1 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan152 _ _ _ gapPlan152_q2 f seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S P Az deg onF many agree bad forced gap
    ·
      by_cases split5496825 : f.WF≤5496825
      ·
        by_cases split5495801 : f.WF≤5495801
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan153 _ _ _ gapPlan153_q1 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5495801; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan153 _ _ _ gapPlan153_q2 f seed (by change 5494778≤f.WF; omega) (by change f.WF≤5495801; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan154 _ _ _ gapPlan154_q1 f seed (by change 5495802≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan154 _ _ _ gapPlan154_q2 f seed (by change 5495802≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S P Az deg onF many agree bad forced gap
      ·
        by_cases split5497849 : f.WF≤5497849
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan155 _ _ _ gapPlan155_q1 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5497849; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan155 _ _ _ gapPlan155_q2 f seed (by change 5496826≤f.WF; omega) (by change f.WF≤5497849; omega) ncap S P Az deg onF many agree bad forced gap
        ·
          rcases hq with rfl|rfl
          · exact labels_of_ticket (Or.inl rfl) gapPlan156 _ _ _ gapPlan156_q1 f seed (by change 5497850≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
          · exact labels_of_ticket (Or.inr rfl) gapPlan156 _ _ _ gapPlan156_q2 f seed (by change 5497850≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S P Az deg onF many agree bad forced gap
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
theorem OriginalBand2R0S02Scalar {u : I → K} {F₀ : ContactPoly K}
    (f : Model u (fun _ => 0) 1) (lift : f.F = cLiftZ F₀) (seed : mixed 1 f.F ≤ 40 * 1)
    (low : 5468154 ≤ f.WF) (high : f.WF ≤ 5498873)
    (ncap : (Finset.univ.filter fun i => f.k i = 3).card ≤ 15940)
    (S : Finset (K[X])) (Az : K[X] → Finset I)
    (deg : ∀ P ∈ S, P.natDegree ≤ wY)
    (onF : ∀ P ∈ S, evalContact F₀ P = 0)
    (many : ∀ P ∈ S, 1481948 ≤ (Az P).card)
    (agree : ∀ P ∈ S, ∀ i ∈ Az P, P.eval (BinaryIRSProfile.domain i) = u i)
    (forced : ∀ P ∈ S, ∀ i, f.k i = 3 → i ∈ Az P)
    (gap : ∀ P ∈ S, 27000 ≤ G_val f.WF f.k (Az P)) :
    S.card ≤ 6118 := by
  by_cases split5486585 : f.WF≤5486585
  ·
    by_cases split5478393 : f.WF≤5478393
    ·
      by_cases split5474297 : f.WF≤5474297
      ·
        by_cases split5472249 : f.WF≤5472249
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan141 _ _ gapPlan141_q1 (by decide) f lift seed (by change 5468154≤f.WF; omega) (by change f.WF≤5472249; omega) ncap S Az deg onF many agree forced gap).trans gapPlan141_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan142 _ _ gapPlan142_q1 (by decide) f lift seed (by change 5472250≤f.WF; omega) (by change f.WF≤5474297; omega) ncap S Az deg onF many agree forced gap).trans gapPlan142_deg
      ·
        by_cases split5476345 : f.WF≤5476345
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan143 _ _ gapPlan143_q1 (by decide) f lift seed (by change 5474298≤f.WF; omega) (by change f.WF≤5476345; omega) ncap S Az deg onF many agree forced gap).trans gapPlan143_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan144 _ _ gapPlan144_q1 (by decide) f lift seed (by change 5476346≤f.WF; omega) (by change f.WF≤5478393; omega) ncap S Az deg onF many agree forced gap).trans gapPlan144_deg
    ·
      by_cases split5482489 : f.WF≤5482489
      ·
        by_cases split5480441 : f.WF≤5480441
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan145 _ _ gapPlan145_q1 (by decide) f lift seed (by change 5478394≤f.WF; omega) (by change f.WF≤5480441; omega) ncap S Az deg onF many agree forced gap).trans gapPlan145_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan146 _ _ gapPlan146_q1 (by decide) f lift seed (by change 5480442≤f.WF; omega) (by change f.WF≤5482489; omega) ncap S Az deg onF many agree forced gap).trans gapPlan146_deg
      ·
        by_cases split5484537 : f.WF≤5484537
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan147 _ _ gapPlan147_q1 (by decide) f lift seed (by change 5482490≤f.WF; omega) (by change f.WF≤5484537; omega) ncap S Az deg onF many agree forced gap).trans gapPlan147_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan148 _ _ gapPlan148_q1 (by decide) f lift seed (by change 5484538≤f.WF; omega) (by change f.WF≤5486585; omega) ncap S Az deg onF many agree forced gap).trans gapPlan148_deg
  ·
    by_cases split5494777 : f.WF≤5494777
    ·
      by_cases split5490681 : f.WF≤5490681
      ·
        by_cases split5488633 : f.WF≤5488633
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan149 _ _ gapPlan149_q1 (by decide) f lift seed (by change 5486586≤f.WF; omega) (by change f.WF≤5488633; omega) ncap S Az deg onF many agree forced gap).trans gapPlan149_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan150 _ _ gapPlan150_q1 (by decide) f lift seed (by change 5488634≤f.WF; omega) (by change f.WF≤5490681; omega) ncap S Az deg onF many agree forced gap).trans gapPlan150_deg
      ·
        by_cases split5492729 : f.WF≤5492729
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan151 _ _ gapPlan151_q1 (by decide) f lift seed (by change 5490682≤f.WF; omega) (by change f.WF≤5492729; omega) ncap S Az deg onF many agree forced gap).trans gapPlan151_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan152 _ _ gapPlan152_q1 (by decide) f lift seed (by change 5492730≤f.WF; omega) (by change f.WF≤5494777; omega) ncap S Az deg onF many agree forced gap).trans gapPlan152_deg
    ·
      by_cases split5496825 : f.WF≤5496825
      ·
        by_cases split5495801 : f.WF≤5495801
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan153 _ _ gapPlan153_q1 (by decide) f lift seed (by change 5494778≤f.WF; omega) (by change f.WF≤5495801; omega) ncap S Az deg onF many agree forced gap).trans gapPlan153_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan154 _ _ gapPlan154_q1 (by decide) f lift seed (by change 5495802≤f.WF; omega) (by change f.WF≤5496825; omega) ncap S Az deg onF many agree forced gap).trans gapPlan154_deg
      ·
        by_cases split5497849 : f.WF≤5497849
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan155 _ _ gapPlan155_q1 (by decide) f lift seed (by change 5496826≤f.WF; omega) (by change f.WF≤5497849; omega) ncap S Az deg onF many agree forced gap).trans gapPlan155_deg
        ·
          exact (B6412ExactScalar.scalar_of_ticket gapPlan156 _ _ gapPlan156_q1 (by decide) f lift seed (by change 5497850≤f.WF; omega) (by change f.WF≤5498873; omega) ncap S Az deg onF many agree forced gap).trans gapPlan156_deg
end ProximityPrize.SubmissionBinaryLower.B6412GapBank
