import ProximityPrize.SubmissionBinaryLower.HomogeneousScalar219364Budget6407
import ProximityPrize.SubmissionBinaryLower.SmallDenominatorProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407WideDenominatorProtocol

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder B6402RegularSystem
open B6407AffineScalar B6407HomogeneousScalar B6407ScaledShearPullback
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1200
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index


def Covered {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  f.WF=5510000 ∧ (∀ i,f.k i=2) ∧
    (denominator ((F₀.coeff 1).coeff 4)).natDegree≤219364 ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

theorem wide_list_of_degree {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (kind : Covered F₀ f)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (root : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤91630 := by
  obtain ⟨wf,two,degree,site⟩ := kind
  exact wide_list F₀ f lift wf two site (wide_budget _ degree) S pd pa root

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬B6407UniformUpperScalar.UpperUniform f → ¬B6407AdaptiveScalar.Covered f → ¬B6407RectangularScalar.CappedRegular F₀ f → ¬SmallDenominator F₀ f → ¬Covered F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤578 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False


theorem scalar_reduction (rest : RemainingScalar) : B6407SmallDenominatorProtocol.RemainingScalar := by
  intro u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive notCapped notSmall
    S anchor size mem near pd pa shell roots gap dense
  by_cases kind : Covered F₀ f
  · have bound := wide_list_of_degree F₀ f lift kind S pd pa roots
    omega
  · exact rest u F₀ f lift lo hi res outside spatial small notEven notUpper notAdaptive notCapped
      notSmall kind S anchor size mem near pd pa shell roots gap dense

theorem protocol (labels : B6407RectangularLabel.RemainingLabels) (scalar : RemainingScalar) :
    ProtocolClaim 6408 78705151 268435456 :=
  B6407SmallDenominatorProtocol.protocol labels (scalar_reduction scalar)

end ProximityPrize.SubmissionBinaryLower.B6407WideDenominatorProtocol
