import ProximityPrize.SubmissionBinaryLower.PrefixUniformNative6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeLabel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformPrefixProtocol

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6402HardFactor
open B6401FactorBound (G_val cLiftZ)
open B6407HybridP64 (A)
open B6407HardScalarResidual (fits)
open B6407ScalarShell (LowFits SmallAlphabet)
open B6407AffineScalar (SmallDenominator list_of_small_denominator)
open B6407ExteriorIncidence (LowFactorCap)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def UniformRegular {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  (∀ i,f.k i=2) ∧ ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

def OutsideUniformScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬B6407UniformUpperScalar.UpperUniform f → ¬B6407AdaptiveScalar.Covered f → ¬B6407RectangularScalar.CappedRegular F₀ f → ¬SmallDenominator F₀ f → ¬B6407WideDenominatorProtocol.Covered F₀ f → ¬UniformRegular F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤578 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False



private theorem strict_outside (rest : OutsideUniformScalar)
    {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lo : 5242874≤f.WF) (hi : (f.WF:ℚ)/wY<28/5)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0) (outside : ¬UniformRegular F₀ f)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (many : ∀ P∈S,A≤(fits u P).card) (roots : ∀ P∈S,evalContact F₀ P=0)
    (gap : ∀ P∈S,G_val f.WF f.k (fits u P)<20972)
    (dense : ∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P))
    (shell : ∀ P∈S,LowFits u P) : S.card≤91680 := by
  by_cases profile : f.WF=5504986 ∧ ∀ i,f.k i=2
  · rw [B6407UniformFamily.scalar_empty_at_weight F₀ f lift profile.2 profile.1 res S deg many roots,
      Finset.card_empty]
    decide
  by_cases spatial : B6407SpatialStationary.SpatialStationary f
  · rw [B6407SpatialStationary.spatial_scalar_empty u F₀ f lift lo hi res spatial S deg many roots gap,
      Finset.card_empty]
    decide
  by_contra no
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 91681≤S.card by omega)
  have d P (h : P∈T) := deg P (sub h)
  have a P (h : P∈T) := many P (sub h)
  have r P (h : P∈T) := roots P (sub h)
  have sh P (h : P∈T) := shell P (sub h)
  obtain ⟨anchor,mem,close⟩ := B6407ScalarConcentration.native_anchor u T size d a
  by_cases even : B6407RegularMissProtocol.UniformEven F₀ f
  · exact B6407RegularMissProtocol.no_witness F₀ f lift lo res even anchor
      (d anchor mem) (a anchor mem) (sh anchor mem) (r anchor mem)
  by_cases upper : B6407UniformUpperScalar.UpperUniform f
  · have h := B6407UniformUpperScalar.upper_list F₀ f lift upper T d a r
    omega
  by_cases adaptive : B6407AdaptiveScalar.Covered f
  · have h := B6407AdaptiveScalar.list_of_covered F₀ f lift adaptive T d a r
    omega
  by_cases capped : B6407RectangularScalar.CappedRegular F₀ f
  · have h := B6407RectangularScalar.list_of_capped_regular F₀ f lift capped T d a r
    omega
  by_cases smallDen : SmallDenominator F₀ f
  · have h := list_of_small_denominator F₀ f lift smallDen T d a r
    omega
  by_cases wide : B6407WideDenominatorProtocol.Covered F₀ f
  · have h := B6407WideDenominatorProtocol.wide_list_of_degree F₀ f lift wide T d a r
    omega
  have abc : SmallAlphabet F₀ f := B6407ScalarAlphabetNative.native_exceptional_count f lift T size d a r
  exact rest u F₀ f lift lo hi res profile spatial abc even upper adaptive capped smallDen wide outside
    T anchor size mem close d a sh r (fun P h => gap P (sub h)) (fun P h => dense P (sub h))

theorem strict_scalar (outside : OutsideUniformScalar) :
    B6407Density.StrictScalarOnAt LowFactorCap LowFits := by
  intro u F₀ f lift lo hi res S deg many roots gap dense shell
  by_cases covered : UniformRegular F₀ f
  · exact (B6407Prefix.uniform_low_shell_all_weights F₀ f lift lo covered.1 covered.2
      res S deg (fun P hP => ⟨many P hP,Nat.le_of_lt_succ (shell P hP)⟩) roots).trans (by decide)
  · exact (strict_outside outside F₀ f lift lo hi res covered S deg many roots gap dense shell).trans (by decide)

theorem protocol (labels : B6407TotalDegreeLabel.RemainingLabels)
    (outside : OutsideUniformScalar) : ProtocolClaim 6408 78705151 268435456 :=
  B6407PricedScalarProtocol.protocol_of_strict (B6407TotalDegreeLabel.labels_reduction labels)
    (strict_scalar outside)

end ProximityPrize.SubmissionBinaryLower.B6407UniformPrefixProtocol
