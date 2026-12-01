import ProximityPrize.SubmissionBinaryLower.WideDenominatorProtocol6407
import ProximityPrize.SubmissionBinaryLower.ExteriorScalarSplit6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407PricedScalarProtocol

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6401FactorBound (G_val cLiftZ evalZContact_cLiftZ cLiftZ_natDegree)
open B6407HybridP64 (A linePow)
open B6407HardScalarResidual (fits)
open B6402MixedDegree B6407RectangularOrdinate B6407RectangularScalarBudget
open B6402PrimarySystem P64LineOrder B6402RegularSystem
open B6407AffineScalar B6407ScaledShearPullback
open B6407ScalarShell (LowFits SmallAlphabet)
open B6407ExteriorIncidence (LowFactorCap)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index



def StressProfile {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1) : Prop :=
  f.WF=5510000 ∧ (∀ i,f.k i=2) ∧
    219364<(denominator ((F₀.coeff 1).coeff 4)).natDegree ∧
    ∀ i,((F₀.coeff 1).coeff 4).eval (BinaryIRSProfile.domain i)≠0

private theorem denominator_dvd {L : Type*} [Field L] (a : L[X]) (an : a≠0) :
    denominator a∣a := by
  let g := EuclideanDomain.gcd a a.derivative
  have h : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have nz : g≠0 := fun z => an (by simpa [z] using h)
  have eq : g*denominator a=a := EuclideanDomain.mul_div_cancel' nz h
  exact ⟨g,eq.symm.trans (mul_comm _ _)⟩

private theorem reduced_le_weight {L : Type*} [Field L] (F : ContactPoly L)
    (w W : ℕ) (wt : wdeg w F≤W) (nz : (F.coeff 1).coeff 4≠0) :
    (denominator ((F.coeff 1).coeff 4)).natDegree+4*w+(w-1)≤W := by
  let a := (F.coeff 1).coeff 4
  have top : a.coeff a.natDegree≠0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  have e := (wdeg_le_iff w _ F).mp wt 1 4 a.natDegree top
  have le : (denominator a).natDegree≤a.natDegree := natDegree_le_of_dvd (denominator_dvd a nz) nz
  simpa only [one_mul] using (Nat.add_le_add_right (Nat.add_le_add_right le (4*w)) (w-1)).trans
    (by simpa only [one_mul] using e)

private theorem stress_weight_arithmetic (t : ℕ) (h : t+4*1048575+(1048575-1)≤5510000) :
    t≤267126 := by omega

theorem stress_denominator_interval {u : I→K} {F₀ : ContactPoly K} {f : Model u (fun _=>0) 1}
    (lift : f.F=cLiftZ F₀) (kind : StressProfile F₀ f) :
    let t := (denominator ((F₀.coeff 1).coeff 4)).natDegree
    219365≤t ∧ t≤267126 := by
  obtain ⟨wf,_,lower,reg⟩ := kind
  let a := (F₀.coeff 1).coeff 4
  have an : a≠0 := by
    intro e
    exact reg (0:I) (by change a.eval _=0; simp [e])
  have eq : wdeg wY F₀=5510000 := by rw [←lift_weight,←lift,f.fw,wf]
  exact ⟨lower,stress_weight_arithmetic _ (reduced_le_weight F₀ wY _ eq.le an)⟩

/-- The remaining high-denominator all-regular native scalar list. The count
uses the entire low-gap, strict-density, lower-fit shell on one factor. -/
def StressList : Prop :=
  ∀ (u : I→K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → StressProfile F₀ f →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) →
      S.card≤LowFactorCap

def OutsideStressScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ B6407SpatialStationary.SpatialStationary f →
    B6407ScalarShell.SmallAlphabet F₀ f → ¬B6407RegularMissProtocol.UniformEven F₀ f → ¬B6407UniformUpperScalar.UpperUniform f → ¬B6407AdaptiveScalar.Covered f → ¬B6407RectangularScalar.CappedRegular F₀ f → ¬SmallDenominator F₀ f → ¬B6407WideDenominatorProtocol.Covered F₀ f → ¬StressProfile F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (B6407ScalarConcentration.distant u anchor)).card≤578 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,B6407ScalarShell.LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) → False



private theorem strict_outside (rest : OutsideStressScalar)
    {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (lo : 5242874≤f.WF) (hi : (f.WF:ℚ)/wY<28/5)
    (res : resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0) (outside : ¬StressProfile F₀ f)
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

theorem strict_scalar (outside : OutsideStressScalar) (stress : StressList) :
    B6407Density.StrictScalarOnAt LowFactorCap LowFits := by
  intro u F₀ f lift lo hi res S deg many roots gap dense shell
  by_cases high : StressProfile F₀ f
  · exact stress u F₀ f lift high res S deg many shell roots gap dense
  · exact (strict_outside outside F₀ f lift lo hi res high S deg many roots gap dense shell).trans (by decide)

abbrev ListCap : ℕ := 2*(LowFactorCap+8320)+25+10000000

theorem scalar_list_of_strict (strict : B6407Density.StrictScalarOnAt LowFactorCap LowFits) :
    B6407Protocol.ScalarListBound ListCap := by
  intro u S agrees
  let low := S.filter (fun P => LowFits u P)
  let high := S.filter (fun P => ¬LowFits u P)
  have upper : high.card≤10000000 := B6407ScalarShell.high_list u high
    (fun P hP => (agrees P (Finset.mem_filter.mp hP).1).1)
    (fun P hP => Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
  have hard : B6407ScalarCases.HardListOnAt (LowFactorCap+8320) LowFits :=
    B6407HardScalarResidual.of_remainingOn_at
      (B6407Density.scalar_reductionOn_at (by decide) strict)
  have lower : low.card≤2*(LowFactorCap+8320)+25 :=
    B6407ScalarCases.scalar_of_hardOn_at (by decide) hard u low
      (fun P hP => agrees P (Finset.mem_filter.mp hP).1)
      (fun P hP => (Finset.mem_filter.mp hP).2)
  have cover : S⊆low∪high := by
    intro P hP
    by_cases h : LowFits u P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))

theorem protocol_of_strict (labels : B6407RectangularLabel.RemainingLabels)
    (scalar : B6407Density.StrictScalarOnAt LowFactorCap LowFits) :
    ProtocolClaim 6408 78705151 268435456 := by
  have label : B6407SpatialStationary.RemainingLabels :=
    B6407LabelAlphabet.labels_reduction (B6407RectangularLabel.labels_reduction labels)
  have strict : B6407Density.StrictLabels := B6407UniformProtocol.labels_reduction
    (B6407StationaryQuartic.labels_reduction (B6407SpatialStationary.labels_reduction label))
  have linear : B6407LinearSplit.HardLinear :=
    B6407HardFactorResidual.of_remaining (B6407Density.labels_reduction strict)
  have factors : B6407FactorAssembly.PositiveFactorCount := B6407FactorCases.positive
    (B6407LinearSplit.linear_of_hard linear) B6407QuadraticCase.quadratic
  exact B6407Protocol.protocolClaim6408_of_lineAndList
    (mcaCap:=18400000000000000000) (listCap:=ListCap)
    (by decide) (by decide) (B6407FactorAssembly.line_bound_of_factors factors) (scalar_list_of_strict scalar)

theorem protocol (labels : B6407RectangularLabel.RemainingLabels)
    (outside : OutsideStressScalar) (stress : StressList) :
    ProtocolClaim 6408 78705151 268435456 :=
  protocol_of_strict labels (strict_scalar outside stress)

end ProximityPrize.SubmissionBinaryLower.B6407PricedScalarProtocol
