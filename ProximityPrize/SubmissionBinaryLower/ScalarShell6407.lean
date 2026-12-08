import ProximityPrize.SubmissionBinaryLower.ScalarAlphabetNative6407
import ProximityPrize.SubmissionBinaryLower.GlobalHardScalar
import ProximityPrize.SubmissionBinaryLower.Every6402Bucket
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ScalarShell

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A)
open B6401FactorBound (G_val cLiftZ)
open B6407Density
open B6407HardScalarResidual (fits)
open B6407SpatialStationary (SpatialStationary)
open B6407ScalarConcentration (distant)
open B6407ScalarFibre (fibre)
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

abbrev LowFits (u : I→K) (P : K[X]) : Prop := (fits u P).card<1482750

private theorem bank : B6402CleanFamily.Bank := by
  intro i q h
  rcases h with rfl|rfl
  · exact Binary6402Dispatch.every_1 i
  · exact Binary6402Dispatch.every_2 i

/-- The already-certified whole 6402 scalar list pays for the upper-fit part
of every 6407 receiver list. -/
theorem high_list (u : I→K) (S : Finset (K[X]))
    (deg : ∀ P∈S,P.natDegree≤wY) (many : ∀ P∈S,1482750≤(fits u P).card) :
    S.card≤10000000 := by
  apply B6402ScalarCases.scalar_of_hard (B6402GlobalHardScalar.hard_scalar bank) u S
  intro P hP
  exact ⟨deg P hP,many P hP⟩

noncomputable def SmallAlphabet {u : I→K} (F₀ : ContactPoly K)
    (f : Model u (fun _=>0) 1) : Prop :=
  let E := Finset.univ.filter fun i : I =>
    f.k i=2 ∧ fibre (F₀.coeff 1) (BinaryIRSProfile.domain i)=0
  let B := Finset.univ.filter fun i : I => f.k i=3
  E.card+3*B.card≤32012

/-- The concentrated native scalar obligation on the inclusive fit shell
from 1,482,349 to 1,482,749. -/
def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → B6407UniformProtocol.Outside f → ¬ SpatialStationary f → SmallAlphabet F₀ f →
    ∀ (S : Finset (K[X])) (anchor : K[X]),
      S.card=91681 → anchor∈S → (S.filter (distant u anchor)).card≤660 →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (fits u P)) → False

private theorem strict_reduction (rest : RemainingScalar) : StrictScalarOn LowFits := by
  intro u F₀ f lift lo hi res S deg many roots gap dense shell
  classical
  by_cases profile : f.WF=5504986 ∧ ∀ i,f.k i=2
  · rw [B6407UniformFamily.scalar_empty_at_weight F₀ f lift profile.2 profile.1 res S deg many roots,
      Finset.card_empty]
    decide
  by_cases spatial : SpatialStationary f
  · rw [B6407SpatialStationary.spatial_scalar_empty u F₀ f lift lo hi res spatial S deg many roots gap,
      Finset.card_empty]
    decide
  by_contra no
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq (show 91681≤S.card by omega)
  have d P (h : P∈T) := deg P (sub h)
  have a P (h : P∈T) := many P (sub h)
  obtain ⟨anchor,member,count⟩ := B6407ScalarConcentration.native_anchor u T size d a
  have small : SmallAlphabet F₀ f := B6407ScalarAlphabetNative.native_exceptional_count f lift T size d a
    (fun P hp => roots P (sub hp))
  exact rest u F₀ f lift lo hi res profile spatial small T anchor size member count d a
    (fun P hp => shell P (sub hp)) (fun P hp => roots P (sub hp))
    (fun P hp => gap P (sub hp)) (fun P hp => dense P (sub hp))

private theorem hard_reduction (rest : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : B6407ScalarCases.HardListOn LowFits :=
  B6407HardScalarResidual.of_remainingOn (scalar_reductionOn (strict_reduction rest)) band1bS

theorem scalar_list (rest : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : B6407Protocol.ScalarListBound 20000000 := by
  intro u S agrees
  classical
  let low := S.filter (fun P => LowFits u P)
  let high := S.filter (fun P => ¬LowFits u P)
  have upper : high.card≤10000000 := high_list u high
    (fun P hP => (agrees P (Finset.mem_filter.mp hP).1).1)
    (fun P hP => Nat.le_of_not_gt (Finset.mem_filter.mp hP).2)
  have lower : low.card≤10000000 :=
    B6407ScalarCases.scalar_of_hardOn (hard_reduction rest band1bS) u low
      (fun P hP => agrees P (Finset.mem_filter.mp hP).1)
      (fun P hP => (Finset.mem_filter.mp hP).2)
  have cover : S⊆low∪high := by
    intro P hP
    by_cases h : LowFits u P
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add lower upper))

theorem protocol_on_shell (labels : B6407SpatialStationary.RemainingLabels)
    (band1b : B6407HardFactorResidual.Band1bLabels)
    (scalar : RemainingScalar) (band1bS : B6407HardScalarResidual.Band1bScalar) : ProtocolClaim 6408 78705137 268435456 := by
  have strict : StrictLabels := B6407UniformProtocol.labels_reduction
    (B6407StationaryQuartic.labels_reduction (B6407SpatialStationary.labels_reduction labels))
  have linear : B6407LinearSplit.HardLinear := B6407HardFactorResidual.of_remaining (B6407Density.labels_reduction strict) band1b
  have factors : B6407FactorAssembly.PositiveFactorCount := B6407FactorCases.positive
    (B6407LinearSplit.linear_of_hard linear) B6407QuadraticCase.quadratic
  exact B6407Protocol.protocolClaim6407_of_lineAndList (mcaCap:=18400000000000000000) (listCap:=20000000)
    (by decide) (by decide) (B6407FactorAssembly.line_bound_of_factors factors) (scalar_list scalar band1bS)

end ProximityPrize.SubmissionBinaryLower.B6407ScalarShell
