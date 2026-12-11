import ProximityPrize.SubmissionBinaryLower.UniformFamily6407
import ProximityPrize.SubmissionBinaryLower.StrictDensity6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407UniformProtocol
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6407HybridP64 (A BadOn6407)
open B6401FactorBound (G_val cLiftZ)
open B6402HardFactor B6402MixedDegree B6407Density

set_option autoImplicit false

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def Outside {u₀ u₁ : I → K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  ¬(f.WF=5504986 ∧ ∀ i,f.k i=2)

def OutsideStrictLabels : Prop :=
  ∀ {u₀ u₁ : I → K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1902 → mixed q f.F<106*q → Outside f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,G_val f.WF f.k (Az z)<23000) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (Az z)) →
      S.card≤q*6000000000000000000

def OutsideStrictScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 → Outside f →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤wY) →
      (∀ P∈S,A≤(B6407HardScalarResidual.fits u P).card) →
      (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (B6407HardScalarResidual.fits u P)<23000) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<density f.k (B6407HardScalarResidual.fits u P)) →
      S.card≤91680

private theorem budget {q : ℕ} (hq : q=1 ∨ q=2) : 19020≤q*6000000000000000000 := by
  rcases hq with rfl | rfl <;> decide

theorem labels_reduction (rest : OutsideStrictLabels) : StrictLabels := by
  intro u₀ u₁ q hq f lo hi seed h S P Az deg van many agree bad gap dense
  classical
  by_cases profile : f.WF=5504986 ∧ ∀ i,f.k i=2
  · exact (B6407UniformFamily.labels_at_weight f profile.2 profile.1 seed S P Az deg many
      (fun z hz i hi => (agree z hz i).mp hi) van).trans (budget hq)
  · exact rest hq f lo hi seed h profile S P Az deg van many agree bad gap dense

theorem scalar_reduction (rest : OutsideStrictScalar) : StrictScalar := by
  intro u F₀ f lift lo hi res S deg many onF gap dense
  classical
  by_cases profile : f.WF=5504986 ∧ ∀ i,f.k i=2
  · have h := B6407UniformFamily.scalar_empty_at_weight F₀ f lift profile.2 profile.1 res S deg many onF
    rw [h,Finset.card_empty]
    decide
  · exact rest u F₀ f lift lo hi res profile S deg many onF gap dense


end ProximityPrize.SubmissionBinaryLower.B6407UniformProtocol
