import ProximityPrize.SubmissionBinaryLower.ExteriorContactTransport6407
import ProximityPrize.SubmissionBinaryLower.PricedScalarProtocol6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6402HardFactor
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401FactorBound (G_val cLiftZ)
open B6407HardScalarResidual (fits)
open B6407HybridP64 (A)
open B6407PricedScalarProtocol (StressProfile StressList OutsideStressScalar)
open B6407ExteriorIncidence (highCells LowFactorCap)
open B6407ScalarShell (LowFits)
open B6407ScaledShearPullback (denominator)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
variable {L : Type} [Field L] [CharP L 2]

/-- The remaining common-exterior-site geometry for a nontrivial stress list.
The extension field can be chosen as the algebraic closure. -/
def GeometrySupply (ι : K→+*L) : Prop :=
  ∀ (u : I→K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → StressProfile F₀ f →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), 2≤S.card →
      (∀ P∈S,P.natDegree≤wY) → (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,LowFits u P) →
      (∀ P∈S,evalContact F₀ P=0) → (∀ P∈S,G_val f.WF f.k (fits u P)<20972) →
      (∀ P∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (fits u P)) →
      ∃ l h n r : ℕ, (l,h,n,r)∈highCells ∧
        l≤(denominator ((F₀.coeff 1).coeff 4)).natDegree ∧
        (denominator ((F₀.coeff 1).coeff 4)).natDegree≤h ∧
        ∃ (ξ : Fin n↪L) (v : Fin n→L), Nonempty (ExteriorSites ι u F₀ ξ v)

theorem list_of_native_sites {E : Type*} [Fintype E] (ι : K→+*L)
    {u : I→K} (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1)
    (lift : f.F=cLiftZ F₀) (weight : f.WF=5510000)
    (ξ : E↪L) (v : E→L) (sites : ExteriorSites ι u F₀ ξ v)
    {l h n r : ℕ} (row : (l,h,n,r)∈highCells) (nE : Fintype.card E=n)
    (hi : (denominator ((F₀.coeff 1).coeff 4)).natDegree≤h)
    (S : Finset (K[X])) (pd : ∀ P∈S,P.natDegree≤wY)
    (pa : ∀ P∈S,A≤(fits u P).card) (onF : ∀ P∈S,evalContact F₀ P=0) :
    S.card≤LowFactorCap := by
  have lift' : f.F=constLift F₀ := lift
  have lin : F₀.natDegree=1 := by
    rw [←mapCPoly_slope _ C_injective F₀,←lift']
    exact f.slope
  have wt : wdeg wY F₀=5510000 := by
    rw [←mapCPoly_weight _ C_injective wY F₀,←lift',f.fw]
    exact weight
  have inv : contactDeriv F₀=0 := by
    have e := congrArg (fun F => evalZContact F 0) f.invariant
    rw [lift',←mapCPoly_contact,constLift_spec] at e
    simpa [evalZContact] using e
  have quart : (F₀.coeff 1).natDegree=4 := by
    rw [←mapCPoly_coeff_degree _ C_injective F₀ 1,←lift']
    exact f.quartic
  have f0 : (F₀.coeff 0).natDegree≤5 := by
    rw [←mapCPoly_coeff_degree _ C_injective F₀ 0,←lift']
    exact f.degree 0
  exact list_of_exterior_cell_over ι u F₀ ξ v sites lin inv wt quart f0 row nE hi S pd pa onF

theorem stress_of_geometry (ι : K→+*L) (geometry : GeometrySupply ι) : StressList := by
  intro u F₀ f lift kind res S pd pa shell onF gap density
  by_cases small : S.card≤1
  · exact small.trans (by decide)
  obtain ⟨l,h,n,r,row,_,hi,ξ,v,⟨sites⟩⟩ := geometry u F₀ f lift kind res S
    (by omega) pd pa shell onF gap density
  exact list_of_native_sites ι F₀ f lift kind.1 ξ v sites row (Fintype.card_fin n) hi S pd pa onF


theorem protocol_of_exterior_geometry (ι : K→+*L) (geometry : GeometrySupply ι)
    (labels : B6407RectangularLabel.RemainingLabels) (otherScalar : OutsideStressScalar) :
    ProtocolClaim 6408 78705151 268435456 :=
  B6407PricedScalarProtocol.protocol labels otherScalar (stress_of_geometry ι geometry)

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
