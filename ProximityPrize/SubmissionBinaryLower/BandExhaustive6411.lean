import ProximityPrize.SubmissionBinaryLower.H16JointFailure6412
import ProximityPrize.SubmissionBinaryLower.BandCompletePayment6411
import ProximityPrize.SubmissionBinaryLower.BandScalarNativePayment6411
namespace ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407Table4Common
open B6401FactorBound (G_val cLiftZ)
open B6407HybridP64 (A BadOn6407)
open B6407NativeLabelAssembly B6407MixedTotal
open B6407HardScalarResidual (fits)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

theorem labels {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (lo : 5420101≤f.WF) (hi : f.WF<5872020) (seed : wYZ q f.F≤1902) (ht : mixed q f.F<40*q)
    (chg : B6407LabelAlphabet.charge f≤63426)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (deg : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (many : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z))
    (gap : ∀ z∈S,20972≤G_val f.WF f.k (Az z) ∧ G_val f.WF f.k (Az z)≤32799)
    (jointFail : f.WF≤5540540 → B6412JointH16Total.Failed f ∧ B6407H16Total.Failed f)
    (gapNarrow : f.WF≤5470000 → ∀ z∈S, G_val f.WF f.k (Az z)≤26999) :
    S.card≤858115768432620000*q := by
  classical
  have mt : mixed q f.F≤106*q := by omega
  by_cases u : Upper f
  · have b := B6410Band1b.labels hq f mt lo hi u chg S P Az deg van many agree bad (fun z h => ⟨(gap z h).1,(gap z h).2.trans (by decide)⟩) gapNarrow
    omega
  by_cases m : f.WF≤5528231 ∧ Mid f
  · have b := B6410Band1Mid.labels hq f mt lo m.1 m.2 chg S P Az deg van many agree bad gap
    omega
  obtain ⟨E,ec,supply⟩ := retained_supply hq f (by omega) hi.le seed mt S P Az deg van many agree
  have subset : S\E⊆S := Finset.sdiff_subset
  have pay := payment hq f lo seed ht chg m u (S\E) P Az supply (fun z h => gap z (subset h)) jointFail (fun small z h => gapNarrow small z (subset h))
  have card := card_le_of_family_payment hq pay (fun z h => deg z (subset h)) (fun z h => many z (subset h))
    (fun z h => agree z (subset h)) (fun z h => bad z (subset h))
  have cov := Finset.card_le_card_sdiff_add_card (s:=S) (t:=E)
  omega

theorem scalar {u : I→K} {F₀ : ContactPoly K} (f : Model u (fun _ => 0) 1) (lift : f.F=cLiftZ F₀)
    (lo : 5420101≤f.WF) (hi : f.WF<5872020) (seed : wYZ 1 f.F≤1902) (ht : mixed 1 f.F<40)
    (chg : B6407LabelAlphabet.charge f≤63426)
    (S : Finset (K[X])) (deg : ∀ P∈S,P.natDegree≤wY)
    (onF : ∀ P∈S,evalContact F₀ P=0) (many : ∀ P∈S,A≤(fits u P).card)
    (forced : ∀ P∈S,three f⊆fits u P)
    (gap : ∀ P∈S,20972≤G_val f.WF f.k (fits u P) ∧ G_val f.WF f.k (fits u P)≤32799)
    (jointFail : f.WF≤5540540 → B6412JointH16Total.Failed f ∧ B6407H16Total.Failed f)
    (gapNarrow : f.WF≤5470000 → ∀ z∈S, G_val f.WF f.k (fits u z)≤26999) :
    S.card≤811576843262 := by
  classical
  have mt : mixed 1 f.F≤106*1 := by omega
  by_cases up : Upper f
  · have b := B6410Band1b.scalar f lift mt lo hi up chg S deg onF many forced (fun z h => ⟨(gap z h).1,(gap z h).2.trans (by decide)⟩) gapNarrow
    omega
  by_cases m : f.WF≤5528231 ∧ Mid f
  · have b := B6410Band1Mid.scalar f lift mt lo m.1 m.2 chg S deg onF many gap
    omega
  have b := B6411BandScalarNative.scalar_of_native_payment f lift (by omega) hi.le seed mt S deg onF many
  have paid : S.card≤811576843261 := by
    apply b
    intro labels pmap inside supply
    exact payment (Or.inl rfl) f lo seed ht chg m up labels pmap (fun z => fits u (pmap z)) supply
      (fun z h => gap _ (inside z h)) jointFail (fun small z h => gapNarrow small _ (inside z h))
  omega
end ProximityPrize.SubmissionBinaryLower.B6411FullBandNative
