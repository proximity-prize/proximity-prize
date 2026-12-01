import ProximityPrize.SubmissionBinaryLower.GradedShearWideBudget6407
import ProximityPrize.SubmissionBinaryLower.GradedShearLabels6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeMixedLabel6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6402MixedDegree B6402PrimarySystem P64LineOrder
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5800
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

/-- The checked exact graded-shear branch for original labels. -/
def WideCovered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  5510000≤f.WF ∧ (∀ i,f.k i=2) ∧
    (∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) ∧
    ∃ d : (Polynomial K)[X], IsReduced ((f.F.coeff 1).coeff 4) d ∧ d.natDegree≤200878

private theorem native_raw_wide {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F≤106*q) (kind : WideCovered f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤10923 ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤wideSeed q+646*(106*q)) ∧ E.card≤2097152*(106*q) ∧
      ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        evalContact (evalZContact f.F z) P=0 →
        wideWeight<2*((3125-234)*Az.card+234*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨wf,two,reg,a,red,t⟩ := kind
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic a red
  have bud : GradedSurplus I a f.F wY wideWeight 646 q (wideSeed q) (mixed q f.F) 3125 234 8339 :=
    wide_surplus a f.F q hq BinaryLargeGap.index_card (f.fw.symm ▸ wf) t part.2.2 ht
  have room : mixed q f.F≤wideSeed q := by unfold wideSeed; omega
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ p r,p+r=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) p r≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨u,v,proper,sourceCap,primary,tests⟩ :=
    interpolate_graded (w:=wY) (W:=wideWeight) (WF:=f.WF) (s:=646) (q:=q)
      (T:=wideSeed q) (H:=mixed q f.F) (m:=3125) (b:=234) (J:=8339) (by decide) (by decide) room BinaryIRSProfile.domain y hy
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted ord exactOrd a red.1 red.2.1 part.1 bud
  obtain ⟨Q,E,n,cap,seed,exc,all⟩ := equation_from_sheared_solution
    (w:=wY) (W:=wideWeight) (WF:=f.WF) (s:=646) (q:=q)
    (T:=wideSeed q) (H:=mixed q f.F) (m:=3125) (b:=234) (J:=8339) (by decide) (by decide) room (by decide)
    BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (f.degree 0) f.quartic ord exactOrd reg a u v proper part.1.le sourceCap primary tests
  refine ⟨Q,E,n,cap,?_,?_,all⟩
  · intro j i
    exact (seed j i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 646 ht) _)
  · rw [BinaryLargeGap.index_card] at exc
    exact exc.trans (Nat.mul_le_mul_left _ ht)

private theorem wide_price {q : ℕ} (hq : q=1 ∨ q=2) :
    max ((wideSeed q+646*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q 10923 (wideSeed q+646*(106*q)))≤
    ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem labels_of_wide_covered {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F<106*q) (kind : WideCovered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  obtain ⟨Q,E,proper,cap,Zcap,ec,all⟩ := native_raw_wide hq f ht.le kind
  have budget : 2097152*(106*q)≤q*6000000000000000000 := by
    rcases hq with rfl|rfl <;> decide +kernel
  exact count_by_equation_budget (u₀:=u₀) (u₁:=u₁) (q:=q) hq Q E proper cap Zcap
    ec budget (wide_price hq) S P Az pd
    (retained_roots_budget (u₀:=u₀) (u₁:=u₁) (q:=q) (W:=wideWeight) (m:=3125) (b:=234)
      f.F Q E all (by decide +kernel) S P Az pd root pa agree) pa agree bad





def CombinedRemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬WideCovered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem combined_labels_reduction (rest : CombinedRemainingLabels) :
    B6407TotalDegreeMixedLabel.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed' height outside stationary spatial charge notSquare notHigh notSmall
    S P Az deg van many agree bad gap dense
  by_cases kind : WideCovered f
  · exact labels_of_wide_covered hq f height kind S P Az deg van many agree bad
  · exact rest hq f lo hi seed' height outside stationary spatial charge notSquare notHigh kind
      S P Az deg van many agree bad gap dense

/-- The protocol retains the unconditional scalar bound and both the exact
graded shear and the unrestricted high-weight uniform label bounds. -/
theorem combined_protocol (labels : CombinedRemainingLabels) :
    ProtocolClaim 6408 78705151 268435456 :=
  B6407TotalDegreeMixedLabel.protocol (combined_labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
