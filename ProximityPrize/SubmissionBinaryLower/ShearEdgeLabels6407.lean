import ProximityPrize.SubmissionBinaryLower.ShearEdgeNumbers6407
import ProximityPrize.SubmissionBinaryLower.TangentCapture6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ShearEdge

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401ResLineOrd B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6407GradedShear P64LineOrder B6402PrimarySystem
open B6407HybridP64 (A BadOn6407)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  5510000≤f.WF ∧ (∀ i,f.k i=2) ∧
    (∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) ∧
    ∃ d : K[X][X],IsReduced ((f.F.coeff 1).coeff 4) d ∧ d.natDegree≤201005

private theorem price (q : ℕ) (hq : q=1 ∨ q=2) :
    max ((57714415*q+612*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q (7794+4*612) (57714415*q+612*(106*q)))≤
      ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl
  · calc
      _ ≤ ((5999733052729728600-2097152*106:ℕ):ℚ) := by decide +kernel
      _ ≤ _ := by decide +kernel
  · calc
      _ ≤ ((11999466105459457200-2097152*212:ℕ):ℚ) := by decide +kernel
      _ ≤ _ := by decide +kernel

theorem labels_of_covered {u₀ u₁ : I→K} {q : ℕ} (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q)
    (ht : mixed q f.F<106*q) (kind : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (van : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  obtain ⟨lower,two,reg,d,red,td⟩ := kind
  have floor₀ := (factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
  have floor : 5*q+seedDegree d≤mixed q f.F := by omega
  have ceil : seedDegree d≤101*q := by omega
  have w : wY=1048575 := rfl
  have budget : GradedSurplus I d f.F wY 8924972267 612 q (57714415*q) (mixed q f.F) 2920 218 7794 := by
    apply surplus_of_endpoint d f.F wY 8924972267 5510000 612 q (57714415*q) 2920 218 7794 201005
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (f.fw.symm ▸ lower) td (by decide) (by omega) floor
      (by omega) (by omega) (by omega) (by omega)
    rw [BinaryLargeGap.index_card,show N=2097152 from rfl,w]
    exact edge_endpoint q (mixed q f.F) (seedDegree d) hq ht.le floor
  exact B6407ZeroMiddle.labels_of_ticket hq f ht.le two reg d red 8924972267 612
    (57714415*q) 2920 218 7794 (by decide) (by omega) (by decide) budget
    (by decide +kernel) (price q hq) S P Az pd van pa agree bad

def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeMixedLabel.Covered f → ¬B6407GradedShear.WideCovered f → ¬B6407ZeroMiddle.FullCovered f → ¬B6407QuarticPencil.Covered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407QuarticPencil.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
    notPencil S P Az deg van many agree bad gap dense
  by_cases cut : Covered f
  · exact labels_of_covered hq f ht cut S P Az deg van many agree bad
  · exact rest hq f lo hi seed ht outside stationary spatial charge notSquare notHigh notWide notZero
      notPencil cut S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) : ProtocolClaim 6407 78694863 268435456 :=
  B6407QuarticPencil.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407ShearEdge
