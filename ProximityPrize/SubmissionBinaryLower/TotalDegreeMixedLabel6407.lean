import ProximityPrize.SubmissionBinaryLower.TotalDegreeLabelBudget6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeMixedEquation6407
import ProximityPrize.SubmissionBinaryLower.GradedShearLabels6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegreeMixedLabel

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6402HardFactor
open B6407HybridP64 (A BadOn6407 linePow eval_linePow)
open B6402MixedDegree B6407TotalDegree B6402InterpolationPrice
open B6402PrimarySystem P64LineOrder
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index



/-- The upper-weight uniformly order-two branch, with arbitrary regular
and exceptional slope fibres. -/
def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  factorMin≤f.WF ∧ ∀ i,f.k i=2

private theorem exception_fee (q H : ℕ) (hq : q=1 ∨ q=2) (ht : H≤106*q) :
    exceptionalCost 715 103*(seed q+1+(11447+16*103+2)*H)≤
    regularCost 11217 715 4006 103*(seed q+715*H+1) := by
  rcases hq with rfl|rfl <;> norm_num [exceptionalCost,regularCost,seed] at ht ⊢ <;> omega

private theorem room (q H : ℕ) (hq : q=1 ∨ q=2) (hi : H≤106*q) :
    H≤seed q ∧ q*11217≤seed q+1 ∧ q*11212≤seed q-H+1 ∧
       q*(715+2*4006)≤seed q+1 ∧ q*(714+2*4004)≤seed q-H+1 := by
  rcases hq with rfl|rfl <;> simp [seed] <;> omega

private theorem mixed_lower {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) :
    5*q≤mixed q f.F := by
  let a := (f.F.coeff 1).coeff 4
  have ne : a≠0 := by
    change (f.F.coeff 1).coeff 4≠0
    rw [←f.quartic,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    have eq := f.quartic
    rw [z,natDegree_zero] at eq
    exact (by decide : (0:ℕ)≠4) eq
  have h := (mixed_le_iff q (mixed q f.F) f.F).mp le_rfl 1 4 a.natDegree
    (leadingCoeff_ne_zero.mpr ne)
  omega

private theorem native_raw {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F≤106*q) (kind : Covered f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤14077 ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤seed q+715*(106*q)) ∧ E.card≤2097152*(106*q) ∧
      ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        evalContact (evalZContact f.F z) P=0 →
        W0<2*((4006-103)*Az.card+103*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨wf,two⟩ := kind
  let H := mixed q f.F
  let T := seed q
  obtain ⟨htT,rs,rc,rp,ra⟩ := room q H hq ht
  have hT : totalDegree f.F=5 := slope_one_quartic f.F f.slope (f.degree 0) f.quartic
  have bud : TotalSurplus («I»:=I) f.F wY W0 715 q T H 4006 103 11217 := by
    apply budget_of_arithmetic f.F _ _ factorMin _ _ _ _ _ _ _
      (by decide) (by decide) (by decide) f.slope hT (f.fw.symm ▸ wf) rfl
      rs rc rp ra
    rw [BinaryLargeGap.index_card]
    exact actual_arithmetic q H hq (mixed_lower f) ht
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ a b,a+b=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) a b≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨Q,E,proper,qdeg,qSeed,exc,all⟩ := mixed_total_equation
    (w:=wY) (W:=W0) (WF:=f.WF) (s:=715) (q:=q) (T:=T) (H:=H) (m:=4006) (b:=103) (J:=11217) (JB:=11447)
    (by decide) (by decide) htT (by decide) (by decide) (by decide) (by decide) (by decide) BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl
    f.irreducible f.slope f.invariant f.lifted f.degree f.quartic ord exactOrd (exception_fee q H hq ht) bud
  have zdeg (j a : ℕ) : ((Q.coeff j).coeff a).natDegree≤seed q+715*(106*q) :=
    (qSeed j a).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 715 ht) T)
  have ex : E.card≤2097152*(106*q) := by
    rw [BinaryLargeGap.index_card] at exc
    exact exc.trans (Nat.mul_le_mul_left _ ht)
  exact ⟨Q,E,proper,qdeg,zdeg,ex,all⟩

private theorem price {q : ℕ} (hq : q=1 ∨ q=2) :
    max ((seed q+715*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q 14077 (seed q+715*(106*q)))≤
    ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem labels_of_covered {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F<106*q) (kind : Covered f)
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,evalContact (evalZContact f.F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  obtain ⟨Q,E,proper,cap,Zcap,ec,all⟩ := native_raw hq f ht.le kind
  have budget : 2097152*(106*q)≤q*6000000000000000000 := by
    rcases hq with rfl|rfl <;> decide +kernel
  exact B6407GradedShear.count_by_equation_budget (u₀:=u₀) (u₁:=u₁) (q:=q) hq Q E proper cap Zcap
    ec budget (price hq) S P Az pd
    (B6407GradedShear.retained_roots_budget (u₀:=u₀) (u₁:=u₁) (q:=q) (W:=W0) (m:=4006) (b:=103)
      f.F Q E all (by decide +kernel) S P Az pd root pa agree) pa agree bad


def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF<5872020 → wYZ q f.F≤1755 → mixed q f.F<106*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<30000 → ¬B6407RectangularLabel.CappedRegular f → ¬Covered f → ¬B6407GradedShear.Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407GradedShear.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed' height outside stationary spatial charge notSquare notTotal notShear S P Az deg van many agree bad gap dense
  by_cases kind : Covered f
  · exact labels_of_covered hq f height kind S P Az deg van many agree bad
  · exact rest hq f lo hi seed' height outside stationary spatial charge notSquare kind notShear
      S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) :
    ProtocolClaim 6407 78694863 268435456 :=
  B6407GradedShear.protocol (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegreeMixedLabel
