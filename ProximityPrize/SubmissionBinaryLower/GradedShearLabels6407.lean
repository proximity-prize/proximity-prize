import ProximityPrize.SubmissionBinaryLower.GradedShearSmallBudget6407
import ProximityPrize.SubmissionBinaryLower.TotalDegreeLabel6407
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

/-- The checked conservative graded-shear branch for original labels. -/
def Covered {u₀ u₁ : I→K} {q : ℕ} (f : Model u₀ u₁ q) : Prop :=
  5510000≤f.WF ∧ (∀ i,f.k i=2) ∧
    (∀ i,evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0) ∧
    ∃ d : (Polynomial K)[X], IsReduced ((f.F.coeff 1).coeff 4) d ∧ d.natDegree≤44000

private theorem native_raw {u₀ u₁ : I→K} {q : ℕ}
    (hq : q=1 ∨ q=2) (f : Model u₀ u₁ q) (ht : mixed q f.F≤106*q) (kind : Covered f) :
    ∃ (Q : BiPoly (Polynomial K)) (E : Finset K), Q≠0 ∧ Q.natDegree≤297 ∧
      (∀ j a,((Q.coeff j).coeff a).natDegree≤smallSeed q+48*(106*q)) ∧ E.card≤2097152*(106*q) ∧
      ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
        (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
        evalContact (evalZContact f.F z) P=0 →
        smallWeight<2*((48-15)*Az.card+15*Fintype.card I) →
        BCHKSSubstitutionVanish.triEval Q z P=0 := by
  classical
  obtain ⟨wf,two,reg,a,red,t⟩ := kind
  have part := factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic a red
  have h : seedDegree a≤101*q := by have e := part.2.2; omega
  have bud : GradedSurplus I a f.F wY smallWeight 48 q (smallSeed q) (mixed q f.F) 48 15 105 :=
    small_surplus a f.F q hq BinaryLargeGap.index_card (f.fw.symm ▸ wf) t h ht
  have room : mixed q f.F≤smallSeed q := by unfold smallSeed; omega
  let y := linePow u₀ u₁ q
  have hy := B6407HybridP64.linePow_natDegree_le u₀ u₁ q
  have ord (i : I) : twOrdGE (localized (BinaryIRSProfile.domain i) (y i) f.fc) 2 := by
    rw [←two i]
    exact f.ord i
  have exactOrd (i : I) : ∃ p r,p+r=2 ∧ twCoeff (localized (BinaryIRSProfile.domain i) (y i) f.fc) p r≠0 := by
    rw [←two i]
    exact f.exactOrd i
  obtain ⟨u,v,proper,sourceCap,primary,tests⟩ :=
    interpolate_graded (w:=wY) (W:=smallWeight) (WF:=f.WF) (s:=48) (q:=q)
      (T:=smallSeed q) (H:=mixed q f.F) (m:=48) (b:=15) (J:=105) (by decide) (by decide) room BinaryIRSProfile.domain y hy
      f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted ord exactOrd a red.1 red.2.1 part.1 bud
  obtain ⟨Q,E,n,cap,seed,exc,all⟩ := equation_from_sheared_solution
    (w:=wY) (W:=smallWeight) (WF:=f.WF) (s:=48) (q:=q)
    (T:=smallSeed q) (H:=mixed q f.F) (m:=48) (b:=15) (J:=105) (by decide) (by decide) room (by decide)
    BinaryIRSProfile.domain y hy f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted
      (f.degree 0) f.quartic ord exactOrd reg a u v proper part.1.le sourceCap primary tests
  refine ⟨Q,E,n,cap,?_,?_,all⟩
  · intro j i
    exact (seed j i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 48 ht) _)
  · rw [BinaryLargeGap.index_card] at exc
    exact exc.trans (Nat.mul_le_mul_left _ ht)

private theorem price {q : ℕ} (hq : q=1 ∨ q=2) :
    max ((smallSeed q+48*(106*q):ℕ):ℚ)
      (B6407HybridP64.arklibBoundPowQ q 297 (smallSeed q+48*(106*q)))≤
    ((q*6000000000000000000-2097152*(106*q):ℕ):ℚ) := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem count_by_equation_budget {u₀ u₁ : I→K} {q yCap zCap eCap : ℕ} (hq : q=1 ∨ q=2)
    (Q : BiPoly (Polynomial K)) (E : Finset K)
    (proper : Q≠0) (cap : Q.natDegree≤yCap)
    (Zcap : ∀ j a,((Q.coeff j).coeff a).natDegree≤zCap)
    (Ebound : E.card≤eCap)
    (boundD : eCap≤q*6000000000000000000)
    (priceBound : max (zCap:ℚ) (B6407HybridP64.arklibBoundPowQ q yCap zCap)≤
       ((q*6000000000000000000-eCap:ℕ):ℚ))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
    (bad : ∀ z∈S,BadOn6407 u₀ u₁ (Az z)) : S.card≤q*6000000000000000000 := by
  classical
  let S₀ := S\E
  have back {z : K} (hz : z∈S₀) : z∈S := (Finset.mem_sdiff.mp hz).1
  have roots (z : K) (hz : z∈S₀) : BCHKSSubstitutionVanish.triEval Q z (P z)=0 :=
    root z (back hz) (Finset.mem_sdiff.mp hz).2
  have qpos : 1≤q := by clear * - hq; omega
  have ar := B6407HybridP64.card_le_of_biPoly_pow u₀ u₁ q qpos Q yCap zCap
    proper cap Zcap S₀ P Az (fun z hz => pd z (back hz)) roots (fun z hz => pa z (back hz))
    (fun z hz i hi => (agree z (back hz) i).mp hi) (fun z hz => bad z (back hz))
  have size := (Nat.cast_le (α:=ℚ)).mp (ar.trans priceBound)
  have cov := (Finset.card_le_card (show S⊆S₀∪E from by
    intro z hz
    by_cases h : z∈E
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩))).trans (Finset.card_union_le _ _)
  exact (cov.trans (Nat.add_le_add size Ebound)).trans (Nat.sub_add_cancel boundD).le

theorem retained_roots_budget {u₀ u₁ : I→K} {q W m b : ℕ}
    (F : ContactPoly (Polynomial K)) (Q : BiPoly (Polynomial K)) (E : Finset K)
    (all : ∀ z∉E,∀ P : K[X],∀ Az : Finset I,P.natDegree≤wY →
      (∀ i,i∈Az ↔ P.eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z) →
      evalContact (evalZContact F z) P=0 →
      W<2*((m-b)*Az.card+b*Fintype.card I) →
      BCHKSSubstitutionVanish.triEval Q z P=0)
    (load : W<2*((m-b)*A+b*2097152))
    (S : Finset K) (P : K→K[X]) (Az : K→Finset I)
    (pd : ∀ z∈S,(P z).natDegree≤wY)
    (root : ∀ z∈S,evalContact (evalZContact F z) (P z)=0)
    (pa : ∀ z∈S,A≤(Az z).card)
    (agree : ∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) :
    ∀ z∈S,z∉E → BCHKSSubstitutionVanish.triEval Q z (P z)=0 := by
  intro z hz no
  apply all z no (P z) (Az z) (pd z hz)
  · intro i; rw [eval_linePow]; exact agree z hz i
  · exact root z hz
  · rw [BinaryLargeGap.index_card,show N=2097152 from rfl]
    exact load.trans_le
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (m-b) (pa z hz)) _))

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
  exact count_by_equation_budget (u₀:=u₀) (u₁:=u₁) (q:=q) hq Q E proper cap Zcap
    ec budget (price hq) S P Az pd
    (retained_roots_budget (u₀:=u₀) (u₁:=u₁) (q:=q) (W:=smallWeight) (m:=48) (b:=15)
      f.F Q E all (by decide +kernel) S P Az pd root pa agree) pa agree bad


def RemainingLabels : Prop :=
  ∀ {u₀ u₁ : I→K} {q : ℕ}, q=1 ∨ q=2 → ∀ f : Model u₀ u₁ q,
    5242874≤f.WF → f.WF≤5540540 → wYZ q f.F≤1902 → mixed q f.F<40*q →
    B6407UniformProtocol.Outside f → B6407StationaryQuartic.Stationary f → ¬ B6407SpatialStationary.SpatialStationary f → B6407LabelAlphabet.charge f<36774 → ¬B6407RectangularLabel.CappedRegular f → ¬B6407TotalDegreeLabel.Covered f → ¬Covered f →
    ∀ (S : Finset K) (P : K → K[X]) (Az : K → Finset I),
      (∀ z∈S,(P z).natDegree≤wY) →
      (∀ z∈S,evalContact (evalZContact f.F z) (P z)=0) →
      (∀ z∈S,A≤(Az z).card) →
      (∀ z∈S,∀ i,i∈Az z ↔ (P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i) →
      (∀ z∈S,BadOn6407 u₀ u₁ (Az z)) →
      (∀ z∈S,B6401FactorBound.G_val f.WF f.k (Az z)<20972) →
      (∀ z∈S,2*(f.WF:ℤ)-6*wY+2<B6407Density.density f.k (Az z)) →
      S.card≤q*6000000000000000000

theorem labels_reduction (rest : RemainingLabels) : B6407TotalDegreeLabel.RemainingLabels := by
  intro u₀ u₁ q hq f lo hi seed' height outside stationary spatial charge notSquare notTotal S P Az deg van many agree bad gap dense
  by_cases kind : Covered f
  · exact labels_of_covered hq f (height.trans (by omega)) kind S P Az deg van many agree bad
  · exact rest hq f lo hi seed' height outside stationary spatial charge notSquare notTotal kind
      S P Az deg van many agree bad gap dense

theorem protocol (labels : RemainingLabels) :
    B6407RectangularLabel.RemainingLabels :=
  B6407TotalDegreeLabel.labels_reduction (labels_reduction labels)

end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
