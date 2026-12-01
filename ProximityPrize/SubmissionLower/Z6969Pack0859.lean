import ProximityPrize.SubmissionLower.Z6969Pack0836
import ProximityPrize.SubmissionLower.Z6969Pack0837
import ProximityPrize.SubmissionLower.FrontBranch3
import ProximityPrize.SubmissionLower.Z6969Pack0832
import ProximityPrize.SubmissionLower.Z6969Pack0850
import ProximityPrize.SubmissionLower.Z6969Pack0851
import ProximityPrize.SubmissionLower.Z6969Pack0795
import ProximityPrize.SubmissionLower.Z6969Pack0838
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ProximityPrize.SubmissionLower.Z6970H2307SlopeShape
import ProximityPrize.SubmissionLower.Shared50OrderDivision
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import ProximityPrize.SubmissionLower.Z6970H2307GateDispatchData
import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
import ProximityPrize.SubmissionLower.R6960Front6960Rank2

section ZMerged_Z6969Pack0854
set_option Elab.async false

-- merged module Z6969Pack0853
section Merged_Z6969Pack0853

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Low6969GateTilted
section Z6969Source2413
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateComparison
section Merged_Low6969GateComparison

set_option autoImplicit false
set_option Elab.async false

namespace Low6969Gate
noncomputable section

open K1_13 (Row)
open K1_13_6 (GeoJets toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (sectionIdeal cylinder oldEmbedding OfDim LengthAt)
open K1_13_6_2_4_4 (cylinder_regular cylinder_dimension cylinder_minimal cylinder_length)

theorem pair_regular₂ {F G : GeoJets} (hrel : IsRelPrime F G) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {F}) G) := by
  apply (isLeftRegular_iff_right_eq_zero_of_mul).mpr
  intro x hx
  obtain ⟨D, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left hx))

theorem cylinder_comparison₂ (f Q : Row 4) (hF : toGeneric f ≠ 0)
    (hrel : IsRelPrime (toGeneric f) (toGeneric Q)) :
    let A := sectionIdeal ⊥ (oldEmbedding (toGeneric f))
    let J := sectionIdeal A (oldEmbedding (toGeneric Q))
    IsLeftRegular (Ideal.Quotient.mk A (oldEmbedding (toGeneric Q))) ∧
    ∀ P : Ideal GeoJets, ∀ h : (intersectionIdeal f Q).IsMinimalPrime P,
      OfDim (cylinder P) 3 ∧
        ∃ hc : J.IsMinimalPrime (cylinder P),
          cycleLength (intersectionIdeal f Q) P h.isPrime ≤ LengthAt J (cylinder P) hc.isPrime := by
  let F : Ideal GeoJets := Ideal.span {toGeneric f}
  have hA : sectionIdeal ⊥ (oldEmbedding (toGeneric f)) = cylinder F := by
    simp [sectionIdeal, cylinder, F, Ideal.map_span]
  have hJ : sectionIdeal (sectionIdeal ⊥ (oldEmbedding (toGeneric f))) (oldEmbedding (toGeneric Q)) =
      cylinder (intersectionIdeal f Q) := by
    rw [hA, intersectionIdeal, Ideal.span_insert]
    simp [sectionIdeal, cylinder, F, Ideal.map_sup, Ideal.map_span]
  have hreg := pair_regular₂ hrel
  dsimp only
  constructor
  · exact (congrArg (fun I : Ideal GeoJets5 =>
      IsLeftRegular (Ideal.Quotient.mk I (oldEmbedding (toGeneric Q)))) hA).mpr
      (cylinder_regular hreg)
  · intro P hP
    refine ⟨cylinder_dimension (K1_13_6_1_4.pair_dimension hF hrel hP), ?_⟩
    apply (congrArg (fun I : Ideal GeoJets5 => ∃ hc : I.IsMinimalPrime (cylinder P),
      cycleLength (intersectionIdeal f Q) P hP.isPrime ≤ LengthAt I (cylinder P) hc.isPrime) hJ).mpr
    exact ⟨cylinder_minimal hP, (cylinder_length (intersectionIdeal f Q) P hP.isPrime).le⟩

end
end Low6969Gate

end Merged_Low6969GateComparison

-- merged module Low6969GateTilted
section Merged_Low6969GateTilted

set_option autoImplicit false
set_option Elab.async false

namespace Low6969Gate
noncomputable section

open Low48BentCycle (Family mixedDegree properCut cycleComparison divisorBound diagonalExponents
  rawFamily capFamily capSum ambient_cap integral)
open Low48BentLattice (Cap Allowed Chamber latticePoints)
open Low48BentSupport (graph lifted)
open Low6969Prices (SmallFactor taylorLength)
open Low6969GeometryCut_2 (Branch)
open Low6969GeometryCut_2_3 (graphLift chart_index_eq graphLift_same_chart
  membership_same_chart graphLift_comap member_proper_on_graph)
open K1_13 (Row Shape shape)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (JetPoint GeoJets5)
open K1_13_6_2_4 (Exponent Component DimLE OfDim LengthAt ambient_dim cylinder cylinder_injective
  dim_le_after_section oldEmbedding pointIdeal sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal)
open Low6969ActiveCycle (Section Doubled Slice Chart)
open MvPolynomial
open scoped BigOperators Pointwise
open Low6969ActiveCycle (square_support bound_marks)
open Low48BentCycle (slots ambient_list)

def caps₂ (p q₁ q₂ : Shape) : Fin 5 → Cap :=
  ![(q₁, 0), (q₂, 0), graph p, lifted p (taylorLength - 4), lifted p (taylorLength - 3)]

theorem caps₂_chamber {p q₁ q₂ : Shape} (hb : p.j ≤ p.b) (ht : 1 ≤ p.t) (hj : 3 * p.t + 3 ≤ p.j)
    (hq₁ : Chamber (q₁, 0)) (hq₂ : Chamber (q₂, 0)) :
    ∀ i, Chamber (caps₂ p q₁ q₂ i) := by
  intro i
  fin_cases i
  · exact hq₁
  · exact hq₂
  · exact Low48BentSupport.graph_chamber ht hj
  · exact Low48BentSupport.lifted_chamber hb hj (by decide : 3 ≤ taylorLength - 4)
  · exact Low48BentSupport.lifted_chamber hb hj (by decide : 3 ≤ taylorLength - 3)

private theorem last_allowed₂ {p q₁ q₂ : Shape}
    (v : Fin 5) : Allowed (caps₂ p q₁ q₂ 4) (Finsupp.single v 1) := by
  let k := taylorLength - 3
  have hb' : 1 ≤ 1 + k * (p.b - 1) := by omega
  have hj' : 4 ≤ 4 + k * (p.j - 2) := by omega
  have ht' : 2 ≤ 2 + k * p.t := by omega
  have hd' : 1 ≤ min (1 + k) ((2 + k * p.t) / 2) := by omega
  fin_cases v <;> simp [caps₂, lifted, Allowed, ← show k = taylorLength - 3 from rfl] <;> omega

theorem ordinary_doubled₂ {p q₁ q₂ : Shape} :
    Doubled (rawFamily (caps₂ p q₁ q₂)) (capFamily (caps₂ p q₁ q₂)) where
  zero_mem i := by simp [rawFamily, Allowed]
  pair_mem _ _ ha _ hb := Low48BentSupport.raw_add ha hb
  last_coordinate := last_allowed₂

def tiltedPair (p q₁ q₂ : Shape) : ℕ :=
  Low6969Prices.ambientMix [(q₁, 0), (q₂, 0), Low6969Prices.bentGraph p,
    Low6969Prices.bentLift (taylorLength - 4) p, Low6969Prices.bentLift (taylorLength - 3) p]


private def integr₂ (a : Cap) : ℚ := integral a

private def signed₂ (p q₁ q₂ : Shape) : ℤ :=
  ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
    integral (Low48BentLattice.Sum J (caps₂ p q₁ q₂))

private theorem base_signed₂ (p q₁ q₂ : Shape) :
    tiltedPair p q₁ q₂ = (signed₂ p q₁ q₂).toNat := by
  change Low48Price.ambientMix (slots.map (caps₂ p q₁ q₂)) = _
  exact ambient_list (caps₂ p q₁ q₂)

private theorem base_normalize₂ (p q₁ q₂ : Shape) :
    (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        integr₂ (capSum (caps₂ p q₁ q₂) (positiveDiagonal J))) = (signed₂ p q₁ q₂ : ℚ) := by
  have H := Low48BentPolarization.remove_baseline (caps₂ p q₁ q₂)
  change _ = _ at H
  rw [show (∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
      integr₂ (capSum (caps₂ p q₁ q₂) (positiveDiagonal J))) =
      ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ℚ) ^ (5 - J.card) *
        integr₂ (Low48BentLattice.Sum J (caps₂ p q₁ q₂)) from H]
  unfold signed₂
  push_cast
  rfl

private theorem ordinary_coeff₂ (a : Cap) (ha : Chamber a) :
    (affineHilbertPolynomial (Ideal.comap
      (monomialMap GeoField (latticePoints a)).toRingHom ⊥)).coeff 5 = integr₂ a / 60 := by
  rw [Low48BentVolume.ambient_coeff a ha]
  unfold integr₂ integral
  rw [Low48BentVolume.cast_price_integral a]

theorem ordinary_budget₂ {p q₁ q₂ : Shape} (h : ∀ i, Chamber (caps₂ p q₁ q₂ i)) :
    (60 * 32 : ℚ) * mixedDegree (capFamily (caps₂ p q₁ q₂)) ⊥ Finset.univ ≤
      (tiltedPair p q₁ q₂ : ℚ) := by
  rw [mul_assoc, ambient_cap (caps₂ p q₁ q₂) h (fun a => integr₂ a / 60) ordinary_coeff₂]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num : (60 : ℚ) ≠ 0),
    base_normalize₂, base_signed₂]
  exact_mod_cast (show signed₂ p q₁ q₂ ≤ ((signed₂ p q₁ q₂).toNat : ℤ) by omega)

theorem chart₂ {f Q : Row 4} {l : ℕ} (q₁ q₂ : Shape) (ht : 1 ≤ (shape f).t)
    (b : Branch f Q l) :
    Chart (rawFamily (caps₂ (shape f).chamber q₁ q₂)) b := by
  have h := Low6969ActiveCycle.ordinary_chart ht b
  exact h

private theorem initial_bound₂ {R B : Family} [∀ i, Finite (B i)] (hB : Doubled R B)
    (G₁ G₂ : Row 4) (weight : Ideal GeoJets → ℕ) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (hbox₁ : Section R 0 (oldEmbedding (toGeneric G₁)))
    (hbox₂ : Section R 1 (oldEmbedding (toGeneric G₂))) (S : Finset (Ideal GeoJets))
    (hS : ∀ P ∈ S, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime P,
      (weight P : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) P h.isPrime) :
    (∀ P ∈ S, (cylinder P).IsPrime ∧ OfDim (cylinder P) 3) ∧
      (∑ P ∈ S, (weight P : ℚ) * mixedDegree B (cylinder P) {2, 3, 4}) ≤
        mixedDegree B ⊥ Finset.univ := by
  classical
  let A := sectionIdeal ⊥ (oldEmbedding (toGeneric G₁))
  let J := sectionIdeal A (oldEmbedding (toGeneric G₂))
  have hF : toGeneric G₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hG₁
  obtain ⟨hregQ, hAlgebra⟩ := cylinder_comparison₂ G₁ G₂ hF hrel
  have hregf : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets5)
      (oldEmbedding (toGeneric G₁))) := by
    apply IsLeftCancelMulZero.mul_left_cancel_of_ne_zero
    rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
    exact (MvPolynomial.rename_injective _ (Fin.castSucc_injective 4)).ne hF
  have hAdim : DimLE A 4 := dim_le_after_section hregf ambient_dim
  have hJdim : DimLE J 3 := dim_le_after_section hregQ hAdim
  have hgeom (P : Ideal GeoJets) (hP : P ∈ S) :
      (cylinder P).IsPrime ∧ OfDim (cylinder P) 3 ∧
        ∃ hc : J.IsMinimalPrime (cylinder P), (weight P : ℕ∞) ≤ LengthAt J (cylinder P) hc.isPrime := by
    obtain ⟨h, hw⟩ := hS P hP
    obtain ⟨hd, hc, hl⟩ := hAlgebra P h
    exact ⟨hc.isPrime, hd, hc, hw.trans hl⟩
  refine ⟨fun P hP => ⟨(hgeom P hP).1, (hgeom P hP).2.1⟩, ?_⟩
  have hs := cycleComparison B hB.double_zero hB.double_coordinates J {2, 3, 4} hJdim S cylinder weight
    cylinder_injective.injOn (fun P hP => (hgeom P hP).2.2)
  have hcutQ := properCut B hB.double_zero A {2, 3, 4} 1 (by decide) hAdim
    (oldEmbedding (toGeneric G₂)) (fun m hm => hB.raw_mem (hbox₂ m hm)) (square_support hB hbox₂) hregQ
  have hcutf := properCut B hB.double_zero ⊥ {1, 2, 3, 4} 0 (by decide) ambient_dim
    (oldEmbedding (toGeneric G₁)) (fun m hm => hB.raw_mem (hbox₁ m hm)) (square_support hB hbox₁) hregf
  have hall : (insert (0 : Fin 5) {1, 2, 3, 4} : Finset (Fin 5)) = Finset.univ := by decide
  rw [hall] at hcutf
  exact hs.trans (hcutQ.trans hcutf)

theorem bound_with_cut₂ {R B : Family} [∀ i, Finite (B i)] (hB : Doubled R B)
    (f Q G₁ G₂ : Row 4) (l : ℕ) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (weight : Ideal GeoJets → ℕ)
    (hbox₁ : Section R 0 (oldEmbedding (toGeneric G₁)))
    (hbox₂ : Section R 1 (oldEmbedding (toGeneric G₂)))
    (F : Finset (Branch f Q l)) (T : Branch f Q l → Finset JetPoint)
    (hF : ∀ b ∈ F, Section R 2 b.graph ∧
      (∃ E, Section R 3 E ∧ Associated (b.onGraph E) (b.localMap b.member)) ∧
      (∀ p ∈ T b, b.Contains p) ∧ Slice R b (T b))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
      (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    (∑ b ∈ F, (weight b.surface : ℚ) * ((b.weight : ℚ) * (T b).card)) ≤
      mixedDegree B ⊥ Finset.univ := by
  classical
  have hgraph := @Low6969GeometryCut_2_3_1.proof f Q l
  have hmember := @Low6969GeometryCut_2_3_2.proof f Q l
  let S := F.image Branch.surface
  let fibre (P : Ideal GeoJets) := F.filter fun b => b.surface = P
  let charge (b : Branch f Q l) : ℚ := (b.weight : ℚ) * (T b).card
  obtain ⟨hZ, hsumZ⟩ := initial_bound₂ hB G₁ G₂ weight hG₁ hrel hbox₁ hbox₂ S (by
    intro P hP
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    exact hcut b hb)
  have hfibre (P : Ideal GeoJets) (hP : P ∈ S) :
      (∑ c ∈ fibre P, charge c) ≤ mixedDegree B (cylinder P) {2, 3, 4} := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
    let G := graphLift b b.surface
    let C (c : Branch f Q l) := graphLift c c.curve
    obtain ⟨hboxG, ⟨E, hboxE, hE⟩, _, _⟩ := hF b hb
    obtain ⟨hZprime, hZdim⟩ := hZ _ hP
    obtain ⟨hproperG, hG, hGdim⟩ := hgraph b hZprime hZdim
    have hC (c : Branch f Q l) (hcs : c.surface = b.surface) :
        Component G E (C c) c.weight ∧ OfDim (C c) 1 := by
      have hr := chart_index_eq hcs
      have hsame : graphLift c c.surface = G :=
        (graphLift_same_chart hr c.surface).trans (congrArg (graphLift b) hcs)
      have hE' := (membership_same_chart hr E).mpr hE
      rw [← hsame]
      exact hmember c E (hsame.symm ▸ hG.minimal.isPrime) (hsame.symm ▸ hGdim) hE'
    have hproperE := member_proper_on_graph b hE
    have inj : Set.InjOn C (fibre b.surface : Set (Branch f Q l)) := by
      intro c hc d hd he
      have hcs := (Finset.mem_filter.mp hc).2
      have hds := (Finset.mem_filter.mp hd).2
      apply Branch.eq_of_surface_curve (hcs.trans hds.symm)
      rw [← graphLift_comap c c.curve c.divisor.isPrime c.regularCurve,
        ← graphLift_comap d d.curve d.divisor.isPrime d.regularCurve]
      exact congrArg (Ideal.comap oldEmbedding) he
    have hmarks : (∑ c ∈ fibre b.surface, charge c) ≤
        ∑ c ∈ fibre b.surface, (c.weight : ℚ) * mixedDegree B (C c) {4} := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨hcF, hcs⟩ := Finset.mem_filter.mp hc
      obtain ⟨_, _, hon, hslice⟩ := hF c hcF
      obtain ⟨hcomp, hdim⟩ := hC c hcs
      exact mul_le_mul_of_nonneg_left
        (bound_marks hB c (T c) hon hslice hcomp.minimal.isPrime hdim)
        (Nat.cast_nonneg _)
    have hEbound := divisorBound B hB.double_zero hB.double_coordinates G {4} 3 hG.minimal.isPrime
      (by decide) hGdim E (fun m hm => hB.raw_mem (hboxE m hm)) (square_support hB hboxE) hproperE
      (fibre b.surface) C Branch.weight inj (fun c hc => (hC c (Finset.mem_filter.mp hc).2).1)
    have hGbound := divisorBound B hB.double_zero hB.double_coordinates (cylinder b.surface) {3, 4} 2
      hZprime (by decide) hZdim
      b.graph (fun m hm => hB.raw_mem (hboxG m hm)) (square_support hB hboxG) hproperG {G} id
      (fun _ => 1) (fun _ _ _ _ h => h) (by
        intro P hP
        obtain rfl := Finset.mem_singleton.mp hP
        exact hG)
    have hGbound' : mixedDegree B G {3, 4} ≤ mixedDegree B (cylinder b.surface) {2, 3, 4} := by
      simpa only [Finset.sum_singleton, Nat.cast_one, one_mul, id_eq] using hGbound
    exact hmarks.trans (hEbound.trans hGbound')
  have hcharge :
      (∑ c ∈ F, (weight c.surface : ℚ) * charge c) ≤
        ∑ P ∈ S, (weight P : ℚ) * mixedDegree B (cylinder P) {2, 3, 4} := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Branch.surface)
      (fun b hb => Finset.mem_image_of_mem Branch.surface hb)
      (fun b => (weight b.surface : ℚ) * charge b)]
    apply Finset.sum_le_sum
    intro P hP
    change (∑ c ∈ fibre P, (weight c.surface : ℚ) * charge c) ≤ _
    calc
      _ = ∑ c ∈ fibre P, (weight P : ℚ) * charge c := by
        apply Finset.sum_congr rfl
        intro c hc
        simp [(Finset.mem_filter.mp hc).2]
      _ = (weight P : ℚ) * ∑ c ∈ fibre P, charge c := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfibre P hP) (Nat.cast_nonneg _)
  exact hcharge.trans hsumZ

end
end Low6969Gate

end Merged_Low6969GateTilted
end Z6969Source2413

-- Source: ProximityPrize.SubmissionLower.Low6969GateShape
section Z6969Source2414
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateCoprime
section Merged_Low6969GateCoprime

set_option autoImplicit false

namespace Low6969GateCoprime

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra K R]

def divisible (V : Submodule K R) (p : R) : Submodule K V where
  carrier := {v | p ∣ (v : R)}
  add_mem' := fun {a b} ha hb => by
    exact (dvd_add ha hb : p ∣ (a : R) + (b : R))
  zero_mem' := dvd_zero p
  smul_mem' := fun c v hv => by
    show p ∣ ((c • v : V) : R)
    rw [Submodule.coe_smul, Algebra.smul_def]
    exact Dvd.dvd.mul_left hv _


theorem exists_relPrime_member [Infinite K] (V : Submodule K R)
    (hV : ∀ p : R, Irreducible p → ∃ v ∈ V, ¬ p ∣ v) {G₁ : R} (hG₁ : G₁ ≠ 0) :
    ∃ G₂ ∈ V, IsRelPrime G₁ G₂ := by
  classical
  let S : Finset R := (UniqueFactorizationMonoid.factors G₁).toFinset
  have hcover : ∃ v : V, ∀ p ∈ S, ¬ p ∣ (v : R) := by
    by_contra hcon
    push_neg at hcon
    have hall : ⋃ i : S, ((divisible V (i : R) : Submodule K V) : Set V) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro v
      obtain ⟨p, hp, hpv⟩ := hcon v
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hpv⟩
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hall
    have hirr : Irreducible (i : R) :=
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toFinset.mp i.2)
    obtain ⟨v, hvV, hv⟩ := hV _ hirr
    have hmem : (⟨v, hvV⟩ : V) ∈ divisible V (i : R) := by rw [hi]; trivial
    exact hv hmem
  obtain ⟨v, hv⟩ := hcover
  refine ⟨v, v.2, ?_⟩
  intro d hd1 hd2
  by_contra hnu
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hG₁ (zero_dvd_iff.mp hd1)
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hG₁ hp (hpd.trans hd1)
  have hqS : q ∈ S := Multiset.mem_toFinset.mpr hq
  apply hv q hqS
  exact (hpq.symm.dvd).trans (hpd.trans hd2)

end Low6969GateCoprime

end Merged_Low6969GateCoprime

-- merged module Low6969GateGcd
section Merged_Low6969GateGcd

set_option autoImplicit false

namespace Low6969GateGcd

variable {K R : Type*} [Field K] [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra K R]

theorem gcd_split (V : Submodule K R) (hV : V ≠ ⊥) :
    ∃ g : R, g ≠ 0 ∧ ∃ V' : Submodule K R, V' = V.comap (LinearMap.mulLeft K g) ∧
      (∀ v ∈ V, g ∣ v) ∧ (∀ p : R, Irreducible p → ∃ w ∈ V', ¬ p ∣ w) := by
  classical
  obtain ⟨v0, hv0, hv0ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let Q : Set R := {q | ∃ g : R, (∀ v ∈ V, g ∣ v) ∧ v0 = g * q}
  have hne : Q.Nonempty := ⟨v0, 1, fun v _ => one_dvd v, by simp⟩
  obtain ⟨q0, ⟨g0, hg0, hq0⟩, hmin⟩ := (wellFounded_dvdNotUnit (α := R)).has_min Q hne
  have hg0ne : g0 ≠ 0 := by
    rintro rfl
    exact hv0ne (by simpa using hq0)
  refine ⟨g0, hg0ne, V.comap (LinearMap.mulLeft K g0), rfl, hg0, ?_⟩
  intro p hp
  by_contra hcon
  push_neg at hcon
  have hall : ∀ v ∈ V, p * g0 ∣ v := by
    intro v hv
    obtain ⟨w, hw⟩ := hg0 v hv
    have : w ∈ V.comap (LinearMap.mulLeft K g0) := by
      show g0 * w ∈ V
      rw [← hw]; exact hv
    obtain ⟨u, hu⟩ := hcon w this
    exact ⟨u, by rw [hw, hu]; ring⟩
  have hq0mem : q0 ∈ V.comap (LinearMap.mulLeft K g0) := by
    show g0 * q0 ∈ V
    rw [← hq0]; exact hv0
  obtain ⟨q1, hq1⟩ := hcon q0 hq0mem
  have hq1Q : q1 ∈ Q := ⟨p * g0, hall, by rw [hq0, hq1]; ring⟩
  have hq0ne : q0 ≠ 0 := by
    rintro rfl
    exact hv0ne (by simpa using hq0)
  have hq1ne : q1 ≠ 0 := by
    rintro rfl
    exact hq0ne (by simpa using hq1)
  exact hmin q1 hq1Q ⟨hq1ne, p, hp.not_isUnit, by rw [hq1]; ring⟩


theorem two_general [Infinite K] (V' : Submodule K R)
    (hV : ∀ p : R, Irreducible p → ∃ v ∈ V', ¬ p ∣ v) {T : R} (hT : T ≠ 0) (hTn : ¬ IsUnit T) :
    ∃ G₁ ∈ V', ∃ G₂ ∈ V', G₁ ≠ 0 ∧ IsRelPrime T G₁ ∧ IsRelPrime G₁ G₂ := by
  obtain ⟨G₁, h₁, hrel₁⟩ := Low6969GateCoprime.exists_relPrime_member V' hV hT
  have hG : G₁ ≠ 0 := by
    rintro rfl
    exact hTn (hrel₁ (dvd_refl T) (dvd_zero T))
  obtain ⟨G₂, h₂, hrel₂⟩ := Low6969GateCoprime.exists_relPrime_member V' hV hG
  exact ⟨G₁, h₁, G₂, h₂, hG, hrel₁, hrel₂⟩

theorem finrank_split (V : Submodule K R) (g : R) (hg : g ≠ 0) (hdiv : ∀ v ∈ V, g ∣ v) :
    Module.finrank K (V.comap (LinearMap.mulLeft K g)) = Module.finrank K V := by
  have hinj : Function.Injective (LinearMap.mulLeft K g) := mul_right_injective₀ hg
  have hle : V ≤ LinearMap.range (LinearMap.mulLeft K g) := by
    intro v hv
    obtain ⟨w, hw⟩ := hdiv v hv
    exact ⟨w, hw.symm⟩
  have hmap : (V.comap (LinearMap.mulLeft K g)).map (LinearMap.mulLeft K g) = V := by
    rw [Submodule.map_comap_eq]; exact inf_eq_right.mpr hle
  have h := LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj (V.comap (LinearMap.mulLeft K g)))
  rw [hmap] at h
  exact h

theorem split_power_nonunit (f g : R) (hf : ¬ IsUnit f) (hg : g ≠ 0) :
    ∃ a : ℕ, ∃ h : R, g = f ^ a * h ∧ ¬ f ∣ h := by
  obtain ⟨n, c, hnd, hc⟩ := WfDvdMonoid.max_power_factor' hg hf
  exact ⟨n, c, hc, hnd⟩

end Low6969GateGcd

end Merged_Low6969GateGcd

-- merged module Low6969GateShape
section Merged_Low6969GateShape

set_option autoImplicit false

namespace Low6969GateShape

open MvPolynomial

variable {F : Type*} [Field F]

def wv : Fin 3 → (Fin 4 → ℕ) := ![fun _ => 1, Fin.val, Pi.single 3 1]

noncomputable def shp (i : Fin 3) (P : MvPolynomial (Fin 4) F) : ℕ := P.weightedTotalDegree (wv i)

theorem shp_mul {P Q : MvPolynomial (Fin 4) F} (hP : P ≠ 0) (hQ : Q ≠ 0) (i : Fin 3) :
    shp i (P * Q) = shp i P + shp i Q :=
  weightedTotalDegree_mul _ _ _ hP hQ

def freeSet («Y» : Fin 3 → ℕ) : Set (Fin 4 →₀ ℕ) := {m | ∀ i, m.weight (wv i) ≤ «Y» i}

theorem freeSet_finite («Y» : Fin 3 → ℕ) : (freeSet «Y»).Finite := by
  apply (Finsupp.finite_of_degree_le («Y» 0)).subset
  intro m hm
  have h := hm 0
  have hd : m.degree = m.weight (wv 0) := by
    rw [Finsupp.degree_eq_weight_one]; rfl
  simpa [hd] using h

noncomputable def free («Y» : Fin 3 → ℕ) : ℕ := (freeSet_finite «Y»).toFinset.card

theorem mem_restrict_iff {P : MvPolynomial (Fin 4) F} {«Y» : Fin 3 → ℕ} :
    P ∈ restrictSupport F (freeSet «Y») ↔ ∀ i, shp i P ≤ «Y» i := by
  rw [mem_restrictSupport_iff]
  constructor
  · intro h i
    unfold shp weightedTotalDegree
    exact Finset.sup_le fun m hm => h hm i
  · intro h m hm i
    exact (Finset.le_sup (f := fun m => m.weight (wv i)) hm).trans (h i)

theorem finrank_restrict («Y» : Fin 3 → ℕ) :
    Module.finrank F (restrictSupport F (freeSet «Y»)) = free «Y» := by
  have h : (↑(freeSet_finite «Y»).toFinset : Set (Fin 4 →₀ ℕ)) = freeSet «Y» := Set.Finite.coe_toFinset _
  rw [← h, finrank_restrictSupport_finset]; rfl

theorem dim_le_free [Infinite F] (V : Submodule F (MvPolynomial (Fin 4) F)) (g : MvPolynomial (Fin 4) F)
    (hg : g ≠ 0) (hdiv : ∀ v ∈ V, g ∣ v) (B : Fin 3 → ℕ) (hB : ∀ v ∈ V, ∀ i, shp i v ≤ B i) :
    Module.finrank F V ≤ free (fun i => B i - shp i g) := by
  classical
  have hsplit : Module.finrank F (V.comap (LinearMap.mulLeft F g)) = Module.finrank F V :=
    Low6969GateGcd.finrank_split V g hg hdiv
  rw [← hsplit, ← finrank_restrict (F := F) (fun i => B i - shp i g)]
  haveI : Module.Finite F (restrictSupport F (freeSet (fun i => B i - shp i g))) :=
    restrictSupport_finite (freeSet_finite _)
  apply Submodule.finrank_mono
  intro w hw
  rw [mem_restrict_iff]
  intro i
  by_cases h0 : w = 0
  · subst h0; simp [shp, MvPolynomial.weightedTotalDegree]
  · have hmem : g * w ∈ V := hw
    have h1 := hB _ hmem i
    rw [shp_mul hg h0] at h1
    omega

theorem wt_apply (m : Fin 4 →₀ ℕ) : m.weight (wv 0) = m 0 + m 1 + m 2 + m 3 ∧
    m.weight (wv 1) = m 1 + 2 * m 2 + 3 * m 3 ∧ m.weight (wv 2) = m 3 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, wv, Fin.sum_univ_four, Pi.single_apply]
  omega

theorem shp_valid {P : MvPolynomial (Fin 4) F} (hP : P ≠ 0) :
    shp 2 P ≤ shp 0 P ∧ 3 * shp 2 P ≤ shp 1 P ∧ shp 1 P ≤ 2 * shp 0 P + shp 2 P := by
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  have le : ∀ i, ∀ m ∈ P.support, m.weight (wv i) ≤ shp i P := fun i m hm =>
    Finset.le_sup (f := fun m => m.weight (wv i)) hm
  obtain ⟨m2, hm2, e2⟩ := Finset.exists_mem_eq_sup P.support hne (fun m => m.weight (wv 2))
  obtain ⟨m1, hm1, e1⟩ := Finset.exists_mem_eq_sup P.support hne (fun m => m.weight (wv 1))
  have s2 : shp 2 P = m2.weight (wv 2) := e2
  have s1 : shp 1 P = m1.weight (wv 1) := e1
  have a2 := wt_apply m2
  have a1 := wt_apply m1
  have b0 := le 0 m2 hm2
  have b1 := le 1 m2 hm2
  have c0 := le 0 m1 hm1
  have c2 := le 2 m1 hm1
  rw [a2.1] at b0
  rw [a2.2.1] at b1
  rw [a1.1] at c0
  rw [a1.2.2] at c2
  rw [a2.2.2] at s2
  rw [a1.2.1] at s1
  refine ⟨by omega, by omega, by omega⟩

end Low6969GateShape

end Merged_Low6969GateShape
end Z6969Source2414

-- Source: ProximityPrize.SubmissionLower.Low6969GateTally
section Z6969Source2415
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateOrdinary
section Merged_Low6969GateOrdinary

set_option autoImplicit false
set_option Elab.async false

namespace Low6969Gate
noncomputable section

open Low6969Prices (SmallFactor primaryBox taylorLength)
open Low6969GeometryCut (membershipTest)
open Low6969GeometryCut_2 (Branch Slice4 budget4)
open K1_13 (Row Shape shape InBox chart mixed32 volume32 difference)
open K1_13_6 (GeoJets GeoField toGeneric divisorIdeal cycleLength intersectionIdeal separant)
open K1_13_6_2 (JetPoint Box4)
open K1_13_6_2_3 (ChamberBox dimension capCoeff polarize mixedDegree localWeight pointIdeal
  chart_box generic_box regular_cut cut_dimension dimension_bot pair_regular intersection_eq
  surface_dimension weight_cast weight_pos point_injective point_prime point_degree point_proper_section)
open scoped BigOperators
open Low6969GeometryCut_2_2 (surface_slice_sum ambient_degree)

theorem ordinary_bound_with_cut₂ (h1 : K1_13_6_2_3.c1)
    (h2 : K1_13_6_2_3.c2) (h3 : K1_13_6_2_3.c3)
    (f Q G₁ G₂ : Row 4) (l : ℕ) (hf : SmallFactor f) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (q₁ q₂ : Shape) (hq₁ : ChamberBox q₁) (hq₂ : ChamberBox q₂)
    (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (weight : Ideal GeoJets → ℕ)
    (F : Finset (Branch f Q l)) (T : Branch f Q l → Finset JetPoint)
    (hT : ∀ b ∈ F, Box4 (chart (taylorLength + 1) (shape f).chamber) b.member ∧
      (∀ p ∈ T b, b.Contains p) ∧ Slice4 b (T b))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
       (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    (∑ b ∈ F, (weight b.surface : ℚ) * ((b.weight * (T b).card : ℕ) : ℚ)) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
  classical
  let p := (shape f).chamber
  let r := chart (taylorLength + 1) p
  let s := chart (taylorLength + 2) p
  have hr : ChamberBox r := chart_box _ _ (Nat.zero_lt_succ _)
  have hs : ChamberBox s := chart_box _ _ (Nat.zero_lt_succ _)
  have hboxes : ∀ q ∈ [r,s], ChamberBox q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    exact hq.elim (fun h => h ▸ hr) (fun h => h ▸ hs)
  let J := intersectionIdeal G₁ G₂
  let H : Ideal GeoJets := Ideal.span {toGeneric G₁}
  have hf0 : toGeneric G₁ ≠ 0 := K1_13_6_3_6.toGeneric_ne_zero hG₁
  have hregF : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal GeoJets) (toGeneric G₁)) :=
    regular_cut (by infer_instance) (by simpa using hf0)
  have hregQ := pair_regular G₁ G₂ hrel
  have hH : dimension H ≤ 3 := by
    simpa [H, dimension_bot] using cut_dimension hregF
  have hJ : dimension J ≤ 2 := by
    rw [show J = H ⊔ Ideal.span {toGeneric G₂} from intersection_eq G₁ G₂]
    have hdrop : dimension (H ⊔ Ideal.span {toGeneric G₂}) ≤ dimension H - 1 := cut_dimension hregQ
    exact hdrop.trans (by omega)
  let surfaces := F.image Branch.surface
  let fiber (P : Ideal GeoJets) := F.filter (fun b => b.surface = P)
  let cost (b : Branch f Q l) : ℚ := ((b.weight * (T b).card : ℕ) : ℚ)
  have hsurface (P : Ideal GeoJets) (hP : P ∈ surfaces) :
      J.IsMinimalPrime P ∧ weight P ≤ localWeight J P ∧
      (∑ b ∈ fiber P, cost b) ≤ mixedDegree P [r,s] := by
    obtain ⟨ref, href, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hmin, hlen⟩ := hcut ref href
    have hl : (weight ref.surface : ℕ∞) ≤ (localWeight J ref.surface : ℕ∞) := by
      rw [weight_cast hmin]
      exact hlen
    refine ⟨hmin, ENat.natCast_le_natCast.mp hl, ?_⟩
    exact surface_slice_sum h2 h3 ref (surface_dimension hf0 hrel hmin) _ T
      (fun _ hb => (Finset.mem_filter.mp hb).2) (hT ref href).1
      (fun b hb => (hT b (Finset.mem_filter.mp hb).1).2)
  change (∑ b ∈ F, (weight b.surface : ℚ) * cost b) ≤ (mixed32 q₁ q₂ r s : ℚ) / 32
  calc
    _ = ∑ P ∈ surfaces, (weight P : ℚ) * ∑ b ∈ fiber P, cost b := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Branch.surface)
        (fun b hb => Finset.mem_image_of_mem Branch.surface hb)
        (fun b => (weight b.surface : ℚ) * cost b)]
      apply Finset.sum_congr rfl
      intro P _
      change (∑ b ∈ fiber P, (weight b.surface : ℚ) * cost b) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp [(Finset.mem_filter.mp hb).2]
    _ ≤ ∑ P ∈ surfaces, (localWeight J P : ℚ) * mixedDegree P [r,s] := by
      apply Finset.sum_le_sum
      intro P hP
      obtain ⟨_, hl, hsum⟩ := hsurface P hP
      have hnonneg : 0 ≤ ∑ b ∈ fiber P, cost b := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hnonneg).trans
        (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    _ ≤ mixedDegree J [r,s] := h3 J [r,s] hboxes (by simpa using hJ) surfaces
      (fun P hP => (hsurface P hP).1)
    _ ≤ mixedDegree H [q₂,r,s] := by
      rw [show J = H ⊔ Ideal.span {toGeneric G₂} from intersection_eq G₁ G₂]
      exact h2 H q₂ [r,s] hq₂ hboxes (by simpa using hH) _ (generic_box hQ₂) hregQ
    _ ≤ mixedDegree (⊥ : Ideal GeoJets) [q₁,q₂,r,s] := by
      rw [show H = (⊥ : Ideal GeoJets) ⊔ Ideal.span {toGeneric G₁} by simp [H]]
      apply h2 _ q₁ [q₂,r,s] hq₁ _ (by simp) _ _ hregF
      · intro u hu
        exact (List.mem_cons.mp hu).elim (fun h => h ▸ hq₂) (hboxes u)
      · exact generic_box hQ₁
    _ ≤ _ := ambient_degree h1 hq₁ hq₂ hr hs

end
end Low6969Gate

end Merged_Low6969GateOrdinary

-- merged module Low6969GateTally
section Merged_Low6969GateTally

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace Low6969Gate
noncomputable section

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

theorem tilted_pair_tally (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G₁ G₂ : Row 4) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (weight : Ideal GeoJets → ℕ) (htilt : Low6969Prices.tiltedFits (shape f))
    (q₁ q₂ : Shape) (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (hq₁ : Low48BentLattice.Chamber (q₁, 0)) (hq₂ : Low48BentLattice.Chamber (q₂, 0))
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
      (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    1920 * (∑ b ∈ F, weight b.surface * (b.weight * (D.points b).card)) ≤
      tiltedPair (shape f).chamber q₁ q₂ := by
  let p := (shape f).chamber
  have ht : 1 ≤ p.t := input.small.2.1
  have hfamily := caps₂_chamber (K1_13_7_1.shape_chamber f).1 ht htilt.1 hq₁ hq₂
  let R := Low48BentCycle.rawFamily (caps₂ p q₁ q₂)
  let B := Low48BentCycle.capFamily (caps₂ p q₁ q₂)
  have h := bound_with_cut₂ (R := R) (B := B) ordinary_doubled₂ f Q G₁ G₂ l hG₁ hrel weight
    (Low48BentCycle.old_section hQ₁) (Low48BentCycle.old_section hQ₂)
    F D.points (fun b hb => D.bent input (chart₂ q₁ q₂ ht) b (hF hb)) hcut
  have hh := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 60 * 32)).trans
    (ordinary_budget₂ hfamily)
  norm_num only [show (60 : ℚ) * 32 = 1920 by norm_num] at hh
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using hh

theorem ordinary_pair_tally (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G₁ G₂ : Row 4) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (q₁ q₂ : Shape) (hq₁ : K1_13_6_2_3.ChamberBox q₁) (hq₂ : K1_13_6_2_3.ChamberBox q₂)
    (hQ₁ : InBox (shape G₁) q₁) (hQ₂ : InBox (shape G₂) q₂)
    (weight : Ideal GeoJets → ℕ)
    (hcut : ∀ b ∈ F, ∃ h : (intersectionIdeal G₁ G₂).IsMinimalPrime b.surface,
      (weight b.surface : ℕ∞) ≤ cycleLength (intersectionIdeal G₁ G₂) b.surface h.isPrime) :
    32 * (∑ b ∈ F, weight b.surface * (b.weight * (D.points b).card)) ≤
      mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) := by
  have h := ordinary_bound_with_cut₂ K1_13_6_2_3_1.proof
    (K1_13_6_2_3_2.of_children
      K1_13_6_2_3_2_1.proof K1_13_6_2_3_2_2.proof K1_13_6_2_3_2_3.proof
      K1_13_6_2_3_2_4.proof K1_13_6_2_3_2_5.proof K1_13_6_2_3_2_6.proof)
    (K1_13_6_2_3_3.of_children K1_13_6_2_3_3_1.proof
      (K1_13_6_2_3_3_2.of_children K1_13_6_2_3_3_2_1.proof K1_13_6_2_3_3_2_2.proof))
    f Q G₁ G₂ l input.small hG₁ hrel q₁ q₂ hq₁ hq₂ hQ₁ hQ₂ weight F D.points
    (fun b hb => D.four input b (hF hb)) hcut
  have h' := (le_div_iff₀ (by norm_num : (0 : ℚ) < 32)).mp h
  apply (Nat.cast_le (α := ℚ)).mp
  simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, ← Finset.mul_sum,
    mul_comm, mul_left_comm, mul_assoc] using h'


end
end Low6969Gate

end Merged_Low6969GateTally
end Z6969Source2415

-- Source: ProximityPrize.SubmissionLower.Low6969GateAssembly
section Z6969Source2416
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateCombine
section Merged_Low6969GateCombine

set_option autoImplicit false

namespace Low6969GateCombine

open Finset

theorem class_zero (r e m g : ℕ) (he : 1 ≤ e) (hO : r ≤ m + g) :
    ((r : ℚ)) ^ 2 ≤ (g : ℚ) ^ 2 + (m : ℚ) * g + (r : ℚ) * e * m := by
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hO' : (r : ℚ) ≤ m + g := by exact_mod_cast hO
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have hg : (0 : ℚ) ≤ g := Nat.cast_nonneg _
  have hr : (0 : ℚ) ≤ r := Nat.cast_nonneg _
  by_cases hmr : (r : ℚ) ≤ m
  · nlinarith [mul_nonneg hr (mul_nonneg hm (sub_nonneg.mpr he')), mul_nonneg hg hg, mul_nonneg hm hg]
  · push_neg at hmr
    have h1 : (r : ℚ) - m ≤ g := by linarith
    nlinarith [mul_nonneg hr (mul_nonneg hm (sub_nonneg.mpr he')), mul_nonneg hg hg, mul_nonneg hm hg,
      mul_nonneg (sub_nonneg.mpr h1) (add_nonneg hm hg)]

variable {ι : Type*}

theorem combine (s : Finset ι) (μ e m g : ι → ℕ) (ρ c v : ℚ)
    (Tgg Tmg Tem Teg Tee : ℚ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hv : 0 ≤ v)
    (hclass : ∀ i ∈ s, ρ ^ 2 ≤ (1 - c) * ((g i : ℚ) * g i) + (m i : ℚ) * g i + ρ * ((e i : ℚ) * m i) +
      c * ρ * ((e i : ℚ) * g i) + v * ρ ^ 2 * ((e i : ℚ) * ((e i : ℚ) - 1)))
    (hρ : 0 ≤ ρ)
    (hgg : ∑ i ∈ s, (μ i : ℚ) * ((g i : ℚ) * g i) ≤ Tgg)
    (hmg : ∑ i ∈ s, (μ i : ℚ) * ((m i : ℚ) * g i) ≤ Tmg)
    (hem : ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * m i) ≤ Tem)
    (heg : ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * g i) ≤ Teg)
    (hee : ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * ((e i : ℚ) - 1)) ≤ Tee) :
    ρ ^ 2 * (∑ i ∈ s, (μ i : ℚ)) ≤
      (1 - c) * Tgg + Tmg + ρ * Tem + c * ρ * Teg + v * ρ ^ 2 * Tee := by
  have hsum : ∑ i ∈ s, (μ i : ℚ) * ρ ^ 2 ≤
      ∑ i ∈ s, (μ i : ℚ) * ((1 - c) * ((g i : ℚ) * g i) + (m i : ℚ) * g i + ρ * ((e i : ℚ) * m i) +
        c * ρ * ((e i : ℚ) * g i) + v * ρ ^ 2 * ((e i : ℚ) * ((e i : ℚ) - 1))) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hclass i hi) (Nat.cast_nonneg _)
  have hexp : ∑ i ∈ s, (μ i : ℚ) * ((1 - c) * ((g i : ℚ) * g i) + (m i : ℚ) * g i +
        ρ * ((e i : ℚ) * m i) + c * ρ * ((e i : ℚ) * g i) +
        v * ρ ^ 2 * ((e i : ℚ) * ((e i : ℚ) - 1))) =
      (1 - c) * ∑ i ∈ s, (μ i : ℚ) * ((g i : ℚ) * g i) + ∑ i ∈ s, (μ i : ℚ) * ((m i : ℚ) * g i) +
        ρ * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * m i) + c * ρ * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * g i) +
        v * ρ ^ 2 * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * ((e i : ℚ) - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hl : ∑ i ∈ s, (μ i : ℚ) * ρ ^ 2 = ρ ^ 2 * ∑ i ∈ s, (μ i : ℚ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hl, hexp] at hsum
  have h1 : (1 - c) * ∑ i ∈ s, (μ i : ℚ) * ((g i : ℚ) * g i) ≤ (1 - c) * Tgg :=
    mul_le_mul_of_nonneg_left hgg (by linarith)
  have h3 : ρ * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * m i) ≤ ρ * Tem := mul_le_mul_of_nonneg_left hem hρ
  have h4 : c * ρ * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * g i) ≤ c * ρ * Teg :=
    mul_le_mul_of_nonneg_left heg (mul_nonneg hc0 hρ)
  have h5 : v * ρ ^ 2 * ∑ i ∈ s, (μ i : ℚ) * ((e i : ℚ) * ((e i : ℚ) - 1)) ≤ v * ρ ^ 2 * Tee :=
    mul_le_mul_of_nonneg_left hee (mul_nonneg hv (sq_nonneg ρ))
  linarith


end Low6969GateCombine

end Merged_Low6969GateCombine

-- merged module Low6969GateAssembly
section Merged_Low6969GateAssembly

set_option autoImplicit false

namespace Low6969GateAssembly

open Finset

theorem sum_by_surface {β ι : Type*} [DecidableEq ι] (F : Finset β) (surf : β → ι) (c : β → ℕ)
    (w : ι → ℚ) :
    ∑ b ∈ F, w (surf b) * (c b : ℚ) =
      ∑ P ∈ F.image surf, w P * ((∑ b ∈ F.filter (fun b => surf b = P), c b : ℕ) : ℚ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := surf) (fun b hb => Finset.mem_image_of_mem surf hb)]
  apply Finset.sum_congr rfl
  intro P _
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [(Finset.mem_filter.mp hb).2]

theorem conv {β ι : Type*} [DecidableEq ι] (F : Finset β) (surf : β → ι) (c : β → ℕ) (w : ι → ℚ) {T : ℚ}
    (h : ∑ b ∈ F, w (surf b) * (c b : ℚ) ≤ T) :
    ∑ P ∈ F.image surf, ((∑ b ∈ F.filter (fun b => surf b = P), c b : ℕ) : ℚ) * w P ≤ T := by
  rw [sum_by_surface] at h
  simpa only [mul_comm] using h

theorem combine_branches {β ι : Type*} [DecidableEq ι] (F : Finset β) (surf : β → ι) (c : β → ℕ)
    (e m g : ι → ℕ) (ρ cc v : ℚ) (Tgg Tmg Tem Teg Tee : ℚ) (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1) (hv : 0 ≤ v)
    (hρ : 0 ≤ ρ)
    (hclass : ∀ b ∈ F, ρ ^ 2 ≤ (1 - cc) * ((g (surf b) : ℚ) * g (surf b)) + (m (surf b) : ℚ) * g (surf b) +
      ρ * ((e (surf b) : ℚ) * m (surf b)) + cc * ρ * ((e (surf b) : ℚ) * g (surf b)) +
      v * ρ ^ 2 * ((e (surf b) : ℚ) * ((e (surf b) : ℚ) - 1)))
    (hgg : ∑ b ∈ F, ((g (surf b) : ℚ) * g (surf b)) * (c b : ℚ) ≤ Tgg)
    (hmg : ∑ b ∈ F, ((m (surf b) : ℚ) * g (surf b)) * (c b : ℚ) ≤ Tmg)
    (hem : ∑ b ∈ F, ((e (surf b) : ℚ) * m (surf b)) * (c b : ℚ) ≤ Tem)
    (heg : ∑ b ∈ F, ((e (surf b) : ℚ) * g (surf b)) * (c b : ℚ) ≤ Teg)
    (hee : ∑ b ∈ F, ((e (surf b) : ℚ) * ((e (surf b) : ℚ) - 1)) * (c b : ℚ) ≤ Tee) :
    ρ ^ 2 * (∑ b ∈ F, (c b : ℚ)) ≤
      (1 - cc) * Tgg + Tmg + ρ * Tem + cc * ρ * Teg + v * ρ ^ 2 * Tee := by
  classical
  let S := F.image surf
  let μ : ι → ℕ := fun P => ∑ b ∈ F.filter (fun b => surf b = P), c b
  have hsum1 : ∑ b ∈ F, (c b : ℚ) = ∑ P ∈ S, (μ P : ℚ) := by
    have := sum_by_surface F surf c (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
  have h := Low6969GateCombine.combine S μ e m g ρ cc v Tgg Tmg Tem Teg Tee hc0 hc1 hv
    (fun P hP => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hP
      exact hclass b hb)
    hρ
    (conv F surf c (fun P => (g P : ℚ) * g P) hgg)
    (conv F surf c (fun P => (m P : ℚ) * g P) hmg)
    (conv F surf c (fun P => (e P : ℚ) * m P) hem)
    (conv F surf c (fun P => (e P : ℚ) * g P) heg)
    (conv F surf c (fun P => (e P : ℚ) * ((e P : ℚ) - 1)) hee)
  rw [hsum1]
  exact h

end Low6969GateAssembly

end Merged_Low6969GateAssembly
end Z6969Source2416


end Merged_Z6969Pack0853

-- merged module Z6969Pack0854
section Merged_Z6969Pack0854

set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Low6969GateCertCF
section Z6969Source2417
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateOrder
section Merged_Low6969GateOrder

set_option autoImplicit false

namespace Low6969GateOrder

open K1_13_6_1_2 (VanishesTo)


theorem vanishesTo_zero {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (f : R) :
    VanishesTo P f 0 := by
  unfold VanishesTo
  simp

theorem exists_exact_order {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (P : Ideal R) [P.IsPrime] {f : R} (hf : f ≠ 0) :
    ∃ e : ℕ, VanishesTo P f e ∧ ¬ VanishesTo P f (e + 1) := by
  classical
  let L := Localization.AtPrime P
  have hinj : Function.Injective (algebraMap R L) :=
    IsLocalization.injective L (by
      intro x hx
      exact mem_nonZeroDivisors_of_ne_zero (fun h => (Ideal.mem_primeCompl_iff.mp hx) (h ▸ P.zero_mem)))
  have hne : algebraMap R L f ≠ 0 := fun h => hf (hinj (h.trans (map_zero _).symm))
  have hex : ∃ n, ¬ VanishesTo P f n := by
    by_contra hall
    push_neg at hall
    apply hne
    have hmem : algebraMap R L f ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal L ^ n := by
      rw [Submodule.mem_iInf]
      exact fun n => hall n
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal L)
      (IsLocalRing.maximalIdeal.isMaximal L).ne_top, Submodule.mem_bot] at hmem
  let n := Nat.find hex
  have hn : ¬ VanishesTo P f n := Nat.find_spec hex
  have hpos : n ≠ 0 := fun h0 => hn (h0 ▸ vanishesTo_zero P f)
  refine ⟨n - 1, ?_, ?_⟩
  · by_contra hc
    exact Nat.find_min hex (by omega : n - 1 < n) hc
  · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]

theorem cofactor_order {n : ℕ} {K : Type*} [Field K] [PerfectField K]
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] {f h G : MvPolynomial (Fin n) K} {a e m r : ℕ}
    (hf : ¬ VanishesTo P f (e + 1)) (hh : ¬ VanishesTo P h (m + 1))
    (hQ : VanishesTo P (f ^ a * (h * G)) r) : VanishesTo P G (r - e * a - m) := by
  have h1 := Shared50OrderDivision.vanishesTo_of_pow_mul P hf hQ
  have h2 : VanishesTo P (h ^ 1 * G) (r - e * a) := by simpa using h1
  have h3 := Shared50OrderDivision.vanishesTo_of_pow_mul P hh h2
  simpa [Nat.mul_one] using h3



private theorem deriv_ideal_pow {k : Type*} [Field k] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) k)) (i : Fin n) (e : ℕ)
    {F : MvPolynomial (Fin n) k} (h : F ∈ P^(e+1)) : MvPolynomial.pderiv i F ∈ P^e := by
  induction e generalizing F with
  | zero => simp
  | succ e ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro x hx y hy
      rw [MvPolynomial.pderiv_mul]
      have h₁ : MvPolynomial.pderiv i x * y ∈ P^(e+1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih hx) hy
      have h₂ : x * MvPolynomial.pderiv i y ∈ P^(e+1) := (P^(e+1)).mul_mem_right _ hx
      simpa only [mul_comm, add_comm] using (P^(e+1)).add_mem h₁ h₂
    · intro x y hx hy
      rw [map_add]
      exact (P^(e+1)).add_mem hx hy

theorem deriv_order {k : Type*} [Field k] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) k))
    [P.IsPrime] {F : MvPolynomial (Fin n) k} (i : Fin n) {e : ℕ}
    (h : VanishesTo P F e) : VanishesTo P (MvPolynomial.pderiv i F) (e-1) := by
  cases e with
  | zero => simp [VanishesTo]
  | succ e =>
    let L := Localization.AtPrime P
    change algebraMap _ L F ∈ IsLocalRing.maximalIdeal L ^ (e+1) at h
    change algebraMap _ L (MvPolynomial.pderiv i F) ∈ IsLocalRing.maximalIdeal L ^ e
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl L] at h ⊢
    obtain ⟨u, hu, hF⟩ := h
    refine ⟨u*u, P.primeCompl.mul_mem hu hu, ?_⟩
    have hD := deriv_ideal_pow P i e hF
    have hE : u*F ∈ P^e := Ideal.pow_le_pow_right (by omega) hF
    have hM := (P^e).sub_mem ((P^e).mul_mem_left u hD) ((P^e).mul_mem_left (MvPolynomial.pderiv i u) hE)
    convert hM using 1
    rw [MvPolynomial.pderiv_mul]
    ring

theorem separant_order (P : Ideal K1_13_6.GeoJets) [P.IsPrime] {f : K1_13.Row 4} {e : ℕ}
    (hl : VanishesTo P (K1_13_6.toGeneric f) e) :
    VanishesTo P (K1_13_6.toGeneric (K1_13_6.separant f)) (e - 1) := by
  simpa only [K1_13_6.toGeneric, K1_13_6.separant, MvPolynomial.pderiv_map] using
    deriv_order P (3 : Fin 4) hl

end Low6969GateOrder

end Merged_Low6969GateOrder

-- merged module Low6969GateCount
section Merged_Low6969GateCount

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateCount

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo pair_height)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969Prices (taylorLength)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators
open Low6969SharedChooseCut (mem_of_order)

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

theorem minimal_of_height_two {R1 R2 : Row 4} {P : Ideal GeoJets} [P.IsPrime] (hP : P.height = 2)
    (hR1 : toGeneric R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (hR1P : toGeneric R1 ∈ P) (hYP : toGeneric R2 ∈ P) : (intersectionIdeal R1 R2).IsMinimalPrime P := by
  have hsub : intersectionIdeal R1 R2 ≤ P := by
    unfold intersectionIdeal
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hR1P
    · exact hYP
  obtain ⟨P', hmin, hle⟩ := Ideal.exists_minimalPrimes_le hsub
  have hht : P'.height = 2 := pair_height hR1 hrel hmin
  letI : P'.IsPrime := hmin.isPrime
  have heq : P' = P := by
    by_contra hne
    have hs := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    rw [hht, hP] at hs
    exact (by decide : ¬(2 : ℕ∞) + 1 ≤ 2) hs
  exact heq ▸ hmin

theorem branch_height (input : CutInput Γ s f Q l) (b : Branch f Q l) : b.surface.height = 2 :=
  pair_height (K1_13_6_3_6.toGeneric_ne_zero input.small.1.ne_zero)
    (K1_13_7_1.proper_generic f Q input.small.1 input.proper) b.base

theorem branch_pair_weight (input : CutInput Γ s f Q l) (b : Branch f Q l) {R1 R2 : Row 4}
    (hR1 : toGeneric R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2)) {α β : ℕ}
    (hα : @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) α)
    (hβ : @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) β) (hαp : 0 < α) (hβp : 0 < β) :
    ∃ h : (intersectionIdeal R1 R2).IsMinimalPrime b.surface,
      ((α * β : ℕ) : ℕ∞) ≤ cycleLength (intersectionIdeal R1 R2) b.surface h.isPrime := by
  letI := b.base.isPrime
  have hmin := minimal_of_height_two (branch_height input b) hR1 hrel (mem_of_order hαp hα)
    (mem_of_order hβp hβ)
  exact ⟨hmin, Shared50Multiplicity.cycleLength_ge_product_of_minimal hmin hR1 hrel hα hβ⟩

theorem pair_sum_tilted (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (htilt : Low6969Prices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) ≤
      Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ := by
  classical
  let F' := F.filter (fun b => 0 < α b.surface * β b.surface)
  have hsum : ∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card) =
      ∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : 0 < α b.surface * β b.surface
    · simp [h]
    · have : α b.surface * β b.surface = 0 := by omega
      simp [this]
  rw [hsum]
  exact Low6969Gate.tilted_pair_tally D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2 hR1' hrel
    (fun P => α P * β P) htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ (fun b hb => by
      obtain ⟨hbF, hpos⟩ := Finset.mem_filter.mp hb
      have hαp : 0 < α b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hβp : 0 < β b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      exact branch_pair_weight input b hR1 hrel (hα b hbF) (hβ b hbF) hαp hβp)

theorem pair_sum_tilted_rat (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (htilt : Low6969Prices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920 := by
  have h := pair_sum_tilted D input F hF R1 R2 hR1 hR1' hrel htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ α β hα hβ
  have h' : ((1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) := by exact_mod_cast h
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 1920)]
  push_cast at h' ⊢
  nlinarith [h']

theorem pair_sum_ordinary_rat (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (q₁ q₂ : Shape) (hq₁ : K1_13_6_2_3.ChamberBox q₁) (hq₂ : K1_13_6_2_3.ChamberBox q₂)
    (hQ₁ : InBox (shape R1) q₁) (hQ₂ : InBox (shape R2) q₂) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
  classical
  let F' := F.filter (fun b => 0 < α b.surface * β b.surface)
  have hsum : ∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card) =
      ∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : 0 < α b.surface * β b.surface
    · simp [h]
    · have : α b.surface * β b.surface = 0 := by omega
      simp [this]
  have h := Low6969Gate.ordinary_pair_tally D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2
    hR1' hrel q₁ q₂ hq₁ hq₂ hQ₁ hQ₂ (fun P => α P * β P) (fun b hb => by
      obtain ⟨hbF, hpos⟩ := Finset.mem_filter.mp hb
      have hαp : 0 < α b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hβp : 0 < β b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      exact branch_pair_weight input b hR1 hrel (hα b hbF) (hβ b hbF) hαp hβp)
  rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 32)]
  have h' : ((32 * (∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card)) : ℕ) : ℚ) ≤
      (mixed32 q₁ q₂ (chart (taylorLength + 1) (shape f).chamber)
        (chart (taylorLength + 2) (shape f).chamber) : ℚ) := by exact_mod_cast h
  have hs : ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) =
      ((∑ b ∈ F', α b.surface * β b.surface * (b.weight * (D.points b).card) : ℕ) : ℚ) := by
    rw [← hsum]; push_cast; rfl
  rw [hs]
  push_cast at h' ⊢
  nlinarith [h']

end Low6969GateCount

end Merged_Low6969GateCount

-- merged module Low6969GateTwoCut
section Merged_Low6969GateTwoCut

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateTwoCut

open P3 (K)
open K1_13 (Row Shape shape InBox mixed32)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedTally (Data)
open scoped Polynomial BigOperators

def ClassCert (r a : ℕ) (cc v : ℚ) : Prop :=
  ∀ e m : ℕ, 1 ≤ e →
    ((r - a : ℕ) : ℚ) ^ 2 ≤ (1 - cc) * (((r - e * a - m : ℕ) : ℚ) * ((r - e * a - m : ℕ) : ℚ)) +
      (m : ℚ) * ((r - e * a - m : ℕ) : ℚ) + ((r - a : ℕ) : ℚ) * ((e : ℚ) * m) +
      cc * ((r - a : ℕ) : ℚ) * ((e : ℚ) * ((r - e * a - m : ℕ) : ℚ)) +
      v * ((r - a : ℕ) : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))

theorem classCert_zero (r : ℕ) : ClassCert r 0 0 0 := by
  intro e m he
  have h := Low6969GateCombine.class_zero r e m (r - 0 * e - m) he (by omega)
  simp only [Nat.zero_mul, Nat.zero_sub, Nat.sub_zero, Nat.cast_zero, sub_zero, zero_mul, one_mul, mul_zero,
    add_zero] at h ⊢
  nlinarith [h]

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

theorem two_cut_count_tilted (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (H G₁ G₂ sf : Row 4)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qf qH q₁ q₂ qs : Shape) (hbf : InBox (shape f) qf) (hbH : InBox (shape H) qH)
    (hb₁ : InBox (shape G₁) q₁) (hb₂ : InBox (shape G₂) q₂) (hbs : InBox (shape sf) qs)
    (hcf : Low48BentLattice.Chamber (qf, 0)) (hcH : Low48BentLattice.Chamber (qH, 0))
    (hc₁ : Low48BentLattice.Chamber (q₁, 0)) (hc₂ : Low48BentLattice.Chamber (q₂, 0))
    (hcs : Low48BentLattice.Chamber (qs, 0)) (r a : ℕ) (cc v : ℚ) (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1)
    (hv : 0 ≤ v) (hcert : ClassCert r a cc v)
    (e m : Ideal GeoJets → ℕ)
    (hf0 : f ≠ 0) (hH0 : H ≠ 0) (hG0 : G₁ ≠ 0) (hf0' : toGeneric f ≠ 0) (hH0' : toGeneric H ≠ 0)
    (hG0' : toGeneric G₁ ≠ 0) (hsf : sf ≠ 0) (hsf' : toGeneric sf ≠ 0)
    (hfH : IsRelPrime (toGeneric f) (toGeneric H)) (hfG : IsRelPrime (toGeneric f) (toGeneric G₁))
    (hHG : IsRelPrime (toGeneric H) (toGeneric G₁)) (hGG : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (hfs : IsRelPrime (toGeneric f) (toGeneric sf))
    (hef : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface + 1))
    (hmH : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface + 1))
    (hsfdef : sf = K1_13_6.separant f)
    (hQ₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₁)) r)
    (hQ₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₂)) r)
    (hρ : a ≤ r) :
    ((r - a : ℕ) : ℚ) ^ 2 * (∑ b ∈ F, ((b.weight * (D.points b).card : ℕ) : ℚ)) ≤
      (1 - cc) * ((Low6969Gate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920) +
      (Low6969Gate.tiltedPair (shape f).chamber qH q₁ : ℚ) / 1920 +
      ((r - a : ℕ) : ℚ) * ((Low6969Gate.tiltedPair (shape f).chamber qf qH : ℚ) / 1920) +
      cc * ((r - a : ℕ) : ℚ) *
        ((Low6969Gate.tiltedPair (shape f).chamber qf q₁ : ℚ) / 1920) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((Low6969Gate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    letI := b.base.isPrime
    rw [hsfdef]
    exact Low6969GateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
  have he1 : ∀ b ∈ F, 1 ≤ e b.surface := by
    intro b hb
    by_contra h0
    have h0' : e b.surface = 0 := by omega
    apply (hef b hb).2
    letI := b.base.isPrime
    rw [h0']
    unfold VanishesTo
    simp only [zero_add, pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ b.surface _).mpr
      (b.base.le (Ideal.subset_span (by simp)))
  have hgg := Low6969GateCount.pair_sum_tilted_rat D input F hF G₁ G₂ hG0' hG0 hGG htilt q₁ q₂ hb₁ hb₂ hc₁ hc₂ g g hg₁ hg₂
  have hmg := Low6969GateCount.pair_sum_tilted_rat D input F hF H G₁ hH0' hH0 hHG htilt qH q₁ hbH hb₁ hcH hc₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := Low6969GateCount.pair_sum_tilted_rat D input F hF f H hf0' hf0 hfH htilt qf qH hbf hbH hcf hcH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := Low6969GateCount.pair_sum_tilted_rat D input F hF f G₁ hf0' hf0 hfG htilt qf q₁ hbf hb₁ hcf hc₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := Low6969GateCount.pair_sum_tilted_rat D input F hF f sf hf0' hf0 hfs htilt qf qs hbf hbs hcf hcs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (Low6969Gate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := Low6969GateAssembly.combine_branches F Branch.surface
    (fun b => b.weight * (D.points b).card) e m g ((r - a : ℕ) : ℚ) cc v _ _ _ _ _ hc0 hc1 hv
    (Nat.cast_nonneg _)
    (fun b hb => by
      have := hcert (e b.surface) (m b.surface) (he1 b hb)
      simpa only [g] using this)
    hgg hmg hem heg hee'
  exact h

theorem two_cut_count_ordinary (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (H G₁ G₂ sf : Row 4)
    (qf qH q₁ q₂ qs : Shape) (hbf : InBox (shape f) qf) (hbH : InBox (shape H) qH)
    (hb₁ : InBox (shape G₁) q₁) (hb₂ : InBox (shape G₂) q₂) (hbs : InBox (shape sf) qs)
    (hcf : K1_13_6_2_3.ChamberBox qf) (hcH : K1_13_6_2_3.ChamberBox qH)
    (hc₁ : K1_13_6_2_3.ChamberBox q₁) (hc₂ : K1_13_6_2_3.ChamberBox q₂)
    (hcs : K1_13_6_2_3.ChamberBox qs) (r a : ℕ) (cc v : ℚ) (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1)
    (hv : 0 ≤ v) (hcert : ClassCert r a cc v)
    (e m : Ideal GeoJets → ℕ)
    (hf0 : f ≠ 0) (hH0 : H ≠ 0) (hG0 : G₁ ≠ 0) (hf0' : toGeneric f ≠ 0) (hH0' : toGeneric H ≠ 0)
    (hG0' : toGeneric G₁ ≠ 0) (hsf : sf ≠ 0) (hsf' : toGeneric sf ≠ 0)
    (hfH : IsRelPrime (toGeneric f) (toGeneric H)) (hfG : IsRelPrime (toGeneric f) (toGeneric G₁))
    (hHG : IsRelPrime (toGeneric H) (toGeneric G₁)) (hGG : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (hfs : IsRelPrime (toGeneric f) (toGeneric sf))
    (hef : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric f) (e b.surface + 1))
    (hmH : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface) ∧
      ¬ @VanishesTo _ _ b.surface b.base.isPrime (toGeneric H) (m b.surface + 1))
    (hsfdef : sf = K1_13_6.separant f)
    (hQ₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₁)) r)
    (hQ₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime
      ((toGeneric f) ^ a * (toGeneric H * toGeneric G₂)) r)
    (hρ : a ≤ r) :
    ((r - a : ℕ) : ℚ) ^ 2 * (∑ b ∈ F, ((b.weight * (D.points b).card : ℕ) : ℚ)) ≤
      (1 - cc) * ((mixed32 q₁ q₂ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      (mixed32 qH q₁ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 +
      ((r - a : ℕ) : ℚ) * ((mixed32 qf qH (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      cc * ((r - a : ℕ) : ℚ) *
        ((mixed32 qf q₁ (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((mixed32 qf qs (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    letI := b.base.isPrime
    rw [hsfdef]
    exact Low6969GateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact Low6969GateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
  have he1 : ∀ b ∈ F, 1 ≤ e b.surface := by
    intro b hb
    by_contra h0
    have h0' : e b.surface = 0 := by omega
    apply (hef b hb).2
    letI := b.base.isPrime
    rw [h0']
    unfold VanishesTo
    simp only [zero_add, pow_one]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ b.surface _).mpr
      (b.base.le (Ideal.subset_span (by simp)))
  have hgg := Low6969GateCount.pair_sum_ordinary_rat D input F hF G₁ G₂ hG0' hG0 hGG q₁ q₂ hc₁ hc₂ hb₁ hb₂ g g hg₁ hg₂
  have hmg := Low6969GateCount.pair_sum_ordinary_rat D input F hF H G₁ hH0' hH0 hHG qH q₁ hcH hc₁ hbH hb₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := Low6969GateCount.pair_sum_ordinary_rat D input F hF f H hf0' hf0 hfH qf qH hcf hcH hbf hbH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := Low6969GateCount.pair_sum_ordinary_rat D input F hF f G₁ hf0' hf0 hfG qf q₁ hcf hc₁ hbf hb₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := Low6969GateCount.pair_sum_ordinary_rat D input F hF f sf hf0' hf0 hfs qf qs hcf hcs hbf hbs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (mixed32 qf qs (K1_13.chart (Low6969Prices.taylorLength + 1) (shape f).chamber) (K1_13.chart (Low6969Prices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := Low6969GateAssembly.combine_branches F Branch.surface
    (fun b => b.weight * (D.points b).card) e m g ((r - a : ℕ) : ℚ) cc v _ _ _ _ _ hc0 hc1 hv
    (Nat.cast_nonneg _)
    (fun b hb => by
      have := hcert (e b.surface) (m b.surface) (he1 b hb)
      simpa only [g] using this)
    hgg hmg hem heg hee'
  exact h

theorem mark_bound_of_good {ρ N A R : ℚ} (hρ : 0 < ρ) (h : ρ ^ 2 * N ≤ R) (hgood : R ≤ A * ρ ^ 2) :
    N ≤ A := by
  have h2 : ρ ^ 2 * N ≤ ρ ^ 2 * A := by nlinarith [h, hgood]
  exact le_of_mul_le_mul_left h2 (by positivity)

end Low6969GateTwoCut

end Merged_Low6969GateTwoCut

-- merged module Low6969GateClass
section Merged_Low6969GateClass

set_option autoImplicit false

namespace Low6969GateClass

open Low6969GateTwoCut

def P0 (ρ a cc v : ℚ) (e : ℚ) : ℚ :=
  (1 - cc) * (ρ - (e - 1) * a) ^ 2 + cc * ρ * e * (ρ - (e - 1) * a) + v * ρ ^ 2 * (e * (e - 1)) - ρ ^ 2

def P1 (ρ a v : ℚ) (e : ℚ) : ℚ :=
  ρ * e * (ρ - (e - 1) * a) + v * ρ ^ 2 * (e * (e - 1)) - ρ ^ 2

theorem classCert_of_checks (r a : ℕ) (ha : a ≤ r) (cc v : ℚ) (hc0 : 0 ≤ cc) (hv : 0 ≤ v)
    (H1 : ∀ e : ℕ, 1 ≤ e → ((e : ℚ) - 1) * a < ((r - a : ℕ) : ℚ) →
      0 ≤ P0 ((r - a : ℕ) : ℚ) a cc v e ∧ 0 ≤ P1 ((r - a : ℕ) : ℚ) a v e)
    (H2 : ∀ e : ℕ, 1 ≤ e → ((r - a : ℕ) : ℚ) ≤ ((e : ℚ) - 1) * a →
      ((r - a : ℕ) : ℚ) ^ 2 ≤ v * ((r - a : ℕ) : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))) :
    ClassCert r a cc v := by
  intro e m he
  set ρ : ℚ := ((r - a : ℕ) : ℚ) with hρ
  have hρnn : 0 ≤ ρ := Nat.cast_nonneg _
  have heq : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hρr : ρ = (r : ℚ) - a := by rw [hρ, Nat.cast_sub ha]
  set R : ℚ := ρ - ((e : ℚ) - 1) * a with hR
  have hee : 0 ≤ (e : ℚ) * ((e : ℚ) - 1) := mul_nonneg (by linarith) (by linarith)
  have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg _
  have hv' : 0 ≤ v * ρ ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) :=
    mul_nonneg (mul_nonneg hv (sq_nonneg _)) hee
  by_cases hRpos : ((e : ℚ) - 1) * a < ρ
  · -- R > 0
    have hR0 : 0 < R := by rw [hR]; linarith
    obtain ⟨h0, h1⟩ := H1 e he hRpos
    by_cases hmR : (m : ℚ) < R
    · -- g = R - m > 0
      have hg : ((r - e * a - m : ℕ) : ℚ) = R - m := by
        have hle : e * a + m ≤ r := by
          have : (e : ℚ) * a + m ≤ r := by
            have h' := hmR; rw [hR, hρr] at h'; linarith
          exact_mod_cast this
        rw [Nat.sub_sub, Nat.cast_sub hle]; push_cast; rw [hR, hρr]; ring
      rw [hg]
      set g : ℚ := R - m with hgdef
      have hg0 : 0 < g := by rw [hgdef]; linarith
      have hmg : (m : ℚ) = R - g := by rw [hgdef]; ring
      have hgR : g ≤ R := by rw [hgdef]; linarith
      have key : R * (((1 - cc) * (g * g) + (m : ℚ) * g + ρ * ((e : ℚ) * m) + cc * ρ * ((e : ℚ) * g) +
          v * ρ ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))) - ρ ^ 2) =
          (R - g) * P1 ρ a v e + g * P0 ρ a cc v e + R * cc * g * (R - g) := by
        unfold P0 P1
        rw [hmg, ← hR]
        ring
      have hpos : 0 ≤ (R - g) * P1 ρ a v e + g * P0 ρ a cc v e + R * cc * g * (R - g) := by
        have := mul_nonneg (sub_nonneg.mpr hgR) h1
        have := mul_nonneg hg0.le h0
        have := mul_nonneg (mul_nonneg (mul_nonneg hR0.le hc0) hg0.le) (sub_nonneg.mpr hgR)
        linarith
      have hF : 0 ≤ ((1 - cc) * (g * g) + (m : ℚ) * g + ρ * ((e : ℚ) * m) + cc * ρ * ((e : ℚ) * g) +
          v * ρ ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))) - ρ ^ 2 := by
        by_contra hneg
        push_neg at hneg
        have := mul_neg_of_pos_of_neg hR0 hneg
        linarith
      show ρ ^ 2 ≤ _
      linarith
    · -- m ≥ R, g = 0
      have hg : r - e * a - m = 0 := by
        have : (r : ℚ) ≤ e * a + m := by
          have h' := hmR; push_neg at h'; rw [hR, hρr] at h'; linarith
        have h' : r ≤ e * a + m := by exact_mod_cast this
        omega
      rw [hg]
      push_neg at hmR
      show ρ ^ 2 ≤ _
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      have h1' := h1
      unfold P1 at h1'
      have hm' : ρ * (e : ℚ) * R ≤ ρ * e * m := by
        exact mul_le_mul_of_nonneg_left hmR (mul_nonneg hρnn (by linarith))
      rw [← hR] at h1'
      nlinarith [hm', h1']
  · -- R ≤ 0
    push_neg at hRpos
    have h2 := H2 e he hRpos
    have hg : r - e * a - m = 0 := by
      have : (r : ℚ) ≤ e * a + m := by rw [hρr] at hRpos; linarith
      have h' : r ≤ e * a + m := by exact_mod_cast this
      omega
    rw [hg]
    show ρ ^ 2 ≤ _
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    have hmn : 0 ≤ ρ * ((e : ℚ) * m) := mul_nonneg hρnn (mul_nonneg (by linarith) hm0)
    linarith

end Low6969GateClass

end Merged_Low6969GateClass

-- merged module Low6969GateClassTable
section Merged_Low6969GateClassTable

set_option autoImplicit false

namespace Low6969GateClassTable

open Low6969GateTwoCut Low6969GateClass

def okE (ρ a cn vn e : ℤ) : Bool :=
  let R := ρ - (e - 1) * a
  decide (0 ≤ 10000000 * (2 * ρ - cn) * R ^ 2 + 10000000 * cn * ρ * e * R + 2 * ρ * (vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2)) &&
  decide (0 ≤ 10000000 * ρ * e * R + vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2)

def pairOK (r a k vn : ℕ) : Bool :=
  decide (1 ≤ a ∧ a < r) &&
    (let ρ : ℕ := r - a
     let cn : ℤ := min (2 * (ρ : ℤ)) ((k : ℤ) * a)
     let e0 : ℕ := (ρ + a - 1) / a + 1
     ((List.range (e0 - 1)).all fun i => okE ρ a cn vn ((i : ℤ) + 1)) &&
       decide (10000000 * (ρ : ℤ) ^ 2 ≤ (vn : ℤ) * (ρ : ℤ) ^ 2 * ((e0 : ℤ) * ((e0 : ℤ) - 1))))

theorem P0_scaled (ρ a cn vn : ℚ) (hρ : ρ ≠ 0) (e : ℚ) :
    P0 ρ a (cn / (2 * ρ)) (vn / 10000000) e =
      (10000000 * (2 * ρ - cn) * (ρ - (e - 1) * a) ^ 2 + 10000000 * cn * ρ * e * (ρ - (e - 1) * a) +
        2 * ρ * (vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2)) / (2 * ρ * 10000000) := by
  unfold P0
  field_simp
  ring

theorem P1_scaled (ρ a vn : ℚ) (e : ℚ) :
    P1 ρ a (vn / 10000000) e =
      (10000000 * ρ * e * (ρ - (e - 1) * a) + vn * ρ ^ 2 * (e * (e - 1)) - 10000000 * ρ ^ 2) / 10000000 := by
  unfold P1
  field_simp

theorem okE_P (ρ a e : ℕ) (cn : ℤ) (vn : ℕ) (hρ : 0 < ρ) (h : okE ρ a cn vn e = true) :
    0 ≤ P0 (ρ : ℚ) a ((cn : ℚ) / (2 * ρ)) ((vn : ℚ) / 10000000) e ∧
      0 ≤ P1 (ρ : ℚ) a ((vn : ℚ) / 10000000) e := by
  unfold okE at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, h1⟩ := h
  have hρq : (ρ : ℚ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρpos : (0 : ℚ) < ρ := by exact_mod_cast hρ
  constructor
  · rw [P0_scaled _ _ _ _ hρq]
    apply div_nonneg
    · have := Int.cast_nonneg (R := ℚ) h0
      push_cast at this
      linarith
    · positivity
  · rw [P1_scaled]
    apply div_nonneg
    · have := Int.cast_nonneg (R := ℚ) h1
      push_cast at this
      linarith
    · positivity

theorem pairOK_sound {r a k vn : ℕ} (h : pairOK r a k vn = true) :
    ClassCert r a (((min (2 * ((r - a : ℕ) : ℤ)) ((k : ℤ) * a) : ℤ) : ℚ) / (2 * ((r - a : ℕ) : ℚ)))
      ((vn : ℚ) / 10000000) := by
  unfold pairOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha1, har⟩, hall, htail⟩ := h
  set ρ : ℕ := r - a with hρdef
  have hρ : 0 < ρ := by omega
  set cn : ℤ := min (2 * (ρ : ℤ)) ((k : ℤ) * a) with hcn
  set e0 : ℕ := (ρ + a - 1) / a + 1 with he0
  have hρq : (0 : ℚ) < ρ := by exact_mod_cast hρ
  have hcn0 : 0 ≤ cn := by rw [hcn]; positivity
  apply Low6969GateClass.classCert_of_checks r a (by omega)
  · apply div_nonneg
    · exact_mod_cast hcn0
    · positivity
  · positivity
  · -- H1
    intro e he hlt
    have hlt' : (e - 1) * a < ρ := by
      have : (((e - 1 : ℕ) : ℚ)) * a < ρ := by
        rw [Nat.cast_sub he]; push_cast; exact hlt
      exact_mod_cast this
    have hea : e * a ≤ ρ + a - 1 := by
      have : e * a = (e - 1) * a + a := by
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        simp [Nat.succ_mul]
      omega
    have hel : e ≤ (ρ + a - 1) / a := (Nat.le_div_iff_mul_le (by omega)).mpr hea
    have hmem : e - 1 < e0 - 1 := by omega
    have hok := List.all_eq_true.mp hall (e - 1) (List.mem_range.mpr hmem)
    have hcast : (((e - 1 : ℕ) : ℤ) + 1) = (e : ℤ) := by omega
    rw [hcast] at hok
    have := okE_P ρ a e cn vn hρ (by simpa using hok)
    simpa using this
  · -- H2
    intro e he hge
    have hge' : ρ ≤ (e - 1) * a := by
      have : (ρ : ℚ) ≤ (((e - 1 : ℕ) : ℚ)) * a := by
        rw [Nat.cast_sub he]; push_cast; exact hge
      exact_mod_cast this
    have he0le : e0 ≤ e := by
      have : (ρ + a - 1) / a ≤ e - 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        have : (e - 1) * a + (a - 1) ≥ ρ + a - 1 := by omega
        nlinarith [this]
      omega
    have hs : (10000000 : ℤ) * (ρ : ℤ) ^ 2 ≤ (vn : ℤ) * (ρ : ℤ) ^ 2 * ((e : ℤ) * ((e : ℤ) - 1)) := by
      have h0 : (e0 : ℤ) * ((e0 : ℤ) - 1) ≤ (e : ℤ) * ((e : ℤ) - 1) := by
        have : (e0 : ℤ) ≤ e := by exact_mod_cast he0le
        have h1 : 1 ≤ e0 := by rw [he0]; exact Nat.le_add_left _ _
        have : (1 : ℤ) ≤ e0 := by exact_mod_cast h1
        nlinarith
      have hv0 : 0 ≤ (vn : ℤ) * (ρ : ℤ) ^ 2 := by positivity
      calc (10000000 : ℤ) * (ρ : ℤ) ^ 2 ≤ (vn : ℤ) * (ρ : ℤ) ^ 2 * ((e0 : ℤ) * ((e0 : ℤ) - 1)) := htail
        _ ≤ _ := mul_le_mul_of_nonneg_left h0 hv0
    have hq : (10000000 : ℚ) * (ρ : ℚ) ^ 2 ≤ (vn : ℚ) * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) := by
      exact_mod_cast hs
    show (ρ : ℚ) ^ 2 ≤ (vn : ℚ) / 10000000 * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))
    have : (vn : ℚ) / 10000000 * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) =
        (vn : ℚ) * (ρ : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) / 10000000 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith

def decode (w a : ℕ) : ℕ × ℕ :=
  let s := (w / 256 / 2 ^ (28 * (a - 1))) % 2 ^ 28
  (s % 16, s / 16)

def levelOK (r w : ℕ) : Bool :=
  (List.range (w % 256)).all fun i => pairOK r (i + 1) (decode w (i + 1)).1 (decode w (i + 1)).2

def tableOK : ℕ → List ℕ → Bool
  | _, [] => true
  | r, w :: ws => levelOK r w && tableOK (r + 1) ws



theorem tableOK_level : ∀ {ws : List ℕ} {r0 : ℕ}, tableOK r0 ws = true → ∀ j, j < ws.length →
    levelOK (r0 + j) (ws.getD j 0) = true := by
  intro ws
  induction ws with
  | nil => intro r0 _ j hj; simp at hj
  | cons w ws ih =>
    intro r0 h j hj
    simp only [tableOK, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

def lookup (r0 : ℕ) (ws : List ℕ) (r a : ℕ) : Option (ℕ × ℕ) :=
  if r0 ≤ r ∧ r - r0 < ws.length ∧ 1 ≤ a ∧ a ≤ ws.getD (r - r0) 0 % 256 then
    some (decode (ws.getD (r - r0) 0) a)
  else none

theorem table_sound {r0 : ℕ} {ws : List ℕ} (h : tableOK r0 ws = true) {r a k vn : ℕ}
    (hl : lookup r0 ws r a = some (k, vn)) :
    ClassCert r a (((min (2 * ((r - a : ℕ) : ℤ)) ((k : ℤ) * a) : ℤ) : ℚ) / (2 * ((r - a : ℕ) : ℚ)))
      ((vn : ℚ) / 10000000) := by
  unfold lookup at hl
  split_ifs at hl with hc
  obtain ⟨hr0, hrl, ha1, hamax⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl⟩ := hl
  have hj := tableOK_level h (r - r0) hrl
  unfold levelOK at hj
  have hmem : a - 1 ∈ List.range (ws.getD (r - r0) 0 % 256) := List.mem_range.mpr (by omega)
  have hp := List.all_eq_true.mp hj (a - 1) hmem
  have hr : r0 + (r - r0) = r := by omega
  have hae : a - 1 + 1 = a := by omega
  rw [hr, hae] at hp
  exact pairOK_sound hp

end Low6969GateClassTable

end Merged_Low6969GateClassTable

-- merged module Low6969GateCertCF
section Merged_Low6969GateCertCF

set_option autoImplicit false

namespace Low6969GateCertCF
open Low6969GateTwoCut Low6969GateClass

theorem cf_sound (r a : ℕ) (ha : a < r) (v : ℚ) (hv : (a : ℚ) ^ 2 ≤ v * ((r - a : ℕ) : ℚ) ^ 2) :
    ClassCert r a 1 v := by
  have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt ha
  set ρ : ℚ := ((r - a : ℕ) : ℚ) with hρd
  have hρr : ρ = (r : ℚ) - a := by rw [hρd, Nat.cast_sub ha.le]
  have hv0 : 0 ≤ v := by
    by_contra h
    push_neg at h
    nlinarith [sq_nonneg (a : ℚ), mul_pos hρ hρ, mul_neg_of_neg_of_pos h (mul_pos hρ hρ)]
  apply Low6969GateClass.classCert_of_checks r a ha.le 1 v (by norm_num) hv0
  · intro e he hlt
    have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
    set u : ℚ := (e : ℚ) - 1 with hu
    have hu0 : 0 ≤ u := by rw [hu]; linarith
    have hlt' : u * (a : ℚ) < ρ := hlt
    have hR : 0 < ρ - u * a := sub_pos.mpr hlt'
    have key : 0 ≤ ρ * (u + 1) * (ρ - u * a) + v * ρ ^ 2 * ((u + 1) * u) - ρ ^ 2 := by
      have h1 : ρ * (u + 1) * (ρ - u * a) + v * ρ ^ 2 * ((u + 1) * u) - ρ ^ 2 =
          ρ * u * (ρ - (u + 1) * a + v * ρ * (u + 1)) := by ring
      rw [h1]
      have h2 : 0 ≤ ρ - (u + 1) * a + v * ρ * (u + 1) := by
        have h3 : (u + 1) * a * (ρ - a) ≤ ρ * ρ := by
          have : (u + 1) * a < ρ + a := by nlinarith [hlt']
          have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg _
          by_cases hρa : (a : ℚ) ≤ ρ
          · nlinarith [mul_le_mul_of_nonneg_right this.le (sub_nonneg.mpr hρa)]
          · push_neg at hρa
            have : (u + 1) * a * (ρ - a) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) ha0) (by linarith)
            nlinarith [mul_pos hρ hρ]
        have h4 : (a : ℚ) ^ 2 * (u + 1) ≤ v * ρ * (u + 1) * ρ := by nlinarith [mul_le_mul_of_nonneg_right hv (by linarith : (0 : ℚ) ≤ u + 1)]
        have h5 : 0 ≤ (ρ - (u + 1) * a + v * ρ * (u + 1)) * ρ := by nlinarith
        exact nonneg_of_mul_nonneg_left h5 hρ
      positivity
    constructor
    · unfold P0; simp only [hu] at key ⊢; nlinarith [key]
    · unfold P1; simp only [hu] at key ⊢; nlinarith [key]
  · intro e he hge
    have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
    have hu0 : (1 : ℚ) ≤ e := he'
    have hge' : ρ ≤ ((e : ℚ) - 1) * a := hge
    have : ρ ^ 2 ≤ v * ρ ^ 2 * ((e : ℚ) * ((e : ℚ) - 1)) := by
      have hea : ρ ≤ ((e : ℚ) - 1) * a := hge'
      have ha0 : (0 : ℚ) < a := by
        by_contra h; push_neg at h
        have : (a : ℚ) = 0 := le_antisymm h (Nat.cast_nonneg _)
        rw [this] at hea; simp at hea; linarith
      have hee : ρ ^ 2 ≤ ((e : ℚ) - 1) ^ 2 * a ^ 2 := by nlinarith
      have hee2 : ((e : ℚ) - 1) ^ 2 ≤ (e : ℚ) * ((e : ℚ) - 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hv (mul_nonneg (by linarith : (0 : ℚ) ≤ e) (by linarith : (0 : ℚ) ≤ (e : ℚ) - 1)),
        mul_nonneg hρ.le hρ.le]
    exact this

def cvOf (r0 : ℕ) (ws : List ℕ) (r a : ℕ) : ℕ × ℕ :=
  bif Nat.beq a 0 then (0, 0)
  else match Low6969GateClassTable.lookup r0 ws r a with
    | some (k, vn) => (min (2 * (r - a)) (k * a), vn)
    | none => (2 * (r - a), (10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a)))

theorem ceil_mul (N D : ℕ) (hD : 0 < D) : N ≤ ((N + D - 1) / D) * D := by
  have h1 := Nat.div_add_mod (N + D - 1) D
  have h2 := Nat.mod_lt (N + D - 1) hD
  rw [Nat.mul_comm] at h1
  omega

noncomputable def certF (r0 : ℕ) (ws : List ℕ) (r a : ℕ) : ℚ × ℚ :=
  (((cvOf r0 ws r a).1 : ℚ) / (2 * ((r - a : ℕ) : ℚ)), ((cvOf r0 ws r a).2 : ℚ) / 10000000)

theorem cvOf_le (r0 : ℕ) (ws : List ℕ) (r a : ℕ) : (cvOf r0 ws r a).1 ≤ 2 * (r - a) := by
  unfold cvOf
  cases h : Nat.beq a 0
  · simp only [Bool.cond_false]
    split <;> simp
  · simp

theorem certF_bounds (r0 : ℕ) (ws : List ℕ) (r a : ℕ) :
    0 ≤ (certF r0 ws r a).1 ∧ (certF r0 ws r a).1 ≤ 1 ∧ 0 ≤ (certF r0 ws r a).2 := by
  unfold certF
  refine ⟨by positivity, ?_, by positivity⟩
  by_cases hρ : r - a = 0
  · simp [hρ]
  · have hρq : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hρ
    rw [div_le_one (by positivity)]
    exact_mod_cast cvOf_le r0 ws r a

theorem certF_class {r0 : ℕ} {ws : List ℕ} (ht : Low6969GateClassTable.tableOK r0 ws = true) {r a : ℕ} (ha : a < r) :
    ClassCert r a (certF r0 ws r a).1 (certF r0 ws r a).2 := by
  unfold certF cvOf
  by_cases h0 : a = 0
  · subst h0
    simpa using classCert_zero r
  · have hb : Nat.beq a 0 = false := by
      rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨n, hn⟩
      rw [hn]; rfl
    simp only [hb, Bool.cond_false]
    split
    · rename_i k vn hl
      have e : (((min (2 * (r - a)) (k * a) : ℕ)) : ℚ) =
          (((min (2 * ((r - a : ℕ) : ℤ)) ((k : ℤ) * a) : ℤ)) : ℚ) := by
        have : ((min (2 * (r - a)) (k * a) : ℕ) : ℤ) = min (2 * ((r - a : ℕ) : ℤ)) ((k : ℤ) * a) := by
          push_cast; rfl
        exact_mod_cast this
      show ClassCert r a (((min (2 * (r - a)) (k * a) : ℕ) : ℚ) / (2 * ((r - a : ℕ) : ℚ))) ((vn : ℚ) / 10000000)
      rw [e]
      exact Low6969GateClassTable.table_sound ht hl
    · rename_i hl
      simp only
      have hρ : 0 < r - a := Nat.sub_pos_of_lt ha
      have hρq : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast hρ
      have e1 : ((2 * (r - a) : ℕ) : ℚ) / (2 * ((r - a : ℕ) : ℚ)) = 1 := by
        push_cast; field_simp
      rw [e1]
      apply cf_sound r a ha
      have hq : (a : ℚ) ^ 2 * 10000000 ≤ (((10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a)) : ℕ) : ℚ) *
          ((r - a : ℕ) : ℚ) ^ 2 := by
        have h2 := ceil_mul (10000000 * a * a) ((r - a) * (r - a)) (Nat.mul_pos hρ hρ)
        have h3 : ((10000000 * a * a : ℕ) : ℚ) ≤ ((((10000000 * a * a + (r - a) * (r - a) - 1) / ((r - a) * (r - a))) * ((r - a) * (r - a)) : ℕ) : ℚ) := by
          exact_mod_cast h2
        push_cast at h3 ⊢
        nlinarith [h3]
      push_cast
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 10000000)]
      linarith

end Low6969GateCertCF

end Merged_Low6969GateCertCF
end Z6969Source2417

-- Source: ProximityPrize.SubmissionLower.Low6969GateRows
section Z6969Source2418
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateFlat
section Merged_Low6969GateFlat

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateFlat

open Low6969SharedRational (toGeometric FractionJet)
open K1_13_6 (GenericField GeoField GeoJets)
open K1_13_5_4_4 (regular_cut_of_flat_map)
open K1_13_6_2_4_4 (relPrime_of_regular)

theorem pair_regular_fraction {F G : FractionJet} (hrel : IsRelPrime F G) :
    IsLeftRegular (Ideal.Quotient.mk (Ideal.span {F}) G) := by
  apply (isLeftRegular_iff_right_eq_zero_of_mul).mpr
  intro x hx
  obtain ⟨D, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (hrel.dvd_of_dvd_mul_left hx))

theorem isRelPrime_toGeometric {G₁ G₂ : FractionJet} (h₁ : G₁ ≠ 0)
    (hrel : IsRelPrime G₁ G₂) : IsRelPrime (toGeometric G₁) (toGeometric G₂) := by
  have hreg := pair_regular_fraction hrel
  have hf : IsSMulRegular (FractionJet) G₁ := by
    intro x y hxy
    exact mul_left_cancel₀ h₁ hxy
  have hflat : (algebraMap GenericField GeoField).Flat := by
    letI : Algebra GenericField GeoField := (algebraMap GenericField GeoField).toAlgebra
    have h : Module.Flat GenericField GeoField := inferInstance
    exact h
  have h2 := regular_cut_of_flat_map (algebraMap GenericField GeoField) hflat hf hreg
  have hne : toGeometric G₁ ≠ 0 := by
    intro h
    apply h₁
    exact MvPolynomial.map_injective _ (algebraMap GenericField GeoField).injective
      (h.trans (map_zero _).symm)
  exact relPrime_of_regular hne h2

end Low6969GateFlat

end Merged_Low6969GateFlat

-- merged module Low6969GateClear
section Merged_Low6969GateClear

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateClear

open Low6969SharedRational (FractionJet toGeometric toFraction clear_denominators fraction_geometric)
open K1_13 (Row shape Geom)
open scoped Polynomial
open K1_13_6 (GeoJets GeoField toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969SharedPrice (coord)
open Low6969SharedChooseCut (weight_coord)


theorem coord_eq_shp (A0' : Row 4) (A0 : FractionJet) (h : A0'.support = A0.support) (i : Fin 3) :
    coord (shape A0') i = Low6969GateShape.shp i A0 := by
  rw [weight_coord]
  unfold Low6969GateShape.shp MvPolynomial.weightedTotalDegree
  rw [h]
  fin_cases i <;> rfl

theorem vanishesTo_C_mul (P : Ideal GeoJets) [P.IsPrime] {u : GeoField} (hu : u ≠ 0) {B0 : GeoJets} {n : ℕ} :
    VanishesTo P (MvPolynomial.C u * B0) n ↔ VanishesTo P B0 n := by
  constructor
  · intro h
    have hu' : MvPolynomial.C u⁻¹ * (MvPolynomial.C u * B0) = B0 := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hu, MvPolynomial.C_1, one_mul]
    rw [← hu']
    unfold VanishesTo at *
    change algebraMap GeoJets (Localization.AtPrime P) _ ∈ _ at h ⊢
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ h
  · intro h
    unfold VanishesTo at *
    change algebraMap GeoJets (Localization.AtPrime P) _ ∈ _ at h ⊢
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ h

theorem isRelPrime_C_mul_right {u : GeoField} (hu : u ≠ 0) {A0 B0 : GeoJets} (h : IsRelPrime A0 B0) :
    IsRelPrime A0 (MvPolynomial.C u * B0) := by
  intro d hd1 hd2
  have hc : IsUnit (MvPolynomial.C u : GeoJets) := (Ne.isUnit hu).map MvPolynomial.C
  exact h hd1 ((hc.dvd_mul_left).mp hd2)

theorem isRelPrime_C_mul_left {u : GeoField} (hu : u ≠ 0) {A0 B0 : GeoJets} (h : IsRelPrime A0 B0) :
    IsRelPrime (MvPolynomial.C u * A0) B0 := by
  intro d hd1 hd2
  have hc : IsUnit (MvPolynomial.C u : GeoJets) := (Ne.isUnit hu).map MvPolynomial.C
  exact h ((hc.dvd_mul_left).mp hd1) hd2

end Low6969GateClear

end Merged_Low6969GateClear

-- merged module Low6969GateRows
section Merged_Low6969GateRows

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateRows

open Low6969SharedRational (FractionJet toGeometric toFraction fraction_geometric)
open K1_13 (Row shape Geom)
open K1_13_6 (GeoJets GeoField GenericField toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969SharedPrice (coord)
open scoped Polynomial

theorem shp_pow {F : Type*} [Field F] {p : MvPolynomial (Fin 4) F} (hp : p ≠ 0) (a : ℕ) (i : Fin 3) :
    Low6969GateShape.shp i (p ^ a) = a * Low6969GateShape.shp i p := by
  induction a with
  | zero =>
    simp [Low6969GateShape.shp, MvPolynomial.weightedTotalDegree]
  | succ a ih =>
    rw [pow_succ, Low6969GateShape.shp_mul (pow_ne_zero _ hp) hp, ih]; ring

theorem support_toFraction (f : Row 4) : (toFraction f).support = f.support :=
  MvPolynomial.support_map_of_injective f (IsFractionRing.injective (Polynomial Geom) GenericField)

theorem shp_toFraction (f : Row 4) (i : Fin 3) :
    Low6969GateShape.shp i (toFraction f) = coord (shape f) i :=
  (Low6969GateClear.coord_eq_shp f (toFraction f) (support_toFraction f).symm i).symm

theorem toFraction_ne_zero {f : Row 4} (hf : f ≠ 0) : toFraction f ≠ 0 := by
  intro h
  apply hf
  exact MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
    (h.trans (map_zero _).symm)

theorem toFraction_not_unit {f : Row 4} (hdeg : 0 < f.totalDegree) : ¬ IsUnit (toFraction f) := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced]
  have : (toFraction f).totalDegree = f.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [support_toFraction]
  omega

theorem isRelPrime_scaled {a b : FractionJet} (ha : a ≠ 0) (hrel : IsRelPrime a b) {a' b' : Row 4} {ua ub : GeoField}
    (hua : ua ≠ 0) (hub : ub ≠ 0) (ha' : toGeneric a' = MvPolynomial.C ua * toGeometric a)
    (hb' : toGeneric b' = MvPolynomial.C ub * toGeometric b) :
    IsRelPrime (toGeneric a') (toGeneric b') := by
  have h := Low6969GateFlat.isRelPrime_toGeometric ha hrel
  rw [ha', hb']
  exact Low6969GateClear.isRelPrime_C_mul_left hua (Low6969GateClear.isRelPrime_C_mul_right hub h)

theorem clear_frac (X0 : FractionJet) :
    ∃ X' : Row 4, X'.support = X0.support ∧ ∃ c : GenericField, c ≠ 0 ∧
      toFraction X' = MvPolynomial.C c * X0 := by
  obtain ⟨d, Q, hd, hS, hQ⟩ := Low6969SharedRational.clear_denominators X0
  refine ⟨Q, hS, algebraMap (Polynomial Geom) GenericField d, ?_, hQ⟩
  intro h
  exact hd ((IsFractionRing.injective (Polynomial Geom) GenericField) (h.trans (map_zero _).symm))

theorem toGeneric_clear {X' : Row 4} {X0 : FractionJet} {c : GenericField}
    (h : toFraction X' = MvPolynomial.C c * X0) :
    toGeneric X' = MvPolynomial.C (algebraMap GenericField GeoField c) * toGeometric X0 := by
  rw [← fraction_geometric, h, map_mul]
  simp [toGeometric]

theorem algebraMap_ne_zero {c : GenericField} (hc : c ≠ 0) : algebraMap GenericField GeoField c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap GenericField GeoField).injective).mpr hc

set_option maxHeartbeats 1600000 in
theorem rows_from_subspace [Infinite GenericField] (f : Row 4) (hfirr : Irreducible f)
    (hdeg : 0 < f.totalDegree) (U : Submodule GenericField FractionJet) (hU : U ≠ ⊥) (r : ℕ)
    (S : Finset (Ideal GeoJets)) (hS : ∀ P ∈ S, P.IsPrime)
    (hcontact : ∀ Q ∈ U, ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) (toGeometric Q) r)
    (B : Fin 3 → ℕ) (hB : ∀ Q ∈ U, ∀ i, Low6969GateShape.shp i Q ≤ B i) :
    ∃ (a : ℕ) (H G₁ G₂ : Row 4), H ≠ 0 ∧ G₁ ≠ 0 ∧
      IsRelPrime (toGeneric f) (toGeneric H) ∧ IsRelPrime (toGeneric f) (toGeneric G₁) ∧
      IsRelPrime (toGeneric H) (toGeneric G₁) ∧ IsRelPrime (toGeneric G₁) (toGeneric G₂) ∧
      (∀ (P : Ideal GeoJets) (hP : P ∈ S), @VanishesTo _ _ P (hS P hP)
        ((toGeneric f) ^ a * (toGeneric H * toGeneric G₁)) r) ∧
      (∀ (P : Ideal GeoJets) (hP : P ∈ S), @VanishesTo _ _ P (hS P hP)
        ((toGeneric f) ^ a * (toGeneric H * toGeneric G₂)) r) ∧
      (∀ i, coord (shape G₁) i ≤ B i - (a * coord (shape f) i + coord (shape H) i)) ∧
      (∀ i, coord (shape G₂) i ≤ B i - (a * coord (shape f) i + coord (shape H) i)) ∧
      Module.finrank GenericField U ≤
        Low6969GateShape.free (fun i => B i - (a * coord (shape f) i + coord (shape H) i)) ∧
      (∀ i, a * coord (shape f) i + coord (shape H) i ≤ B i) ∧
      (coord (shape H) 2 ≤ coord (shape H) 0 ∧ 3 * coord (shape H) 2 ≤ coord (shape H) 1 ∧
        coord (shape H) 1 ≤ 2 * coord (shape H) 0 + coord (shape H) 2) := by
  classical
  have hf0 : f ≠ 0 := hfirr.ne_zero
  have hfF0 := toFraction_ne_zero hf0
  have hfFn := toFraction_not_unit hdeg
  obtain ⟨g0, hg0, V', hV', hdiv, hno⟩ := Low6969GateGcd.gcd_split U hU
  obtain ⟨a, h', hgh, hnd⟩ := Low6969GateGcd.split_power_nonunit (toFraction f) g0 hfFn hg0
  have hh0 : h' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hgh
    exact hg0 hgh
  have hT0 : toFraction f * h' ≠ 0 := mul_ne_zero hfF0 hh0
  have hTn : ¬ IsUnit (toFraction f * h') := fun h => hfFn (isUnit_of_mul_isUnit_left h)
  obtain ⟨G1, hG1, G2, hG2, hG10, hrelT1, hrel12⟩ := Low6969GateGcd.two_general V' hno hT0 hTn
  have hmem : ∀ G, G ∈ V' → g0 * G ∈ U := fun G hG => by rw [hV'] at hG; exact hG
  obtain ⟨H, hHs, cH, hcH, hHf⟩ := clear_frac h'
  obtain ⟨K1, hK1s, c1, hc1, hK1f⟩ := clear_frac G1
  obtain ⟨K2, hK2s, c2, hc2, hK2f⟩ := clear_frac G2
  have hH0 : H ≠ 0 := by
    intro h; apply hh0
    have := congrArg MvPolynomial.support h
    rw [hHs, MvPolynomial.support_zero] at this
    exact MvPolynomial.support_eq_empty.mp this
  have hK10 : K1 ≠ 0 := by
    intro h; apply hG10
    have := congrArg MvPolynomial.support h
    rw [hK1s, MvPolynomial.support_zero] at this
    exact MvPolynomial.support_eq_empty.mp this
  have eH := toGeneric_clear hHf
  have e1 := toGeneric_clear hK1f
  have e2 := toGeneric_clear hK2f
  have ef : toGeneric f = MvPolynomial.C (1 : GeoField) * toGeometric (toFraction f) := by
    rw [fraction_geometric]; simp
  have hfG1 : IsRelPrime (toFraction f) G1 := hrelT1.of_mul_left_left
  have hhG1 : IsRelPrime h' G1 := hrelT1.of_mul_left_right
  have hnotdvd : ¬ f ∣ H := by
    intro ⟨w, hw⟩
    apply hnd
    have h1 : toFraction f ∣ MvPolynomial.C cH * h' := by
      rw [← hHf]
      exact ⟨toFraction w, by rw [hw]; simp [toFraction, map_mul]⟩
    have hu : IsUnit (MvPolynomial.C cH : FractionJet) := (Ne.isUnit hcH).map MvPolynomial.C
    exact (hu.dvd_mul_left).mp h1
  have hgfrac : toGeometric g0 = (toGeneric f) ^ a * toGeometric h' := by
    rw [hgh, map_mul, map_pow, fraction_geometric]
  have shp_g0 : ∀ i, Low6969GateShape.shp i g0 = a * coord (shape f) i + coord (shape H) i := by
    intro i
    rw [hgh, Low6969GateShape.shp_mul (pow_ne_zero a hfF0) hh0, shp_pow hfF0, shp_toFraction,
      ← Low6969GateClear.coord_eq_shp H h' hHs i]
  have contact_of : ∀ (G : FractionJet) (K : Row 4) (c : GenericField), G ∈ V' →
      toFraction K = MvPolynomial.C c * G → c ≠ 0 →
      ∀ (P : Ideal GeoJets) (hP : P ∈ S), @VanishesTo _ _ P (hS P hP)
        ((toGeneric f) ^ a * (toGeneric H * toGeneric K)) r := by
    intro G K c hG hKf hc P hP
    haveI := hS P hP
    have hq := hcontact (g0 * G) (hmem G hG) P hP
    have eK := toGeneric_clear hKf
    have hrew : (toGeneric f) ^ a * (toGeneric H * toGeneric K) =
        MvPolynomial.C (algebraMap GenericField GeoField cH * algebraMap GenericField GeoField c) *
          toGeometric (g0 * G) := by
      rw [eH, eK, show toGeometric (g0 * G) = toGeometric g0 * toGeometric G from map_mul _ _ _, hgfrac,
        MvPolynomial.C_mul]; ring
    rw [hrew]
    exact (Low6969GateClear.vanishesTo_C_mul P
      (mul_ne_zero (algebraMap_ne_zero hcH) (algebraMap_ne_zero hc))).mpr hq
  have shape_of : ∀ (G : FractionJet) (K : Row 4), G ∈ V' → K.support = G.support → ∀ i,
      coord (shape K) i ≤ B i - (a * coord (shape f) i + coord (shape H) i) := by
    intro G K hG hKs i
    rw [Low6969GateClear.coord_eq_shp K G hKs i]
    by_cases hG0 : G = 0
    · subst hG0; simp [Low6969GateShape.shp, MvPolynomial.weightedTotalDegree]
    · have h1 := hB (g0 * G) (hmem G hG) i
      rw [Low6969GateShape.shp_mul hg0 hG0, shp_g0] at h1
      omega
  have fitsx : ∀ i, a * coord (shape f) i + coord (shape H) i ≤ B i := by
    intro i
    have h1 := hB (g0 * G1) (hmem G1 hG1) i
    rw [Low6969GateShape.shp_mul hg0 hG10, shp_g0] at h1
    omega
  have validH : coord (shape H) 2 ≤ coord (shape H) 0 ∧ 3 * coord (shape H) 2 ≤ coord (shape H) 1 ∧
      coord (shape H) 1 ≤ 2 * coord (shape H) 0 + coord (shape H) 2 := by
    have := Low6969GateShape.shp_valid hh0
    rw [Low6969GateClear.coord_eq_shp H h' hHs 0, Low6969GateClear.coord_eq_shp H h' hHs 1,
      Low6969GateClear.coord_eq_shp H h' hHs 2]
    exact this
  refine ⟨a, H, K1, K2, hH0, hK10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fitsx, validH⟩
  · exact K1_13_7_1.proper_generic f H hfirr hnotdvd
  · exact isRelPrime_scaled hfF0 hfG1 one_ne_zero (algebraMap_ne_zero hc1) ef e1
  · exact isRelPrime_scaled hh0 hhG1 (algebraMap_ne_zero hcH) (algebraMap_ne_zero hc1) eH e1
  · exact isRelPrime_scaled hG10 hrel12 (algebraMap_ne_zero hc1) (algebraMap_ne_zero hc2) e1 e2
  · exact contact_of G1 K1 c1 hG1 hK1f hc1
  · exact contact_of G2 K2 c2 hG2 hK2f hc2
  · exact shape_of G1 K1 hG1 hK1s
  · exact shape_of G2 K2 hG2 hK2s
  · have := Low6969GateShape.dim_le_free U g0 hg0 hdiv B hB
    simpa only [shp_g0] using this

end Low6969GateRows

end Merged_Low6969GateRows
end Z6969Source2418

-- Source: ProximityPrize.SubmissionLower.Low6969GateGate
section Z6969Source2419
set_option autoImplicit true
set_option Elab.async false

set_option autoImplicit false

namespace Low6969GateGate

open Module

section Overlap

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]

theorem threshold_overlap (s : Finset ι) (V M : ι → Submodule 𝕜 E) (W : ι → ℕ)
    (h : (∑ i ∈ s, (finrank 𝕜 E - finrank 𝕜 (M i) + W i)) < ∑ i ∈ s, finrank 𝕜 (V i)) :
    ∃ i ∈ s, W i < finrank 𝕜 ↥(V i ⊓ M i) := by
  classical
  by_contra! hn
  apply Nat.not_lt_of_ge ?_ h
  refine Finset.sum_le_sum fun i hi => ?_
  have he := Submodule.finrank_sup_add_finrank_inf_eq (V i) (M i)
  have hsup := (V i ⊔ M i).finrank_le
  have hi' := hn i hi
  omega

end Overlap

section Gate

variable {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
variable {G : Type*}

theorem gate₂ (Target : Prop) (s : Finset ι) (V M : ι → Submodule 𝕜 E) (W : ι → ℕ)
    (Good : ι → G → Prop) (free : ι → G → ℕ)
    (hdich : ∀ i ∈ s, ∀ U : Submodule 𝕜 E, U ≤ V i ⊓ M i → U ≠ ⊥ →
      ∃ g : G, finrank 𝕜 U ≤ free i g ∧ (Good i g → Target))
    (hW : ∀ i ∈ s, ∀ g : G, ¬ Good i g → free i g ≤ W i)
    (hsum : (∑ i ∈ s, (finrank 𝕜 E - finrank 𝕜 (M i) + W i)) < ∑ i ∈ s, finrank 𝕜 (V i)) :
    Target := by
  obtain ⟨i, hi, hlt⟩ := threshold_overlap s V M W hsum
  have hne : (V i ⊓ M i) ≠ ⊥ := by
    intro hb
    rw [hb, _root_.finrank_bot] at hlt
    exact Nat.not_lt_zero _ hlt
  obtain ⟨g, hfin, hgood⟩ := hdich i hi (V i ⊓ M i) le_rfl hne
  by_cases hG : Good i g
  · exact hgood hG
  · exact absurd (hfin.trans (hW i hi g hG)) (Nat.not_le_of_lt hlt)

theorem gate₂_of_need (Target : Prop) (s : Finset ι) (V M : ι → Submodule 𝕜 E) (W : ι → ℕ)
    (Good : ι → G → Prop) (free : ι → G → ℕ) (need : ℕ)
    (hdich : ∀ i ∈ s, ∀ U : Submodule 𝕜 E, U ≤ V i ⊓ M i → U ≠ ⊥ →
      ∃ g : G, finrank 𝕜 U ≤ free i g ∧ (Good i g → Target))
    (hW : ∀ i ∈ s, ∀ g : G, ¬ Good i g → free i g ≤ W i)
    (hneed : need ≤ ∑ i ∈ s, finrank 𝕜 (V i))
    (hsum : (∑ i ∈ s, (finrank 𝕜 E - finrank 𝕜 (M i) + W i)) < need) :
    Target :=
  gate₂ Target s V M W Good free hdich hW (hsum.trans_le hneed)

end Gate

end Low6969GateGate
end Z6969Source2419

-- Source: ProximityPrize.SubmissionLower.Low6969GateAmb
section Z6969Source2420
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateBox
section Merged_Low6969GateBox

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateBox

open K1_13_6 (GenericField)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open ExpandedColumns6970 (jetColumns jetExponents)
open MvPolynomial Finset
open Low6969SharedShapeRank (ambient)

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j ∧ m 3 ≤ t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox; infer_instance


noncomputable def ambCount (b j t : ℕ) : ℕ := (jetColumns.filter (fitsBox b j t)).card

noncomputable def boxSpace (b j t : ℕ) : Submodule GenericField ambient :=
  (restrictSupport GenericField (↑(jetColumns.filter (fitsBox b j t)))).comap ambient.subtype

theorem boxSpace_dim (b j t : ℕ) : Module.finrank GenericField (boxSpace b j t) = ambCount b j t := by
  have hle : restrictSupport GenericField (↑(jetColumns.filter (fitsBox b j t))) ≤ ambient := by
    intro Q hQ m hm
    have hw := Finset.mem_filter.mp ((mem_restrictSupport_iff GenericField).mp hQ hm)
    exact ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hw.1
  change Module.finrank GenericField
    ((restrictSupport GenericField (↑(jetColumns.filter (fitsBox b j t)))).comap ambient.subtype) = _
  rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_restrictSupport_finset]
  rfl





end Low6969GateBox

end Merged_Low6969GateBox

-- merged module Low6969GateAmb
section Merged_Low6969GateAmb

set_option autoImplicit false

namespace Low6969GateAmb
open K1_13_2 (cappedCount)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeExponents mem_cumulativeColumns)
open ExpandedColumns6970 (jetColumns jetExponents)
open ExpandedColumns6970 (gradeCap)
open scoped BigOperators
open Finset
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open ExpandedColumns6970 (sumGrade sumOld)

def bound (b : ℕ) : ℕ := min 4025 (b + 1)
def start (k : ℕ) : ℕ := k
def stop (b k : ℕ) : ℕ := min (bound b) (start (k + 1))
def chunks (b : ℕ) : ℕ := bound b
def padGrade (b k : ℕ) : ℕ := min (gradeCap (start k)) (gradeCap (stop b k - 1))
def index (j : ℕ) : ℕ := min 1679 j

private theorem grade_le {b k q : ℕ} (hlo : start k ≤ q) (hhi : q < stop b k) :
    padGrade b k ≤ gradeCap q := by
  unfold padGrade gradeCap
  have hcap := ExpandedShape6970.cap_antitone (show q ≤ stop b k-1 by omega)
  exact le_min ((min_le_left _ _).trans ((min_le_left _ _).trans hlo))
    ((min_le_right _ _).trans ((min_le_right _ _).trans hcap))

noncomputable def grid (b j t : ℕ) : Finset (Σ _ : ℕ, ℕ × JetExp) :=
  (range (chunks b)).sigma fun k => (Ico (start k) (stop b k)).product
    (cappedColumns (padGrade b k) (index j) (min 500 t))

noncomputable def pad (b : ℕ) (x : Σ _ : ℕ, ℕ × JetExp) : JetExp :=
  x.2.2 + Finsupp.single 0 (x.2.1 - padGrade b x.1)

private theorem pad_spec {b j t : ℕ} {x : Σ _ : ℕ, ℕ × JetExp} (hx : x ∈ grid b j t) :
    (pad b x).weight gradeWeight = x.2.1 ∧
    (pad b x).weight oldWeight = x.2.2.weight oldWeight ∧
    (∀ i : Fin 4, i ≠ 0 → pad b x i = x.2.2 i) := by
  obtain ⟨k,q,m⟩ := x
  have hm := (mem_cappedColumns.mp (mem_product.mp (mem_sigma.mp hx).2).2).1
  have hm' := (mem_cumulativeColumns.mp hm).1
  have hg : m.weight gradeWeight = padGrade b k := by exact_mod_cast hm'
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_product.mp (mem_sigma.mp hx).2).1
  change start k ≤ q at hl
  change q < stop b k at hh
  have hq := (grade_le hl hh).trans (min_le_left _ _ : gradeCap q ≤ q)
  have h0 : pad b ⟨k,q,m⟩ 0 = m 0 + (q-padGrade b k) := by simp [pad]
  have hsucc (i : Fin 4) (hi : i ≠ 0) : pad b ⟨k,q,m⟩ i = m i := by
    simp [pad,Finsupp.single_eq_of_ne hi]
  refine ⟨?_, ?_, hsucc⟩
  · change (pad b ⟨k,q,m⟩).weight gradeWeight = q
    rw [sumGrade, h0, hsucc 1 (by decide), hsucc 2 (by decide), hsucc 3 (by decide)]
    rw [sumGrade] at hg
    omega
  · rw [sumOld,sumOld,hsucc 1 (by decide),hsucc 2 (by decide),hsucc 3 (by decide)]

private theorem map_mem {b j t : ℕ} {x : Σ _ : ℕ, ℕ × JetExp} (hx : x ∈ grid b j t) :
    pad b x ∈ jetColumns.filter (Low6969GateBox.fitsBox b j t) := by
  obtain ⟨k,q,m⟩ := x
  obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_product.mp (mem_sigma.mp hx).2).1
  obtain ⟨hj,ht⟩ := mem_cappedColumns.mp (mem_product.mp (mem_sigma.mp hx).2).2
  obtain ⟨hg,hi⟩ := mem_cumulativeColumns.mp hj
  obtain ⟨eB,eJ,eOther⟩ := pad_spec hx
  dsimp only at eB eJ eOther hl hh
  have hgrade : m.weight gradeWeight = padGrade b k := by exact_mod_cast hg
  have hindex : m.weight oldWeight ≤ index j := by exact_mod_cast hi
  have htop : m 3 ≤ min 500 t := by exact_mod_cast ht
  have hD := (grade_le hl hh).trans (min_le_right _ _ : gradeCap q ≤ ExpandedTaper6970.cap q)
  have hb : q ≤ 4024 ∧ q ≤ b := by
    unfold stop bound at hh
    omega
  apply Finset.mem_filter.mpr
  refine ⟨?_,⟨eB.trans_le hb.2,eJ.trans_le (hindex.trans (min_le_right _ _)),?_⟩⟩
  · apply ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr
    change (pad b ⟨k,q,m⟩).weight gradeWeight ≤ 4024 ∧
      (pad b ⟨k,q,m⟩).weight oldWeight ≤ 1679 ∧ _
    refine ⟨eB.trans_le hb.1,eJ.trans_le (hindex.trans (min_le_left _ _)),?_,?_⟩
    · rw [eOther 3 (by decide)]
      exact htop.trans (min_le_left _ _)
    rw [eB,eOther 1 (by decide),eOther 2 (by decide),eOther 3 (by decide)]
    rw [sumGrade] at hgrade
    omega
  · rw [eOther 3 (by decide)]
    exact htop.trans (min_le_right _ _)

private theorem pad_injective (b j t : ℕ) : Set.InjOn (pad b) (grid b j t : Set (Σ _ : ℕ, ℕ × JetExp)) := by
  intro x hx y hy hxy
  obtain ⟨k,q,m⟩ := x
  obtain ⟨k',q',m'⟩ := y
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp (mem_product.mp (mem_sigma.mp hx).2).1
  obtain ⟨hlo',hhi'⟩ := mem_Ico.mp (mem_product.mp (mem_sigma.mp hy).2).1
  have eQ : q = q' := (pad_spec hx).1.symm.trans ((congrArg (fun e : JetExp => e.weight gradeWeight) hxy).trans (pad_spec hy).1)
  subst q'
  have eK : k = k' := by
    change q < stop b k at hhi
    change q < stop b k' at hhi'
    change start k ≤ q at hlo
    change start k' ≤ q at hlo'
    simp only [stop, start] at hhi hhi' hlo hlo'
    omega
  subst k'
  have em : m = m' := by
    apply add_right_cancel (b := Finsupp.single (0 : Fin 4) (q-padGrade b k))
    exact hxy
  subst m'
  rfl

def block (b j t k : ℕ) : ℤ :=
  ((stop b k-start k : ℕ) : ℤ) * cappedCount (padGrade b k) (index j) (min 500 t)

def compute (b j t : ℕ) : ℤ := ∑ k ∈ range (chunks b), block b j t k

private theorem grid_eq (b j t : ℕ) : ((grid b j t).card : ℤ) = compute b j t := by
  unfold grid compute
  rw [card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  change (((Ico (start k) (stop b k)).product
    (cappedColumns (padGrade b k) (index j) (min 500 t))).card : ℤ) = block b j t k
  have hcard := Finset.card_product (Ico (start k) (stop b k))
    (cappedColumns (padGrade b k) (index j) (min 500 t))
  change ((Ico (start k) (stop b k)).product
    (cappedColumns (padGrade b k) (index j) (min 500 t))).card = _ at hcard
  rw [hcard, Nat.card_Ico, Nat.cast_mul, capped_card K1_13_2_2_2.proof]
  rfl

theorem amb_ge (b j t : ℕ) : compute b j t ≤ (Low6969GateBox.ambCount b j t : ℤ) := by
  rw [← grid_eq]
  unfold Low6969GateBox.ambCount
  exact_mod_cast Finset.card_le_card_of_injOn (pad b) (fun _ h => map_mem h) (pad_injective b j t)

theorem amb_full (b j t : ℕ) (hb : 4024 ≤ b) (hj : 1679 ≤ j) (htt : 500 ≤ t) :
    Low6969GateBox.ambCount b j t = Low6969Prices.symbolCount := by
  unfold Low6969GateBox.ambCount
  have jc : jetColumns.card = Low6969Prices.symbolCount := by
    exact ExpandedShape6970.jet_count
  rw [filter_true_of_mem, jc]
  intro m hm
  have h : m ∈ jetExponents := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hm
  unfold Low6969GateBox.fitsBox
  have ht : 3 * m 3 ≤ m.weight oldWeight := by rw [sumOld]; omega
  exact ⟨h.1.trans hb, h.2.1.trans hj, h.2.2.1.trans htt⟩

theorem amb_le (b j t : ℕ) : Low6969GateBox.ambCount b j t ≤ Low6969Prices.symbolCount := by
  unfold Low6969GateBox.ambCount
  have jc : jetColumns.card = Low6969Prices.symbolCount := by
    exact ExpandedShape6970.jet_count
  rw [← jc]
  exact Finset.card_filter_le _ _

end Low6969GateAmb

end Merged_Low6969GateAmb
end Z6969Source2420

-- Source: ProximityPrize.SubmissionLower.Low6969GateHb
section Z6969Source2421
set_option autoImplicit true
set_option Elab.async false

set_option autoImplicit false

namespace Low6969GateHb

open Low6969GateShape Low6969GateBox MvPolynomial
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open Low6969SharedShapeRank (ambient)

theorem weight_top (m : JetExp) : m.weight (Pi.single (3 : Fin 4) 1) = m 3 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Pi.single_apply]

theorem fitsBox_iff (b j t : ℕ) (m : JetExp) :
    fitsBox b j t m ↔ m.weight (wv 0) ≤ b ∧ m.weight (wv 1) ≤ j ∧ m.weight (wv 2) ≤ t := by
  unfold fitsBox
  have h0 : wv 0 = gradeWeight := rfl
  have h1 : wv 1 = oldWeight := rfl
  have h2 : m.weight (wv 2) = m 3 := weight_top m
  rw [h0, h1, h2]

theorem shp_le_of_mem_boxSpace (b j t : ℕ) (v : ↥ambient) (hv : v ∈ boxSpace b j t) (k : Fin 3) :
    shp k (v : Low6969SharedRational.FractionJet) ≤ ![b, j, t] k := by
  have hs := (mem_restrictSupport_iff _).mp hv
  unfold shp weightedTotalDegree
  apply Finset.sup_le
  intro m hm
  have hf := (Finset.mem_filter.mp (hs hm)).2
  have := (fitsBox_iff b j t m).mp hf
  fin_cases k
  · exact this.1
  · exact this.2.1
  · exact this.2.2

end Low6969GateHb
end Z6969Source2421

end Merged_Z6969Pack0854

end ZMerged_Z6969Pack0854

section ZMerged_Z6969Pack0859
set_option Elab.async false

-- Source: ProximityPrize.SubmissionLower.Low6969GateTail
section Z6969Source2426
set_option autoImplicit true
namespace Low6969GateFreeCard
export Gate6966FreeCard (mn mx mn_eq mx_eq)
end Low6969GateFreeCard

namespace Low6969GateCell
export Gate6966Cell (hB hJ hT TT Cone TT_symm TT_mono_left TT_mono hB_mono hJ_mono hT_mono
  hull_cone Pr VD mkPr lhsV LS lhsV_eq LS_mono cell Valid cell_sound core levelOK level_sound
  hullP hull_le quad tail_ok)
end Low6969GateCell

namespace Low6969GateCell.Gt
export Gate6966Cell.Gt (Ok xh wx0 wx1 wx2 sep tsep)
end Low6969GateCell.Gt
end Z6969Source2426

-- Source: ProximityPrize.SubmissionLower.Low6969GateAssm
section Z6969Source2427
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateCount2
section Merged_Low6969GateCount2

set_option autoImplicit false
set_option Elab.async false

namespace Low6969GateCount2

open P3 (K)
open K1_13 (Row shape)
open K1_13_6 (GeoJets)
open Low6969Prices (Messages SmallFactor ActiveFits ProperCut)
open Low6969GeometryCut (CutInput)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedPersistent (Persistent)
open scoped Polynomial BigOperators


end Low6969GateCount2

end Merged_Low6969GateCount2

-- merged module Low6969GateFinal
section Merged_Low6969GateFinal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace Low6969GateFinal

open P3 (K)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open Low6969SharedPrice (coord)
open Low6969GeometryCut (CutInput)
open Low6969GeometryCut_2 (Branch)
open Low6969SharedTally (Data)
open Low6969SharedTallyNew (tally)
open Low6969SharedPersistent (Persistent)
open Low6969SharedRational (FractionJet toGeometric)
open Low6969SharedShapeRank (ambient contactSpace)
open scoped Polynomial BigOperators

instance infiniteGenericField : Infinite K1_13_6.GenericField :=
  Infinite.of_injective (algebraMap (Polynomial K1_13.Geom) K1_13_6.GenericField)
    (IsFractionRing.injective (Polynomial K1_13.Geom) K1_13_6.GenericField)

def levelCount : ℕ := 1 + Low6969Prices.primaryCutoff / Low6969Prices.layerWidth

def boxOf (Yb : Fin 3 → ℕ) : Shape := ⟨max (Yb 0) (Yb 1), Yb 1, min (Yb 2) (Yb 1 / 3)⟩

theorem boxOf_chamber (Yb : Fin 3 → ℕ) : Low48BentLattice.Chamber (boxOf Yb, 0) := by
  refine ⟨le_max_right _ _, ?_, Nat.zero_le _⟩
  change 3 * min (Yb 2) (Yb 1 / 3) ≤ Yb 1
  have := Nat.min_le_right (Yb 2) (Yb 1 / 3)
  omega

theorem inBox_boxOf {G : Row 4} {Yb : Fin 3 → ℕ} (h : ∀ i, coord (shape G) i ≤ Yb i) :
    InBox (shape G) (boxOf Yb) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hc := (K1_13_7_1.shape_chamber G).2
  change 3 * (shape G).t ≤ (shape G).j at hc
  refine ⟨?_, ?_, ?_⟩
  · change (shape G).b ≤ max (Yb 0) (Yb 1)
    exact le_trans (by simpa [coord] using h0) (le_max_left _ _)
  · simpa [coord, boxOf] using h1
  · change (shape G).t ≤ min (Yb 2) (Yb 1 / 3)
    refine le_min (by simpa [coord] using h2) ?_
    have h1' : (shape G).j ≤ Yb 1 := by simpa [coord] using h1
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

noncomputable def Tt (p q₁ q₂ : Shape) : ℚ := (Low6969Gate.tiltedPair p q₁ q₂ : ℚ) / 1920

noncomputable def rhs (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : ℚ :=
  let p := (shape f).chamber
  let Yb : Fin 3 → ℕ := fun i => B i - (a * coord (shape f) i + η i)
  (1 - cc) * Tt p (boxOf Yb) (boxOf Yb) + Tt p (boxOf η) (boxOf Yb) +
    ((r - a : ℕ) : ℚ) * Tt p (shape f).chamber (boxOf η) +
    cc * ((r - a : ℕ) : ℚ) * Tt p (shape f).chamber (boxOf Yb) +
    v * ((r - a : ℕ) : ℚ) ^ 2 * Tt p (shape f).chamber qs

def GoodAt (A : ℕ) (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : Prop :=
  a < r ∧ Low6969GateTwoCut.ClassCert r a cc v ∧ rhs f qs r a cc v B η ≤ (A : ℚ) * ((r - a : ℕ) : ℚ) ^ 2

theorem exact_order_fun (S : Finset (Ideal GeoJets)) (hS : ∀ P ∈ S, P.IsPrime) {g : GeoJets} (hg : g ≠ 0) :
    ∃ e : Ideal GeoJets → ℕ, ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) g (e P) ∧ ¬ @VanishesTo _ _ P (hS P hP) g (e P + 1) := by
  classical
  have hex : ∀ P : Ideal GeoJets, ∃ n : ℕ, ∀ hP : P ∈ S,
      @VanishesTo _ _ P (hS P hP) g n ∧ ¬ @VanishesTo _ _ P (hS P hP) g (n + 1) := by
    intro P
    by_cases hP : P ∈ S
    · haveI := hS P hP
      obtain ⟨n, hn⟩ := Low6969GateOrder.exists_exact_order P hg
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose e he using hex
  exact ⟨e, fun P hP => he P hP⟩

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}

theorem level_dichotomy (hf : Low6969Prices.SmallFactor f)
    (D : Data Γ s f Q l {P | Persistent Γ s P}) (input : CutInput Γ s f Q l)
    (htilt : Low6969Prices.tiltedFits (shape f))
    (qs : Shape) (hbs : InBox (shape (K1_13_6.separant f)) qs) (hcs : Low48BentLattice.Chamber (qs, 0))
    (hnd : ¬ f ∣ K1_13_6.separant f) (A r : ℕ) (B : Fin 3 → ℕ) (cert : ℕ → ℚ × ℚ)
    (hc0 : ∀ a, 0 ≤ (cert a).1) (hc1 : ∀ a, (cert a).1 ≤ 1) (hv0 : ∀ a, 0 ≤ (cert a).2)
    (U : Submodule K1_13_6.GenericField ↥ambient)
    (hU : U ≤ contactSpace (D.branches.image Branch.surface) r ⊓ Low6969GateBox.boxSpace (B 0) (B 1) (B 2))
    (hne : U ≠ ⊥) :
    ∃ (a : ℕ) (η : Fin 3 → ℕ),
      Module.finrank K1_13_6.GenericField U ≤
        Low6969GateShape.free (fun k => B k - (a * coord (shape f) k + η k)) ∧
      (∀ k, a * coord (shape f) k + η k ≤ B k) ∧ (η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2) ∧
      (GoodAt A f qs r a (cert a).1 (cert a).2 B η → tally D D.branches ≤ A) := by
  classical
  set S := D.branches.image Branch.surface with hSdef
  have hS : ∀ P ∈ S, P.IsPrime := by
    intro P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hP
    exact b.base.isPrime
  let U' : Submodule K1_13_6.GenericField FractionJet := U.map ambient.subtype
  have hU'ne : U' ≠ ⊥ := by
    intro h
    apply hne
    rw [eq_bot_iff]
    intro u hu
    have : ambient.subtype u ∈ U' := ⟨u, hu, rfl⟩
    rw [h] at this
    have h0 : (u : FractionJet) = 0 := by simpa using this
    exact (Submodule.mem_bot _).mpr (Subtype.ext h0)
  have hfirr := hf.1
  have hdeg : 0 < f.totalDegree :=
    Nat.lt_of_lt_of_le hf.2.1 (MvPolynomial.degreeOf_le_totalDegree f 3)
  have hcont : ∀ Q' ∈ U', ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) (toGeometric Q') r := by
    rintro _ ⟨u, hu, rfl⟩ P hP
    haveI := hS P hP
    have hc : u ∈ contactSpace S r := (hU hu).1
    exact K1_13_6_1_2_2.vanishesTo_of_hasse _ P r (fun a ha => hc P hP a ha)
  have hB : ∀ Q' ∈ U', ∀ k, Low6969GateShape.shp k Q' ≤ B k := by
    rintro _ ⟨u, hu, rfl⟩ k
    have := Low6969GateHb.shp_le_of_mem_boxSpace (B 0) (B 1) (B 2) u (hU hu).2 k
    have hk : (![B 0, B 1, B 2] : Fin 3 → ℕ) k = B k := by fin_cases k <;> rfl
    simpa [hk] using this
  obtain ⟨a, H, K1, K2, hH0, hK10, hfH, hfG, hHG, hGG, hQ1, hQ2, hs1, hs2, hdim, hfit, hval⟩ :=
    Low6969GateRows.rows_from_subspace f hfirr hdeg U' hU'ne r S hS hcont B hB
  refine ⟨a, fun k => coord (shape H) k, ?_, hfit, hval, ?_⟩
  · have hfr : Module.finrank K1_13_6.GenericField U' = Module.finrank K1_13_6.GenericField U :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective ambient.subtype ambient.injective_subtype U)).symm
    rw [← hfr]
    exact hdim
  · intro hgood
    obtain ⟨hlt, hcertA, hrhs⟩ := hgood
    have hf0 : f ≠ 0 := hfirr.ne_zero
    have hf0' := K1_13_6_3_6.toGeneric_ne_zero hf0
    have hH0' := K1_13_6_3_6.toGeneric_ne_zero hH0
    have hK10' := K1_13_6_3_6.toGeneric_ne_zero hK10
    have hsf0 : K1_13_6.separant f ≠ 0 := fun h => hnd (by rw [h]; exact dvd_zero _)
    have hsf0' := K1_13_6_3_6.toGeneric_ne_zero hsf0
    have hfs := K1_13_7_1.proper_generic f (K1_13_6.separant f) hfirr hnd
    obtain ⟨e, he⟩ := exact_order_fun S hS hf0'
    obtain ⟨m, hm'⟩ := exact_order_fun S hS hH0'
    have hmemS : ∀ b ∈ D.branches, b.surface ∈ S := fun b hb => Finset.mem_image_of_mem _ hb
    have hch : ∀ G : Row 4, Low48BentLattice.Chamber ((shape G).chamber, 0) := fun G =>
      ⟨(K1_13_7_1.shape_chamber G).1, (K1_13_7_1.shape_chamber G).2, Nat.zero_le _⟩
    have hbox : ∀ G : Row 4, InBox (shape G) (shape G).chamber := fun G =>
      ⟨le_max_left _ _, le_rfl, le_rfl⟩
    have hmain := Low6969GateTwoCut.two_cut_count_tilted D input D.branches (subset_refl _) H K1 K2
      (K1_13_6.separant f) htilt (shape f).chamber (boxOf fun k => coord (shape H) k)
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k))
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k)) qs
      (hbox f) (inBox_boxOf (fun k => le_rfl)) (inBox_boxOf hs1) (inBox_boxOf hs2) hbs
      (hch f) (boxOf_chamber _) (boxOf_chamber _) (boxOf_chamber _) hcs r a (cert a).1 (cert a).2
      (hc0 a) (hc1 a) (hv0 a) hcertA e m hf0 hH0 hK10 hf0' hH0' hK10' hsf0 hsf0' hfH hfG hHG hGG hfs
      (fun b hb => he b.surface (hmemS b hb)) (fun b hb => hm' b.surface (hmemS b hb)) rfl
      (fun b hb => hQ1 b.surface (hmemS b hb)) (fun b hb => hQ2 b.surface (hmemS b hb)) hlt.le
    have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN := Low6969GateTwoCut.mark_bound_of_good hρ hmain (by exact hrhs)
    have : ((tally D D.branches : ℕ) : ℚ) ≤ (A : ℚ) := by
      simpa [tally] using hN
    exact_mod_cast this


end Low6969GateFinal

end Merged_Low6969GateFinal

-- merged module Low6969GateAssm
section Merged_Low6969GateAssm

set_option autoImplicit false

namespace Low6969GateCell
open Low6969GateCertCF (cvOf cvOf_le)

abbrev Lv := List (ℕ × ℕ × ℕ × ℕ)

def dflt : ℕ × ℕ × ℕ × ℕ := (4024, 1679, 500, 0)
def Bof (lv : Lv) (i : ℕ) : Fin 3 → ℕ := ![(lv.getD i dflt).1, (lv.getD i dflt).2.1, (lv.getD i dflt).2.2.1]
def Wof (lv : Lv) (i : ℕ) : ℕ := (lv.getD i dflt).2.2.2

def okAt (G : Gt) (r0 : ℕ) (ws : List ℕ) (lv : Lv) (i : ℕ) : Bool :=
  levelOK G (i + 1) (lv.getD i dflt).2.2.2 (lv.getD i dflt).1 (lv.getD i dflt).2.1 (lv.getD i dflt).2.2.1 80
    (fun a => some (cvOf r0 ws (i + 1) a))

def allOK (G : Gt) (r0 : ℕ) (ws : List ℕ) (lv : Lv) (lo n : ℕ) : Bool :=
  (List.range n).all fun d => okAt G r0 ws lv (lo + d)












theorem allOK_get (G : Gt) (r0 : ℕ) (ws : List ℕ) (lv : Lv) (n : ℕ)
    (h : allOK G r0 ws lv 0 n = true) (i : ℕ) (hi : i < n) : okAt G r0 ws lv i = true := by
  unfold allOK at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

theorem lookup_none (r0 : ℕ) (ws : List ℕ) (r a : ℕ) (h : r0 + ws.length ≤ r) :
    Low6969GateClassTable.lookup r0 ws r a = none := by
  unfold Low6969GateClassTable.lookup
  rw [if_neg]
  intro hc; omega

theorem cvOf_tail (r0 : ℕ) (ws : List ℕ) (r a amax : ℕ) (hr : r0 + ws.length ≤ r) (ha : a ≤ amax) (hlt : a < r) :
    (cvOf r0 ws r a).2 * ((r - a) * (r - a)) ≤ Low6969GateCell.VD * (amax * amax) + (r - a) * (r - a) := by
  unfold cvOf
  by_cases h0 : a = 0
  · subst h0; simp [Low6969GateCell.VD]
  · have hb : Nat.beq a 0 = false := by
      rcases Nat.exists_eq_succ_of_ne_zero h0 with ⟨n, hn⟩
      rw [hn]; rfl
    simp only [hb, Bool.cond_false, lookup_none r0 ws r a hr]
    have hp : 0 < (r - a) * (r - a) := Nat.mul_pos (Nat.sub_pos_of_lt hlt) (Nat.sub_pos_of_lt hlt)
    have h1 := Nat.div_mul_le_self (Low6969GateCell.VD * a * a + (r - a) * (r - a) - 1) ((r - a) * (r - a))
    have h2 : a * a ≤ amax * amax := Nat.mul_le_mul ha ha
    have h3 : Low6969GateCell.VD * a * a ≤ Low6969GateCell.VD * (amax * amax) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h2
    simp only [Low6969GateCell.VD] at h1 h3 ⊢
    omega



































/-! PERF (69.62): the `Low6969GateAmb.compute` lower bound evaluated in Nat. `cumulative` over ℤ is
slow in the kernel (Int.div/mod, 8 `denominator` calls per count); `denN`/`dg` are the same
quantities with guarded Nat subtraction. -/
def blockN (b j t k : ℕ) : ℤ :=
  ((Low6969GateAmb.stop b k - Low6969GateAmb.start k : ℕ) : ℤ) * cappedN (Low6969GateAmb.padGrade b k) (Low6969GateAmb.index j) (min 500 t)

def computeN (b j t : ℕ) : ℤ := sumUpTo (blockN b j t) (Low6969GateAmb.chunks b)

theorem computeN_eq (b j t : ℕ) : computeN b j t = Low6969GateAmb.compute b j t := by
  unfold computeN Low6969GateAmb.compute
  rw [sumUpTo_eq]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold blockN Low6969GateAmb.block
  have hmin : ((min 500 t : ℕ) : ℤ) = min 500 (t : ℤ) := by
    rcases le_total t 500 with h | h
    · rw [min_eq_right h, min_eq_right (show (t : ℤ) ≤ 500 by exact_mod_cast h)]
    · rw [min_eq_left h, min_eq_left (show (500 : ℤ) ≤ t by exact_mod_cast h)] <;> rfl
  rw [← hmin, capped_eq]


def ambLB (b j t : ℕ) : ℤ :=
  bif Nat.ble 4024 b && Nat.ble 1679 j && Nat.ble 500 t then (Low6969Prices.symbolCount : ℤ) else computeN b j t

theorem ambLB_le (b j t : ℕ) : ambLB b j t ≤ (Low6969GateBox.ambCount b j t : ℤ) := by
  unfold ambLB
  cases h : (Nat.ble 4024 b && Nat.ble 1679 j && Nat.ble 500 t)
  · simp only [Bool.cond_false, computeN_eq]
    exact Low6969GateAmb.amb_ge b j t
  · have h' : 4024 ≤ b ∧ 1679 ≤ j ∧ 500 ≤ t := by simpa [Nat.ble_eq, and_assoc] using h
    simp only [Bool.cond_true]
    rw [Low6969GateAmb.amb_full b j t h'.1 h'.2.1 h'.2.2]

def lsum (lv : Lv) (i : ℕ) : ℤ :=
  (Low6969Prices.symbolCount : ℤ) - ambLB (lv.getD i dflt).1 (lv.getD i dflt).2.1 (lv.getD i dflt).2.2.1 +
    ((lv.getD i dflt).2.2.2 : ℤ)















end Low6969GateCell

end Merged_Low6969GateAssm
end Z6969Source2427

-- Source: ProximityPrize.SubmissionLower.Low6969GateBilinear
section Z6969Source2428
set_option autoImplicit true
set_option Elab.async false

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option Elab.async false

namespace Low6969GateBilinear

open Low6969Prices K1_13

theorem sub5 (c0 c1 c2 c3 c4 : BentCap) : [c0,c1,c2,c3,c4].sublists = [[], [c0], [c1], [c0, c1], [c2], [c0, c2], [c1, c2], [c0, c1, c2], [c3], [c0, c3], [c1, c3], [c0, c1, c3], [c2, c3], [c0, c2, c3], [c1, c2, c3], [c0, c1, c2, c3], [c4], [c0, c4], [c1, c4], [c0, c1, c4], [c2, c4], [c0, c2, c4], [c1, c2, c4], [c0, c1, c2, c4], [c3, c4], [c0, c3, c4], [c1, c3, c4], [c0, c1, c3, c4], [c2, c3, c4], [c0, c2, c3, c4], [c1, c2, c3, c4], [c0, c1, c2, c3, c4]] := by rfl

def mixZ (caps : List BentCap) : ℤ :=
  caps.sublists.foldl (fun acc boxes =>
    let s := boxes.foldl addBent (⟨0,0,0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) * bentIntegral s.1.b s.1.j s.1.t s.2) 0

theorem ambientMix_eq (caps : List BentCap) : ambientMix caps = (mixZ caps).toNat := rfl

theorem mixZ_tilted (B1 J2 t k h1 h2 x1 x2 x3 y1 y2 y3 : ℕ) :
    mixZ [(⟨x1,x2,x3⟩, 0), (⟨y1,y2,y3⟩, 0), (⟨B1+1, J2+3, t+1⟩, 1),
      (⟨1 + k*B1, 4 + k*J2, 2 + k*t⟩, h1), (⟨1 + (k+1)*B1, 4 + (k+1)*J2, 2 + (k+1)*t⟩, h2)] =
      Nt B1 J2 t k h1 h2 x1 x2 x3 y1 y2 y3 := by
  unfold mixZ
  rw [sub5]
  simp only [List.foldl_cons, List.foldl_nil, addBent, Shape.plus, List.length_cons, List.length_nil]
  unfold bentIntegral Nt
  push_cast
  ring

theorem tiltedPair_formula (p q1 q2 : Shape) (hb : p.j + 1 ≤ p.b) (hj : 2 ≤ p.j) (k h1 h2 : ℕ)
    (hk : Low6969Prices.taylorLength - 4 = k) (hh1 : (bentLift k p).2 = h1) (hh2 : (bentLift (k + 1) p).2 = h2) :
    Low6969Gate.tiltedPair p q1 q2 =
      (Nt ((p.b - 1 : ℕ) : ℤ) ((p.j - 2 : ℕ) : ℤ) p.t k h1 h2 q1.b q1.j q1.t q2.b q2.j q2.t).toNat := by
  obtain ⟨b, j, t⟩ := p
  obtain ⟨x1, x2, x3⟩ := q1
  obtain ⟨y1, y2, y3⟩ := q2
  simp only at hb hj hh1 hh2 ⊢
  obtain ⟨B1, rfl⟩ : ∃ B1, b = B1 + 1 := ⟨b - 1, by omega⟩
  obtain ⟨J2, rfl⟩ : ∃ J2, j = J2 + 2 := ⟨j - 2, by omega⟩
  have hk1 : Low6969Prices.taylorLength - 3 = k + 1 := by
    have : 4 ≤ Low6969Prices.taylorLength := by decide
    omega
  unfold Low6969Gate.tiltedPair
  rw [hk, hk1, ambientMix_eq]
  have hg : bentGraph ⟨B1 + 1, J2 + 2, t⟩ = (⟨B1 + 1, J2 + 3, t + 1⟩, 1) := by
    simp [bentGraph]
    omega
  have hl1 : bentLift k ⟨B1 + 1, J2 + 2, t⟩ = (⟨1 + k * B1, 4 + k * J2, 2 + k * t⟩, h1) := by
    rw [← hh1]; simp [bentLift]
  have hl2 : bentLift (k + 1) ⟨B1 + 1, J2 + 2, t⟩ =
      (⟨1 + (k + 1) * B1, 4 + (k + 1) * J2, 2 + (k + 1) * t⟩, h2) := by
    rw [← hh2]; simp [bentLift]
  rw [hg, hl1, hl2, mixZ_tilted]
  simp

end Low6969GateBilinear
end Z6969Source2428

-- Source: ProximityPrize.SubmissionLower.Low6969GateThetaOrd
section Z6969Source2430
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateGateT
section Merged_Low6969GateGateT

-- merged module Low6969GateTheta
section Merged_Low6969GateTheta

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option Elab.async false

namespace Low6969GateBilinear

open Low6969Prices K1_13

theorem cone_expand (P : TP) (c1 c2 c3 d1 d2 d3 : ℤ) :
    P.cone c1 c2 c3 d1 d2 d3 =
      c1*d1 * P.ray 0 0 + c1*d2 * P.ray 0 1 + c1*d3 * P.ray 0 2 +
      c2*d1 * P.ray 1 0 + c2*d2 * P.ray 1 1 + c2*d3 * P.ray 1 2 +
      c3*d1 * P.ray 2 0 + c3*d2 * P.ray 2 1 + c3*d3 * P.ray 2 2 := by
  simp only [TP.ray, TP.cone, TP.eval, Nt]
  simp
  ring

theorem theta_cone (Px Ph : TP) (num den : ℤ)
    (h : ∀ i k : Fin 3, den * Px.ray i k ≤ num * Ph.ray i k)
    (c1 c2 c3 d1 d2 d3 : ℤ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    den * Px.cone c1 c2 c3 d1 d2 d3 ≤ num * Ph.cone c1 c2 c3 d1 d2 d3 := by
  rw [cone_expand, cone_expand]
  have key : ∀ (a b : ℤ) (i k : Fin 3), 0 ≤ a → 0 ≤ b →
      den * ((a*b) * Px.ray i k) ≤ num * ((a*b) * Ph.ray i k) := by
    intro a b i k ha hb
    have := mul_le_mul_of_nonneg_left (h i k) (mul_nonneg ha hb)
    linarith
  have := key c1 d1 0 0 hc1 hd1
  have := key c1 d2 0 1 hc1 hd2
  have := key c1 d3 0 2 hc1 hd3
  have := key c2 d1 1 0 hc2 hd1
  have := key c2 d2 1 1 hc2 hd2
  have := key c2 d3 1 2 hc2 hd3
  have := key c3 d1 2 0 hc3 hd1
  have := key c3 d2 2 1 hc3 hd2
  have := key c3 d3 2 2 hc3 hd3
  linarith

theorem tiltedPair_cone (p q1 q2 : Shape) (hb : p.j + 1 ≤ p.b) (hj : 2 ≤ p.j) (k h1 h2 : ℕ)
    (hk : Low6969Prices.taylorLength - 4 = k) (hh1 : (bentLift k p).2 = h1)
    (hh2 : (bentLift (k + 1) p).2 = h2)
    (h1c : q1.j ≤ q1.b) (h1t : 3 * q1.t ≤ q1.j) (h2c : q2.j ≤ q2.b) (h2t : 3 * q2.t ≤ q2.j) :
    Low6969Gate.tiltedPair p q1 q2 =
      ((tpOf p k h1 h2).cone ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
        ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t).toNat := by
  rw [tiltedPair_formula p q1 q2 hb hj k h1 h2 hk hh1 hh2]
  congr 1
  simp only [TP.cone, TP.eval, tpOf]
  congr 1 <;> push_cast [Nat.cast_sub h1c, Nat.cast_sub h1t, Nat.cast_sub h2c, Nat.cast_sub h2t] <;> ring_nf

































example : ∀ i k : Fin 3, (10000 : ℤ) * (TP.mk 119 48 12 133505 133506 133507).ray i k ≤
    7614 * (TP.mk 136 55 14 133505 133506 133507).ray i k := by
  decide +kernel

end Low6969GateBilinear

end Merged_Low6969GateTheta

-- merged module Low6969GateGlueT
section Merged_Low6969GateGlueT

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Low6969GateCell
open Low6969GateFreeCard (mx mn mx_eq mn_eq)
open K1_13 (Row Shape shape InBox)
open Low6969GateBilinear (tpOf TP)
open Low6969SharedPrice (coord)

open K1_13 (Shape)
open Low6969GateBilinear (TP tpOf)

/-- A gate matrix can be certified on a different upper chart. The priced
factor only needs its own chart formula and the nine cross-chart inequalities. -/
theorem tilted_le_saved_matrix (G : Gt) (px q1 q2 : Shape) (num den : ℕ) (hd : 0<den)
    (hbx : px.j+1≤px.b) (hjx : 2≤px.j) (k hx1 hx2 : ℕ)
    (hk : Low6969Prices.taylorLength-4=k)
    (hh1 : (Low6969Prices.bentLift k px).2=hx1)
    (hh2 : (Low6969Prices.bentLift (k+1) px).2=hx2)
    (upper : TP) (matrix : ∀ i j,upper.ray i j=Gt.mat G i j)
    (rays : ∀ i j,(den:ℤ)*(tpOf px k hx1 hx2).ray i j≤num*upper.ray i j)
    (c1 : q1.j≤q1.b ∧ 3*q1.t≤q1.j) (c2 : q2.j≤q2.b ∧ 3*q2.t≤q2.j) :
    (Low6969Gate.tiltedPair px q1 q2:ℚ)≤(num:ℚ)/den*(TT G q1.b q1.j q1.t q2.b q2.j q2.t:ℚ) := by
  let a : ℤ := (q1.b-q1.j:ℕ)
  let b : ℤ := (q1.j-3*q1.t:ℕ)
  let d : ℤ := (q2.b-q2.j:ℕ)
  let e : ℤ := (q2.j-3*q2.t:ℕ)
  have price : upper.cone a b q1.t d e q2.t=(TT G q1.b q1.j q1.t q2.b q2.j q2.t:ℤ) := by
    rw [Low6969GateBilinear.cone_expand]
    simp only [matrix,Gt.mat,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
    unfold TT a b d e
    push_cast
    ring
  have compare:=Low6969GateBilinear.theta_cone _ upper num den rays a b q1.t d e q2.t
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [price] at compare
  rw [Low6969GateBilinear.tiltedPair_cone px q1 q2 hbx hjx k hx1 hx2 hk hh1 hh2 c1.1 c1.2 c2.1 c2.2]
  let x:ℤ:=(tpOf px k hx1 hx2).cone a b q1.t d e q2.t
  let y:=TT G q1.b q1.j q1.t q2.b q2.j q2.t
  change (x.toNat:ℚ)≤(num:ℚ)/den*y
  change (den:ℤ)*x≤num*(y:ℤ) at compare
  rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<den)]
  by_cases hx : 0≤x
  · have xi : (x.toNat:ℤ)=x:=Int.toNat_of_nonneg hx
    have cost : (x.toNat:ℤ)*den≤num*(y:ℤ) := by simpa only [xi,mul_comm x] using compare
    exact_mod_cast cost
  · simpa only [Int.toNat_eq_zero.mpr (by omega : x≤0),Nat.cast_zero,zero_mul] using
      (mul_nonneg (Nat.cast_nonneg num : (0:ℚ)≤num) (Nat.cast_nonneg y))



theorem alg (tp1 tp2 tp3 tp4 tp5 T1 T2 Txe TXe Txq TXq Txs ts N cc ρ v AA AX : ℚ)
    (hc0 : 0 ≤ cc) (hc1 : cc ≤ 1) (hρ : 0 ≤ ρ) (hv : 0 ≤ v) (hN : 0 ≤ N)
    (t1 : tp1 ≤ N * T1) (t2 : tp2 ≤ N * T2) (t3 : tp3 ≤ N * Txe) (t4 : tp4 ≤ N * Txq) (t5 : tp5 ≤ N * Txs)
    (m3 : Txe ≤ TXe) (m4 : Txq ≤ TXq) (m5 : Txs ≤ ts)
    (core : (1 - cc) * T1 + T2 + ρ * TXe + cc * ρ * TXq + v * ρ ^ 2 * ts ≤ 1920 * AA * ρ ^ 2)
    (hA : N * AA ≤ AX) :
    (1 - cc) * (tp1 / 1920) + tp2 / 1920 + ρ * (tp3 / 1920) + cc * ρ * (tp4 / 1920) + v * ρ ^ 2 * (tp5 / 1920) ≤ AX * ρ ^ 2 := by
  have u1 := mul_le_mul_of_nonneg_left t1 (sub_nonneg.mpr hc1)
  have u3 := mul_le_mul_of_nonneg_left t3 hρ
  have u4 := mul_le_mul_of_nonneg_left t4 (mul_nonneg hc0 hρ)
  have u5 := mul_le_mul_of_nonneg_left t5 (mul_nonneg hv (sq_nonneg ρ))
  have w3 := mul_le_mul_of_nonneg_left m3 (mul_nonneg hN hρ)
  have w4 := mul_le_mul_of_nonneg_left m4 (mul_nonneg hN (mul_nonneg hc0 hρ))
  have w5 := mul_le_mul_of_nonneg_left m5 (mul_nonneg hN (mul_nonneg hv (sq_nonneg ρ)))
  have hc := mul_le_mul_of_nonneg_left core hN
  have hA' := mul_le_mul_of_nonneg_right hA (sq_nonneg ρ)
  nlinarith [u1, u3, u4, u5, w3, w4, w5, hc, hA', t2]


end Low6969GateCell

end Merged_Low6969GateGlueT

-- merged module Low6969GateGateT
section Merged_Low6969GateGateT

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace Low6969GateCell
open P3 (K)
open K1_13 (Row Shape shape InBox)
open Low6969GateBilinear (tpOf)
open Low6969GateFreeCard (mx)
open Low6969SharedPrice (coord)
open Low6969GateCertCF (cvOf cvOf_le certF certF_bounds certF_class)
open scoped Polynomial BigOperators

theorem sum_tail (lv : Lv) (n : ℕ) (hn : n = lv.length) (L : ℕ) (hL : n ≤ L) (F : ℕ → ℕ)
    (hF : ∀ i, n ≤ i → F i = 0) : ∑ i ∈ Finset.range L, F i = ∑ i ∈ Finset.range n, F i := by
  symm
  apply Finset.sum_subset (Finset.range_mono hL)
  intro i _ hi
  exact hF i (by simpa using hi)

theorem hI_of_free (G : Gt) (hG : G.Ok) (hx : 3 * G.xt ≤ G.xj) (hpos : 0 < G.lb ∧ 0 < G.lj ∧ 0 < G.lt)
    (r0 : ℕ) (ws : List ℕ) (lv : Lv) (n : ℕ) (hn : n = lv.length) (hr0 : r0 + ws.length ≤ n + 1)
    (hall : allOK G r0 ws lv 0 n = true)
    (ρ0 amax : ℕ) (hρ0 : 0 < ρ0) (hru : ρ0 + amax ≤ n + 1)
    (hamax : ∀ a, a * G.lb ≤ 4024 → a * G.lj ≤ 1679 → a * G.lt ≤ 500 → a ≤ amax)
    (hS0 : G.tsep ≤ G.sc * G.A * VD)
    (hS1 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 ≤ (G.sc * G.A * VD - G.tsep) * ρ0)
    (hS2 : 2 * VD * TT G (mx G.xb G.xj) G.xj G.xt 4024 1679 500 * ρ0 +
        VD * (2 * TT G 4024 1679 500 4024 1679 500 + amax * amax * G.tsep) ≤ (G.sc * G.A * VD - G.tsep) * (ρ0 * ρ0))
    (i : ℕ) (x : Fin 3 → ℕ) (hxl : G.lb ≤ x 0 ∧ G.lj ≤ x 1 ∧ G.lt ≤ x 2) (a : ℕ) (η : Fin 3 → ℕ)
    (hfit : ∀ k, a * x k + η k ≤ Bof lv i k) (hv : η 2 ≤ η 0 ∧ 3 * η 2 ≤ η 1 ∧ η 1 ≤ 2 * η 0 + η 2)
    (hfree : Wof lv i < Low6969GateShape.free (fun k => Bof lv i k - (a * x k + η k))) :
    a < i + 1 ∧ lhsV (mkPr G (i + 1) a (cvOf r0 ws (i + 1) a).1 (cvOf r0 ws (i + 1) a).2 (Wof lv i)
        (Bof lv i 0) (Bof lv i 1) (Bof lv i 2)) (Bof lv i 0 - a * G.lb - η 0) (Bof lv i 1 - a * G.lj - η 1)
        (Bof lv i 2 - a * G.lt - η 2) (η 0) (η 1) (η 2) ≤
      (mkPr G (i + 1) a (cvOf r0 ws (i + 1) a).1 (cvOf r0 ws (i + 1) a).2 (Wof lv i)
        (Bof lv i 0) (Bof lv i 1) (Bof lv i 2)).rhs := by
  by_cases hi : i < n
  · have hok := allOK_get G r0 ws lv n hall i hi
    unfold okAt at hok
    have hB0 : Bof lv i 0 = (lv.getD i dflt).1 := rfl
    have hB1 : Bof lv i 1 = (lv.getD i dflt).2.1 := rfl
    have hB2 : Bof lv i 2 = (lv.getD i dflt).2.2.1 := rfl
    have hfree' : (lv.getD i dflt).2.2.2 < Low6969GateShape.free
        (fun k => ![(lv.getD i dflt).1, (lv.getD i dflt).2.1, (lv.getD i dflt).2.2.1] k - (a * x k + η k)) := hfree
    have hfit' : ∀ k, a * x k + η k ≤ ![(lv.getD i dflt).1, (lv.getD i dflt).2.1, (lv.getD i dflt).2.2.1] k := hfit
    obtain ⟨hlt, c, hc, hle⟩ := level_sound G hG hx hpos (i + 1) _ _ _ _ 80 (fun a => some (cvOf r0 ws (i + 1) a))
      (fun a c hc => by simp only [Option.some.injEq] at hc; subst hc; exact cvOf_le r0 ws (i + 1) a) hok x hxl a η
      hfit' hv hfree'
    simp only [Option.some.injEq] at hc
    subst hc
    exact ⟨hlt, by simpa [Wof, hB0, hB1, hB2] using hle⟩
  · have hge : n ≤ i := by omega
    have hd : lv.getD i dflt = dflt := by
      rw [List.getD_eq_default]; omega
    have hB0 : Bof lv i 0 = 4024 := by unfold Bof; simp only [hd]; rfl
    have hB1 : Bof lv i 1 = 1679 := by unfold Bof; simp only [hd]; rfl
    have hB2 : Bof lv i 2 = 500 := by unfold Bof; simp only [hd]; rfl
    have hW0 : Wof lv i = 0 := by unfold Wof; simp only [hd]; rfl
    have f0 := hfit 0
    have f1 := hfit 1
    have f2 := hfit 2
    rw [hB0] at f0
    rw [hB1] at f1
    rw [hB2] at f2
    have l0 := Nat.mul_le_mul_left a hxl.1
    have l1 := Nat.mul_le_mul_left a hxl.2.1
    have l2 := Nat.mul_le_mul_left a hxl.2.2
    have ha : a ≤ amax := hamax a (by nlinarith) (by nlinarith) (by nlinarith)
    have hlt : a < i + 1 := by omega
    refine ⟨hlt, ?_⟩
    rw [hB0, hB1, hB2, hW0]
    have hρ : ρ0 ≤ i + 1 - a := by omega
    have key := ExpandedGate6970.tail_ok G hG hx (i + 1 - a) (cvOf r0 ws (i + 1) a).1 (cvOf r0 ws (i + 1) a).2 a amax ρ0 hρ hρ0
      (by have := cvOf_le r0 ws (i + 1) a; omega)
      (cvOf_tail r0 ws (i + 1) a amax (by omega) ha hlt) ha hS0 hS1 hS2
      (yb := 4024 - a * G.lb - η 0) (yj := 1679 - a * G.lj - η 1) (yt := 500 - a * G.lt - η 2)
      (hb := η 0) (hj := η 1) (ht := η 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [lhsV_eq]
    exact key

theorem hsum_of (lv : Lv) (n : ℕ) (hn : n = lv.length) (hL : n ≤ Low6969GateFinal.levelCount)
    (hs : (∑ i ∈ Finset.range n, lsum lv i) < Low6969Prices.layerNeed) :
    ∑ i ∈ Finset.range Low6969GateFinal.levelCount,
      (Low6969Prices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) + Wof lv i) <
      Low6969Prices.layerNeed := by
  rw [sum_tail lv n hn _ hL]
  · have : ((∑ i ∈ Finset.range n, (Low6969Prices.symbolCount - Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1)
        (Bof lv i 2) + Wof lv i) : ℕ) : ℤ) ≤ ∑ i ∈ Finset.range n, ((Low6969Prices.symbolCount : ℤ) -
        ambLB (lv.getD i dflt).1 (lv.getD i dflt).2.1 (lv.getD i dflt).2.2.1 + (Wof lv i : ℤ)) := by
      push_cast
      apply Finset.sum_le_sum
      intro i _
      have h1 := ambLB_le (lv.getD i dflt).1 (lv.getD i dflt).2.1 (lv.getD i dflt).2.2.1
      have h2 := Low6969GateAmb.amb_le (Bof lv i 0) (Bof lv i 1) (Bof lv i 2)
      have e : Low6969GateBox.ambCount (Bof lv i 0) (Bof lv i 1) (Bof lv i 2) =
          Low6969GateBox.ambCount (lv.getD i dflt).1 (lv.getD i dflt).2.1 (lv.getD i dflt).2.2.1 := rfl
      rw [e] at h2 ⊢
      push_cast [Nat.cast_sub h2]
      linarith
    have h3 := lt_of_le_of_lt this hs
    exact_mod_cast h3
  · intro i hi
    have hd : lv.getD i dflt = dflt := by rw [List.getD_eq_default]; omega
    have hB0 : Bof lv i 0 = 4024 := by unfold Bof; simp only [hd]; rfl
    have hB1 : Bof lv i 1 = 1679 := by unfold Bof; simp only [hd]; rfl
    have hB2 : Bof lv i 2 = 500 := by unfold Bof; simp only [hd]; rfl
    have hW0 : Wof lv i = 0 := by unfold Wof; simp only [hd]; rfl
    rw [hB0, hB1, hB2, hW0, Low6969GateAmb.amb_full 4024 1679 500 le_rfl le_rfl le_rfl]
    simp


end Low6969GateCell

end Merged_Low6969GateGateT

end Merged_Low6969GateGateT

-- merged module Low6969GateThetaOrd
section Merged_Low6969GateThetaOrd

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option Elab.async false

namespace Low6969GateBilinear

open K1_13

theorem mixed32_formula (x y z w : Shape) :
    mixed32 x y z w = (No z.b z.j z.t w.b w.j w.t x.b x.j x.t y.b y.j y.t).toNat := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨w1, w2, w3⟩ := w
  unfold mixed32
  congr 1
  simp only [difference, volume32, Shape.plus, No]
  push_cast
  ring

theorem ocone_expand (P : OP) (c1 c2 c3 d1 d2 d3 : ℤ) :
    P.cone c1 c2 c3 d1 d2 d3 =
      c1*d1 * P.ray 0 0 + c1*d2 * P.ray 0 1 + c1*d3 * P.ray 0 2 +
      c2*d1 * P.ray 1 0 + c2*d2 * P.ray 1 1 + c2*d3 * P.ray 1 2 +
      c3*d1 * P.ray 2 0 + c3*d2 * P.ray 2 1 + c3*d3 * P.ray 2 2 := by
  simp only [OP.ray, OP.cone, No]
  simp
  ring

theorem otheta_cone (Px Ph : OP) (num den : ℤ)
    (h : ∀ i k : Fin 3, den * Px.ray i k ≤ num * Ph.ray i k)
    (c1 c2 c3 d1 d2 d3 : ℤ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hd3 : 0 ≤ d3) :
    den * Px.cone c1 c2 c3 d1 d2 d3 ≤ num * Ph.cone c1 c2 c3 d1 d2 d3 := by
  rw [ocone_expand, ocone_expand]
  have key : ∀ (a b : ℤ) (i k : Fin 3), 0 ≤ a → 0 ≤ b →
      den * ((a*b) * Px.ray i k) ≤ num * ((a*b) * Ph.ray i k) := by
    intro a b i k ha hb
    have := mul_le_mul_of_nonneg_left (h i k) (mul_nonneg ha hb)
    linarith
  have := key c1 d1 0 0 hc1 hd1
  have := key c1 d2 0 1 hc1 hd2
  have := key c1 d3 0 2 hc1 hd3
  have := key c2 d1 1 0 hc2 hd1
  have := key c2 d2 1 1 hc2 hd2
  have := key c2 d3 1 2 hc2 hd3
  have := key c3 d1 2 0 hc3 hd1
  have := key c3 d2 2 1 hc3 hd2
  have := key c3 d3 2 2 hc3 hd3
  linarith

theorem mixed32_cone (z w q1 q2 : Shape)
    (h1c : q1.j ≤ q1.b) (h1t : 3 * q1.t ≤ q1.j) (h2c : q2.j ≤ q2.b) (h2t : 3 * q2.t ≤ q2.j) :
    mixed32 q1 q2 z w =
      ((opOf z w).cone ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
        ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t).toNat := by
  rw [mixed32_formula]
  congr 1
  simp only [OP.cone, opOf]
  congr 1 <;> push_cast [Nat.cast_sub h1c, Nat.cast_sub h1t, Nat.cast_sub h2c, Nat.cast_sub h2t] <;> ring_nf

theorem mixed32_theta (zx wx zh wh q1 q2 : Shape) (num den : ℕ)
    (h : ∀ i k : Fin 3, (den : ℤ) * (opOf zx wx).ray i k ≤ num * (opOf zh wh).ray i k)
    (h1c : q1.j ≤ q1.b) (h1t : 3 * q1.t ≤ q1.j) (h2c : q2.j ≤ q2.b) (h2t : 3 * q2.t ≤ q2.j) :
    den * mixed32 q1 q2 zx wx ≤ num * mixed32 q1 q2 zh wh := by
  rw [mixed32_cone zx wx q1 q2 h1c h1t h2c h2t, mixed32_cone zh wh q1 q2 h1c h1t h2c h2t]
  have := otheta_cone _ _ (num : ℤ) (den : ℤ) h
    ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
    ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  generalize (opOf zx wx).cone ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
        ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t = A at this ⊢
  generalize (opOf zh wh).cone ((q1.b - q1.j : ℕ) : ℤ) ((q1.j - 3 * q1.t : ℕ) : ℤ) q1.t
        ((q2.b - q2.j : ℕ) : ℤ) ((q2.j - 3 * q2.t : ℕ) : ℤ) q2.t = B at this ⊢
  have hn : (0:ℤ) ≤ num := by positivity
  have hd : (0:ℤ) ≤ den := by positivity
  have eA : (A.toNat : ℤ) = max A 0 := Int.toNat_eq_max A
  have eB : (B.toNat : ℤ) = max B 0 := Int.toNat_eq_max B
  have : ((den * A.toNat : ℕ) : ℤ) ≤ ((num * B.toNat : ℕ) : ℤ) := by
    push_cast
    rw [eA, eB]
    rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB
    · rw [max_eq_left hA, max_eq_left hB]; exact this
    · rw [max_eq_left hA, max_eq_right hB]; nlinarith
    · rw [max_eq_right hA, max_eq_left hB]; nlinarith
    · rw [max_eq_right hA, max_eq_right hB]; simp
  exact_mod_cast this

end Low6969GateBilinear

end Merged_Low6969GateThetaOrd
end Z6969Source2430

end ZMerged_Z6969Pack0859
