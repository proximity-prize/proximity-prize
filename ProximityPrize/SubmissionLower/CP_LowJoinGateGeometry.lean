import ProximityPrize.SubmissionLower.CP_LowJoinSharedCount
import ProximityPrize.SubmissionLower.Z6970H2307PreciseOrdinary

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 4400000

-- Source: ProximityPrize.SubmissionLower.Low6969GateTilted
section Z6969Source2413
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateComparison
section Merged_Low6969GateComparison

set_option autoImplicit false
set_option Elab.async false

namespace LowJoinGate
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
end LowJoinGate

end Merged_Low6969GateComparison

-- merged module Low6969GateTilted
section Merged_Low6969GateTilted

set_option autoImplicit false
set_option Elab.async false

namespace LowJoinGate
noncomputable section

open Low48BentCycle (Family mixedDegree properCut cycleComparison divisorBound diagonalExponents
  rawFamily capFamily capSum ambient_cap integral)
open Low48BentLattice (Cap Allowed Chamber latticePoints)
open Low48BentSupport (graph lifted)
open LowJoinOrdinaryPrices (SmallFactor taylorLength)
open LowJoinGeometryCut_2 (Branch)
open LowJoinGeometryCut_2_3 (graphLift chart_index_eq graphLift_same_chart
  membership_same_chart graphLift_comap member_proper_on_graph)
open K1_13 (Row Shape shape)
open K1_13_6 (GeoJets GeoField toGeneric intersectionIdeal cycleLength)
open K1_13_6_2 (JetPoint GeoJets5)
open K1_13_6_2_4 (Exponent Component DimLE OfDim LengthAt ambient_dim cylinder cylinder_injective
  dim_le_after_section oldEmbedding pointIdeal sectionIdeal)
open K1_13_6_2_4_1 (positiveDiagonal)
open LowJoinActiveCycle (Section Doubled Slice Chart)
open MvPolynomial
open scoped BigOperators Pointwise
open LowJoinActiveCycle (square_support bound_marks)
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
  LowJoinOrdinaryPrices.ambientMix [(q₁, 0), (q₂, 0), LowJoinOrdinaryPrices.bentGraph p,
    LowJoinOrdinaryPrices.bentLift (taylorLength - 4) p, LowJoinOrdinaryPrices.bentLift (taylorLength - 3) p]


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
  have h := LowJoinActiveCycle.ordinary_chart ht b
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
  have hgraph := @LowJoinGeometryCut_2_3_1.proof f Q l
  have hmember := @LowJoinGeometryCut_2_3_2.proof f Q l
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
end LowJoinGate

end Merged_Low6969GateTilted
end Z6969Source2413


-- Source: ProximityPrize.SubmissionLower.Low6969GateTally
section Z6969Source2415
set_option autoImplicit true
set_option Elab.async false

-- merged module Low6969GateOrdinary
section Merged_Low6969GateOrdinary

set_option autoImplicit false
set_option Elab.async false

namespace LowJoinGate
noncomputable section

open LowJoinOrdinaryPrices (SmallFactor primaryBox taylorLength)
open LowJoinGeometryCut (membershipTest)
open LowJoinGeometryCut_2 (Branch Slice4 budget4)
open K1_13 (Row Shape shape InBox chart mixed32 volume32 difference)
open K1_13_6 (GeoJets GeoField toGeneric divisorIdeal cycleLength intersectionIdeal separant)
open K1_13_6_2 (JetPoint Box4)
open K1_13_6_2_3 (ChamberBox dimension capCoeff polarize mixedDegree localWeight pointIdeal
  chart_box generic_box regular_cut cut_dimension dimension_bot pair_regular intersection_eq
  surface_dimension weight_cast weight_pos point_injective point_prime point_degree point_proper_section)
open scoped BigOperators
open LowJoinGeometryCut_2_2 (surface_slice_sum ambient_degree)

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
end LowJoinGate

end Merged_Low6969GateOrdinary

-- merged module Low6969GateTally
section Merged_Low6969GateTally

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

namespace LowJoinGate
noncomputable section

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinOrdinaryPrices (taylorLength)
open LowJoinSharedTally (Data)
open scoped Polynomial BigOperators

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

theorem tilted_pair_tally (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (G₁ G₂ : Row 4) (hG₁ : G₁ ≠ 0)
    (hrel : IsRelPrime (toGeneric G₁) (toGeneric G₂))
    (weight : Ideal GeoJets → ℕ) (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f))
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
end LowJoinGate

end Merged_Low6969GateTally
end Z6969Source2415

-- Source: ProximityPrize.SubmissionLower.LowJoinGateAssembly
section Z6969Source2416
set_option autoImplicit true
set_option Elab.async false

-- merged module LowJoinGateCombine
section Merged_Low6969GateCombine

set_option autoImplicit false

namespace LowJoinGateCombine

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


end LowJoinGateCombine

end Merged_Low6969GateCombine

-- merged module LowJoinGateAssembly
section Merged_Low6969GateAssembly

set_option autoImplicit false

namespace LowJoinGateAssembly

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
  have h := LowJoinGateCombine.combine S μ e m g ρ cc v Tgg Tmg Tem Teg Tee hc0 hc1 hv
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

end LowJoinGateAssembly

end Merged_Low6969GateAssembly
end Z6969Source2416



-- merged module LowJoinGateOrder
section Merged_Low6969GateOrder

set_option autoImplicit false

namespace LowJoinGateOrder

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

end LowJoinGateOrder

end Merged_Low6969GateOrder

-- merged module LowJoinGateCount
section Merged_Low6969GateCount

set_option autoImplicit false
set_option Elab.async false

namespace LowJoinGateCount

open P3 (K)
open K1_13 (Row Shape shape InBox chart mixed32)
open K1_13_6 (GeoJets toGeneric cycleLength intersectionIdeal)
open K1_13_6_1_2 (VanishesTo pair_height)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinOrdinaryPrices (taylorLength)
open LowJoinSharedTally (Data)
open scoped Polynomial BigOperators
open LowJoinSharedChooseCut (mem_of_order)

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
    (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) ≤
      LowJoinGate.tiltedPair (shape f).chamber q₁ q₂ := by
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
  exact LowJoinGate.tilted_pair_tally D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2 hR1' hrel
    (fun P => α P * β P) htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ (fun b hb => by
      obtain ⟨hbF, hpos⟩ := Finset.mem_filter.mp hb
      have hαp : 0 < α b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      have hβp : 0 < β b.surface := Nat.pos_of_ne_zero (fun h => by simp [h] at hpos)
      exact branch_pair_weight input b hR1 hrel (hα b hbF) (hβ b hbF) hαp hβp)

theorem pair_sum_tilted_rat (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (R1 R2 : Row 4) (hR1 : toGeneric R1 ≠ 0)
    (hR1' : R1 ≠ 0) (hrel : IsRelPrime (toGeneric R1) (toGeneric R2))
    (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f)) (q₁ q₂ : Shape) (hQ₁ : InBox (shape R1) q₁)
    (hQ₂ : InBox (shape R2) q₂) (hq₁ : Low48BentLattice.Chamber (q₁, 0))
    (hq₂ : Low48BentLattice.Chamber (q₂, 0)) (α β : Ideal GeoJets → ℕ)
    (hα : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R1) (α b.surface))
    (hβ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric R2) (β b.surface)) :
    ∑ b ∈ F, ((α b.surface : ℚ) * β b.surface) * ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (LowJoinGate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920 := by
  have h := pair_sum_tilted D input F hF R1 R2 hR1 hR1' hrel htilt q₁ q₂ hQ₁ hQ₂ hq₁ hq₂ α β hα hβ
  have h' : ((1920 * (∑ b ∈ F, α b.surface * β b.surface * (b.weight * (D.points b).card)) : ℕ) : ℚ) ≤
      (LowJoinGate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) := by exact_mod_cast h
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
  have h := LowJoinGate.ordinary_pair_tally D input F' (fun b hb => hF (Finset.mem_filter.mp hb).1) R1 R2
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

end LowJoinGateCount

end Merged_Low6969GateCount

-- merged module LowJoinGateTwoCut
section Merged_Low6969GateTwoCut

set_option autoImplicit false
set_option Elab.async false

namespace LowJoinGateTwoCut

open P3 (K)
open K1_13 (Row Shape shape InBox mixed32)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinSharedTally (Data)
open scoped Polynomial BigOperators

def ClassCert (r a : ℕ) (cc v : ℚ) : Prop :=
  ∀ e m : ℕ, 1 ≤ e →
    ((r - a : ℕ) : ℚ) ^ 2 ≤ (1 - cc) * (((r - e * a - m : ℕ) : ℚ) * ((r - e * a - m : ℕ) : ℚ)) +
      (m : ℚ) * ((r - e * a - m : ℕ) : ℚ) + ((r - a : ℕ) : ℚ) * ((e : ℚ) * m) +
      cc * ((r - a : ℕ) : ℚ) * ((e : ℚ) * ((r - e * a - m : ℕ) : ℚ)) +
      v * ((r - a : ℕ) : ℚ) ^ 2 * ((e : ℚ) * ((e : ℚ) - 1))

theorem classCert_zero (r : ℕ) : ClassCert r 0 0 0 := by
  intro e m he
  have h := LowJoinGateCombine.class_zero r e m (r - 0 * e - m) he (by omega)
  simp only [Nat.zero_mul, Nat.zero_sub, Nat.sub_zero, Nat.cast_zero, sub_zero, zero_mul, one_mul, mul_zero,
    add_zero] at h ⊢
  nlinarith [h]

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ} {S : Set (Ideal GeoJets)}

theorem two_cut_count_tilted (D : Data Γ s f Q l S) (input : CutInput Γ s f Q l)
    (F : Finset (Branch f Q l)) (hF : F ⊆ D.branches) (H G₁ G₂ sf : Row 4)
    (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f))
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
      (1 - cc) * ((LowJoinGate.tiltedPair (shape f).chamber q₁ q₂ : ℚ) / 1920) +
      (LowJoinGate.tiltedPair (shape f).chamber qH q₁ : ℚ) / 1920 +
      ((r - a : ℕ) : ℚ) * ((LowJoinGate.tiltedPair (shape f).chamber qf qH : ℚ) / 1920) +
      cc * ((r - a : ℕ) : ℚ) *
        ((LowJoinGate.tiltedPair (shape f).chamber qf q₁ : ℚ) / 1920) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((LowJoinGate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    letI := b.base.isPrime
    rw [hsfdef]
    exact LowJoinGateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact LowJoinGateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact LowJoinGateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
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
  have hgg := LowJoinGateCount.pair_sum_tilted_rat D input F hF G₁ G₂ hG0' hG0 hGG htilt q₁ q₂ hb₁ hb₂ hc₁ hc₂ g g hg₁ hg₂
  have hmg := LowJoinGateCount.pair_sum_tilted_rat D input F hF H G₁ hH0' hH0 hHG htilt qH q₁ hbH hb₁ hcH hc₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := LowJoinGateCount.pair_sum_tilted_rat D input F hF f H hf0' hf0 hfH htilt qf qH hbf hbH hcf hcH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := LowJoinGateCount.pair_sum_tilted_rat D input F hF f G₁ hf0' hf0 hfG htilt qf q₁ hbf hb₁ hcf hc₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := LowJoinGateCount.pair_sum_tilted_rat D input F hF f sf hf0' hf0 hfs htilt qf qs hbf hbs hcf hcs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (LowJoinGate.tiltedPair (shape f).chamber qf qs : ℚ) / 1920 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := LowJoinGateAssembly.combine_branches F Branch.surface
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
      (1 - cc) * ((mixed32 q₁ q₂ (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      (mixed32 qH q₁ (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 +
      ((r - a : ℕ) : ℚ) * ((mixed32 qf qH (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      cc * ((r - a : ℕ) : ℚ) *
        ((mixed32 qf q₁ (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) +
      v * ((r - a : ℕ) : ℚ) ^ 2 *
        ((mixed32 qf qs (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32) := by
  classical
  have hsep : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric sf) (e b.surface - 1) := by
    intro b hb
    letI := b.base.isPrime
    rw [hsfdef]
    exact LowJoinGateOrder.separant_order b.surface (hef b hb).1
  let g : Ideal GeoJets → ℕ := fun P => r - e P * a - m P
  have hg₁ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₁) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact LowJoinGateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₁ b hb)
  have hg₂ : ∀ b ∈ F, @VanishesTo _ _ b.surface b.base.isPrime (toGeneric G₂) (g b.surface) := by
    intro b hb
    letI := b.base.isPrime
    exact LowJoinGateOrder.cofactor_order b.surface (hef b hb).2 (hmH b hb).2 (hQ₂ b hb)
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
  have hgg := LowJoinGateCount.pair_sum_ordinary_rat D input F hF G₁ G₂ hG0' hG0 hGG q₁ q₂ hc₁ hc₂ hb₁ hb₂ g g hg₁ hg₂
  have hmg := LowJoinGateCount.pair_sum_ordinary_rat D input F hF H G₁ hH0' hH0 hHG qH q₁ hcH hc₁ hbH hb₁ m g
    (fun b hb => (hmH b hb).1) hg₁
  have hem := LowJoinGateCount.pair_sum_ordinary_rat D input F hF f H hf0' hf0 hfH qf qH hcf hcH hbf hbH e m
    (fun b hb => (hef b hb).1) (fun b hb => (hmH b hb).1)
  have heg := LowJoinGateCount.pair_sum_ordinary_rat D input F hF f G₁ hf0' hf0 hfG qf q₁ hcf hc₁ hbf hb₁ e g
    (fun b hb => (hef b hb).1) hg₁
  have hee := LowJoinGateCount.pair_sum_ordinary_rat D input F hF f sf hf0' hf0 hfs qf qs hcf hcs hbf hbs e (fun P => e P - 1)
    (fun b hb => (hef b hb).1) hsep
  have hee' : ∑ b ∈ F, ((e b.surface : ℚ) * ((e b.surface : ℚ) - 1)) *
      ((b.weight * (D.points b).card : ℕ) : ℚ) ≤
      (mixed32 qf qs (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 1) (shape f).chamber) (K1_13.chart (LowJoinOrdinaryPrices.taylorLength + 2) (shape f).chamber) : ℚ) / 32 := by
    refine le_trans (le_of_eq ?_) hee
    apply Finset.sum_congr rfl
    intro b hb
    rw [Nat.cast_sub (he1 b hb)]; simp
  have h := LowJoinGateAssembly.combine_branches F Branch.surface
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

end LowJoinGateTwoCut

end Merged_Low6969GateTwoCut


-- merged module LowJoinGateFinal
section Merged_Low6969GateFinal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

namespace LowJoinGateFinal

open P3 (K)
open K1_13 (Row Shape shape InBox)
open K1_13_6 (GeoJets toGeneric)
open K1_13_6_1_2 (VanishesTo)
open LowJoinSharedPrice (coord)
open LowJoinGeometryCut (CutInput)
open LowJoinGeometryCut_2 (Branch)
open LowJoinSharedTally (Data)
open LowJoinSharedTallyNew (tally)
open LowJoinSharedPersistent (Persistent)
open LowJoinSharedRational (FractionJet toGeometric)
open LowJoinSharedShapeRank (ambient contactSpace)
open scoped Polynomial BigOperators

instance infiniteGenericField : Infinite K1_13_6.GenericField :=
  Infinite.of_injective (algebraMap (Polynomial K1_13.Geom) K1_13_6.GenericField)
    (IsFractionRing.injective (Polynomial K1_13.Geom) K1_13_6.GenericField)

def levelCount : ℕ := 1 + LowJoinOrdinaryPrices.primaryCutoff / LowJoinOrdinaryPrices.layerWidth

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

noncomputable def Tt (p q₁ q₂ : Shape) : ℚ := (LowJoinGate.tiltedPair p q₁ q₂ : ℚ) / 1920

noncomputable def rhs (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : ℚ :=
  let p := (shape f).chamber
  let Yb : Fin 3 → ℕ := fun i => B i - (a * coord (shape f) i + η i)
  (1 - cc) * Tt p (boxOf Yb) (boxOf Yb) + Tt p (boxOf η) (boxOf Yb) +
    ((r - a : ℕ) : ℚ) * Tt p (shape f).chamber (boxOf η) +
    cc * ((r - a : ℕ) : ℚ) * Tt p (shape f).chamber (boxOf Yb) +
    v * ((r - a : ℕ) : ℚ) ^ 2 * Tt p (shape f).chamber qs

def GoodAt (A : ℕ) (f : Row 4) (qs : Shape) (r a : ℕ) (cc v : ℚ) (B η : Fin 3 → ℕ) : Prop :=
  a < r ∧ LowJoinGateTwoCut.ClassCert r a cc v ∧ rhs f qs r a cc v B η ≤ (A : ℚ) * ((r - a : ℕ) : ℚ) ^ 2

theorem exact_order_fun (S : Finset (Ideal GeoJets)) (hS : ∀ P ∈ S, P.IsPrime) {g : GeoJets} (hg : g ≠ 0) :
    ∃ e : Ideal GeoJets → ℕ, ∀ (P : Ideal GeoJets) (hP : P ∈ S),
      @VanishesTo _ _ P (hS P hP) g (e P) ∧ ¬ @VanishesTo _ _ P (hS P hP) g (e P + 1) := by
  classical
  have hex : ∀ P : Ideal GeoJets, ∃ n : ℕ, ∀ hP : P ∈ S,
      @VanishesTo _ _ P (hS P hP) g n ∧ ¬ @VanishesTo _ _ P (hS P hP) g (n + 1) := by
    intro P
    by_cases hP : P ∈ S
    · haveI := hS P hP
      obtain ⟨n, hn⟩ := LowJoinGateOrder.exists_exact_order P hg
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose e he using hex
  exact ⟨e, fun P hP => he P hP⟩

variable {Γ : Finset K} {s : K → (Polynomial K)} {f Q : Row 4} {l : ℕ}

theorem level_dichotomy (hf : LowJoinOrdinaryPrices.SmallFactor f)
    (D : Data Γ s f Q l {P | Persistent Γ s P}) (input : CutInput Γ s f Q l)
    (htilt : LowJoinOrdinaryPrices.tiltedFits (shape f))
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
    have hmain := LowJoinGateTwoCut.two_cut_count_tilted D input D.branches (subset_refl _) H K1 K2
      (K1_13_6.separant f) htilt (shape f).chamber (boxOf fun k => coord (shape H) k)
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k))
      (boxOf fun k => B k - (a * coord (shape f) k + coord (shape H) k)) qs
      (hbox f) (inBox_boxOf (fun k => le_rfl)) (inBox_boxOf hs1) (inBox_boxOf hs2) hbs
      (hch f) (boxOf_chamber _) (boxOf_chamber _) (boxOf_chamber _) hcs r a (cert a).1 (cert a).2
      (hc0 a) (hc1 a) (hv0 a) hcertA e m hf0 hH0 hK10 hf0' hH0' hK10' hsf0 hsf0' hfH hfG hHG hGG hfs
      (fun b hb => he b.surface (hmemS b hb)) (fun b hb => hm' b.surface (hmemS b hb)) rfl
      (fun b hb => hQ1 b.surface (hmemS b hb)) (fun b hb => hQ2 b.surface (hmemS b hb)) hlt.le
    have hρ : (0 : ℚ) < ((r - a : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    have hN := LowJoinGateTwoCut.mark_bound_of_good hρ hmain (by exact hrhs)
    have : ((tally D D.branches : ℕ) : ℚ) ≤ (A : ℚ) := by
      simpa [tally] using hN
    exact_mod_cast this


end LowJoinGateFinal

end Merged_Low6969GateFinal

