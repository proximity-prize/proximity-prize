import ProximityPrize.SubmissionLower.Low6972Below2282Base
import ProximityPrize.SubmissionLower.E6970ReceiptBase

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-!
# Low-Window Leading Lower-Row Bound for `A = 179,711`, `M.overhead ≤ 2282`

Adapts `Height2307LeadingLeading.lower_count` from `Low6969Prices.Messages` to `Messages2282`,
reusing all geometric/algebraic sub-proofs (`Height2307LeadingLeadingFirst.proof`,
`Height2307LeadingLeading_1_1/1_2/1_3`, `Height2307LeadingLeading_2.chart_of_whole`,
`chart_degree`, `factor_cover`, `lifted_chart`) verbatim (made possible by the `c = 0` weight cap
in `Low6972Below2282Anchor`) and proving `scaleDen * Γ.card ≤ scaleNum * lowerCap t`.
-/

namespace Koala6972.Low2282Lower

noncomputable section

open Polynomial Finset MvPolynomial
open P3 (I K node)
open K1_13 (Geom Row embed extend atJet indexDegree)
open K1_13_5 (RegularAt NodeCapacity NodeFamily separant)
open K1_13_5_4 (GeometricX GeoRow genericRow genericCoeff genericCoeff_injective
  jetPoint regularLocus eval_genericRow_at_point jetPoint_injOn)
open Low6969Prices (taylorLength physicalDegree)
open Height2307Leading (LowerRow lowerWidth lowerIndex lowerTop lowerCap)
open Height2307LeadingLeading (FirstRow FirstFactors SecondFactors Whole ProperCover
  mixedBudget invariantBudget firstWidth firstIndex firstExponent firstChartTotal firstChartTop
  firstMixedBudget factor_cover)
open Height2307LeadingLeading_1 (Coefficients CoefficientIdeal CurveIndex coefficientPoint
  coefficientPolynomial oldCut oldNext oldCutIdeal properComponents mem_properComponents
  componentLength SimpleInvariant nextCutLocus LiftedChart MixedSections ActualSolutionCurve
  ordinary_bound lifted_chart)
open Koala6972.Low2282Base (Messages2282 scaleDen scaleNum nodeCapacity_count_scaled
  scale_le_of_le scale_of_mul_46352)
open scoped BigOperators Polynomial

private theorem nodeFamily_count_2282 {w Γ s} (C : NodeFamily w Γ s) (h : Messages2282 w Γ s) :
    scaleDen * C.labels.card ≤ 82433 * (82414 * C.totalCap + 46352 * C.n) := by
  classical
  calc
    scaleDen * C.labels.card ≤ scaleDen * ∑ i, (C.part i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, scaleDen * (C.part i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i, 82433 * (82414 * C.cap i + 46352) :=
      Finset.sum_le_sum fun i _ => nodeCapacity_count_scaled (h.mono (C.sub i)) (C.localCapacity i)
    _ = 82433 * ∑ i, (82414 * C.cap i + 46352) := by rw [← Finset.mul_sum]
    _ = 82433 * (82414 * C.totalCap + 46352 * C.n) := by
      simp [NodeFamily.totalCap, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

/-! ### Coefficient-curve node capacity for `Messages2282` -/

private theorem recover_coefficients (S : Polynomial Geom) (hS : S.natDegree ≤ physicalDegree) :
    coefficientPolynomial (coefficientPoint S) = S.map (algebraMap Geom GeometricX) := by
  unfold coefficientPolynomial coefficientPoint
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Polynomial.monomial j (algebraMap Geom GeometricX (S.coeff j)))]
  conv_rhs => rw [Polynomial.as_sum_range' S taylorLength (Nat.lt_succ_of_le hS)]
  simp only [Polynomial.map_sum, Polynomial.map_monomial]

private theorem coefficientPoint_injOn_2282 {w Γ s} (h : Messages2282 w Γ s) :
    Set.InjOn (fun γ => coefficientPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ δ hδ heq
  apply h.distinct hγ hδ
  apply Polynomial.map_injective embed embed.injective
  apply Polynomial.map_injective (algebraMap Geom GeometricX) (algebraMap Geom GeometricX).injective
  have hdeg : ∀ η ∈ Γ, (extend (s η)).natDegree ≤ physicalDegree := by
    intro η hη
    simpa only [Polynomial.natDegree_map] using h.degree_le_70 hη
  rw [← recover_coefficients _ (hdeg _ hγ), ← recover_coefficients _ (hdeg _ hδ)]
  exact congrArg coefficientPolynomial heq

private def valueCut1 (x y : GeometricX) : GeoRow taylorLength :=
  (∑ j : Fin taylorLength, MvPolynomial.C (x ^ j.val) * MvPolynomial.X j) - MvPolynomial.C y

private theorem totalDegree_valueCut1 (x y : GeometricX) : (valueCut1 x y).totalDegree ≤ 1 := by
  unfold valueCut1
  apply (MvPolynomial.totalDegree_sub_C_le _ _).trans
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  simpa only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] using
    MvPolynomial.totalDegree_mul (MvPolynomial.C (x ^ j.val)) (MvPolynomial.X j)

private theorem eval_valueCut1 (a : Coefficients) (x y : GeometricX) :
    MvPolynomial.eval a (valueCut1 x y) = (coefficientPolynomial a).eval x - y := by
  simp only [valueCut1, coefficientPolynomial, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  exact congrArg (fun z : GeometricX => z - y) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private def constantEmbed : K →+* GeometricX := (algebraMap Geom GeometricX).comp embed

private def nodeCut1 (w : I → K) (i : I) : GeoRow taylorLength :=
  valueCut1 (constantEmbed (node i)) (constantEmbed (w i))

private theorem eval_nodeCut1_iff {w Γ s} (h : Messages2282 w Γ s) {γ : K} (hγ : γ ∈ Γ) (i : I) :
    MvPolynomial.eval (coefficientPoint (extend (s γ))) (nodeCut1 w i) = 0 ↔
      (s γ).eval (node i) = w i := by
  have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
    simpa only [Polynomial.natDegree_map] using h.degree_le_70 hγ
  rw [nodeCut1, eval_valueCut1, recover_coefficients _ hdeg, sub_eq_zero]
  unfold constantEmbed
  simp only [RingHom.comp_apply, Polynomial.eval_map_apply]
  exact (algebraMap Geom GeometricX).injective.eq_iff.trans embed.injective.eq_iff

private theorem nodeCapacity_of_coefficient_curve_2282 {w Γ s} {d : ℕ} (h : Messages2282 w Γ s)
    (Q : CoefficientIdeal) (hp : Q.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1)
    (hdegree : MvPolynomial.affineDegree Q ≤ (d : ℚ))
    (hcurve : ∀ γ ∈ Γ, coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX Q) :
    NodeCapacity w Γ s d := by
  classical
  let A := fun γ => coefficientPoint (extend (s γ))
  have hinj : Set.InjOn A (Γ : Set K) := coefficientPoint_injOn_2282 h
  by_cases hzero : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 0
  · have bound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) Q hzero
    have hsub : (↑(Γ.image A) : Set Coefficients) ⊆ MvPolynomial.zeroLocus GeometricX Q := by
      intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha
      exact hcurve γ hγ
    have hcard := Set.ncard_le_ncard hsub bound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj] at hcard
    have hcard' : (Γ.card : ℚ) ≤ d := (Nat.cast_le.mpr hcard).trans (bound.2.trans hdegree)
    refine ⟨∅, by simp, fun i _ => (Finset.card_filter_le _ _).trans ?_⟩
    exact_mod_cast hcard'
  have hone : (MvPolynomial.affineHilbertPolynomial Q).natDegree = 1 := by omega
  let persistent := Finset.univ.filter fun i => nodeCut1 w i ∈ Q
  refine ⟨persistent, ?_, ?_⟩
  · intro i hi γ hγ
    have he := hcurve γ hγ (nodeCut1 w i) (Finset.mem_filter.mp hi).2
    exact (eval_nodeCut1_iff h hγ i).mp he
  · intro i hi
    let cut := nodeCut1 w i
    have hcut : cut ∉ Q := fun hc => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    let J := Q ⊔ Ideal.span {cut}
    have hJ := MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hp hcut (totalDegree_valueCut1 (constantEmbed (node i)) (constantEmbed (w i)))
    have hjdim : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 := by
      rw [hone] at hJ
      exact Nat.eq_zero_of_le_zero hJ.1
    have hjdeg : MvPolynomial.affineDegree J ≤ MvPolynomial.affineDegree Q := by
      rw [MvPolynomial.affineDegree_of_natDegree_eq_zero hjdim, MvPolynomial.affineDegree, hone]
      simpa [hone] using hJ.2
    have bound := MvPolynomial.finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) J hjdim
    let selected := Γ.filter (fun γ => (s γ).eval (node i) = w i)
    have hsub : (↑(selected.image A) : Set Coefficients) ⊆ MvPolynomial.zeroLocus GeometricX J := by
      intro a ha
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hγ, he⟩ := Finset.mem_filter.mp hγ
      exact MvPolynomial.mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hcurve γ hγ, (eval_nodeCut1_iff h hγ i).mpr he⟩
    have hcard := Set.ncard_le_ncard hsub bound.1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))] at hcard
    have hcard' : (selected.card : ℚ) ≤ d :=
      (Nat.cast_le.mpr hcard).trans (bound.2.trans (hjdeg.trans hdegree))
    exact_mod_cast hcard'

private theorem curveCount_le_twice_degree_2282 {w Γ s} {d : ℕ} (h : Messages2282 w Γ s)
    (hd : 0 < d) (hc : NodeCapacity w Γ s d) : Γ.card ≤ 2 * d := by
  have hcount := nodeCapacity_count_scaled h hc
  dsimp only [scaleDen] at hcount
  omega

/-! ### First-order regular cover for `Messages2282` -/

section FirstOrder
open K1_13_5_3 (CenterField toCenter constants center chart plane marked toCenter_inj
  marked_injective aeval_plane plane_ne_zero plane_prime chart_degree chart_top
  degreeOf_le_index mem_capped capped_cut_card eval_at_center specialization_flatten flatten)
open PolynomialDifferential

private theorem exponent_sufficient : TaylorExponentSufficient 1 taylorLength firstExponent :=
  taylorExponentSufficient_firstOrder_tight 133378

private theorem chart_cut_agreement {f : Row 2} {S : Polynomial Geom} (hS : RegularAt 1 f S)
    (hD : S.natDegree ≤ 133378) (x y : Geom) :
    MvPolynomial.aeval (marked S)
      (taylorAgreementEquation center (chart f) taylorLength firstExponent (constants x) (constants y))
      = 0 ↔ S.eval x = y := by
  have hsol : differentialSpecialization (chart f) (S.map constants) = 0 := by
    rw [chart, ← map_differentialSpecialization, specialization_flatten, hS.1, Polynomial.map_zero]
  have hsf : differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) S ≠ 0 := by
    change differentialSpecialization
      (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight Geom (Fin 2)).symm f)) S ≠ 0
    rw [← MvPolynomial.optionEquivRight_symm_pderiv]
    exact (specialization_flatten (MvPolynomial.pderiv 1 f) S).substr hS.2
  have hsep : jetEvaluation (PolynomialDifferential.separant (chart f) (Fin.last 1))
      center (marked S) ≠ 0 := by
    change jetEvaluation (PolynomialDifferential.separant (chart f) 1) center (marked S) ≠ 0
    rw [marked, ← eval_differentialSpecialization, chart, ← map_separant,
      ← map_differentialSpecialization, eval_at_center]
    exact fun he => hsf (toCenter_inj (he.trans (map_zero _).symm))
  have hdeg : (S.map constants).degree < (taylorLength : WithBot ℕ) := by
    have hb : (S.map constants).natDegree ≤ 133378 := Polynomial.natDegree_map_le.trans hD
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hb)
  have hcharG : CharP Geom P3.p := charP_of_injective_ringHom embed.injective P3.p
  have : CharP CenterField P3.p := charP_of_injective_ringHom constants.injective P3.p
  have hpiv : ∀ i : ℕ, 1 < i → i < taylorLength → (i.choose 1 : CenterField) ≠ 0 := by
    intro i hi ht
    rw [Nat.choose_one_right]
    intro hz
    have hp := Nat.le_of_dvd (by omega : 0 < i)
      ((CharP.cast_eq_zero_iff CenterField P3.p i).mp hz)
    change 0x7f000001 ≤ i at hp
    change i < 133379 at ht
    omega
  rw [taylorAgreementEquation_eq_zero_iff center (chart f) exponent_sufficient (marked S)
      (by rwa [aeval_initialJetSeparant]) (constants x) (constants y)]
  rw [marked, rationalTaylorPolynomial_polynomialJet center (chart f) (S.map constants)
    hsol hsep hdeg hpiv, Polynomial.eval_map_apply, constants.injective.eq_iff]

private theorem plane_capped (f : Row 2) :
    plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (indexDegree f) := by
  intro m hm
  have hf := MvPolynomial.support_map_subset toCenter f hm
  exact ⟨MvPolynomial.le_totalDegree hf,
    (MvPolynomial.monomial_le_degreeOf 1 hf).trans (degreeOf_le_index f)⟩

private def firstNodeCut (w : I → K) (f : Row 2) (i : I) : MvPolynomial (Fin 2) CenterField :=
  taylorAgreementEquation center (chart f) taylorLength firstExponent
    (constants (embed (node i))) (constants (embed (w i)))

private theorem firstNodeCut_capped {top : Fin 17} (w : I → K) (f : Row 2)
    (hB : f.totalDegree ≤ firstWidth top) (hJ : indexDegree f ≤ firstIndex top) (i : I) :
    firstNodeCut w f i ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      (firstChartTotal top) (firstChartTop top) := by
  have ht : (firstNodeCut w f i).totalDegree ≤ firstChartTotal top := by
    refine (totalDegree_taylorAgreementEquation_le center (chart f)
      exponent_sufficient _ _).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left firstExponent
      (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1
  refine mem_capped _ ht (le_min ((MvPolynomial.degreeOf_le_totalDegree _ _).trans ht) ?_)
  exact degreeOf_taylorAgreementEquation_firstOrder_le center (chart f) (firstIndex top)
    taylorLength firstExponent exponent_sufficient
    ((chart_top f).trans ((degreeOf_le_index f).trans hJ)) _ _

private theorem firstNodeCut_vanishes {w : I → K} {f : Row 2} {S : Polynomial K}
    (hreg : RegularAt 1 f (extend S)) (hD : S.natDegree ≤ 133378) (i : I) :
    MvPolynomial.aeval (marked (extend S)) (firstNodeCut w f i) = 0 ↔
      S.eval (node i) = w i := by
  rw [firstNodeCut, chart_cut_agreement hreg (Polynomial.natDegree_map_le.trans hD),
    Polynomial.eval_map_apply, embed.injective.eq_iff]

private theorem first_factor_capacity_2282 {top : Fin 17} {w Γ s} (h : Messages2282 w Γ s)
    (f : Row 2) (hf : Irreducible f) (hp : 0 < f.degreeOf 1)
    (hB : f.totalDegree ≤ firstWidth top) (hJ : indexDegree f ≤ firstIndex top)
    (hreg : ∀ γ ∈ Γ, RegularAt 1 f (extend (s γ))) :
    NodeCapacity w Γ s
      (MvPolynomial.cappedDegreeMixedVolume f.totalDegree (indexDegree f)
        (firstChartTotal top) (firstChartTop top)) := by
  classical
  let P := Ideal.span {plane f}
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (Γ : Set K) := by
    intro γ hγ η hη heq
    exact h.distinct hγ hη (Polynomial.map_injective embed embed.injective (marked_injective heq))
  have hxg : ∀ γ ∈ Γ, MvPolynomial.aeval (x γ) (plane f) = 0 := by
    intro γ hγ
    change MvPolynomial.aeval (marked (extend (s γ))) (plane f) = 0
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hxe (γ : K) (hγ : γ ∈ Γ) (i : I) :
      MvPolynomial.aeval (x γ) (firstNodeCut w f i) = 0 ↔ (s γ).eval (node i) = w i :=
    firstNodeCut_vanishes (hreg γ hγ) (h.degree_le_70 hγ) i
  refine ⟨Finset.univ.filter (fun i => firstNodeCut w f i ∈ P), ?_, ?_⟩
  · intro i hi γ hγ
    apply (hxe γ hγ i).mp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hi).2
    rw [hq, map_mul, hxg γ hγ, zero_mul]
  · intro i hi
    have hi' : firstNodeCut w f i ∉ P := by
      intro hh
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    let hits := Γ.filter fun γ => (s γ).eval (node i) = w i
    have hh : (hits.image x).card ≤ _ :=
      capped_cut_card (by fin_cases top <;> decide : 0 < firstChartTotal top)
        (by fin_cases top <;> decide : 0 < firstChartTop top)
        (plane_ne_zero hf.ne_zero) (plane_prime hf hp)
        (plane_capped f) (firstNodeCut_capped (top := top) w f hB hJ i) hi' (hits.image x) (by
          intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hγ
          exact ⟨hxg γ hm, (hxe γ hm i).mpr hh⟩)
    rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hh

private theorem first_order_cover_2282 {top : Fin 17} {w Γ s} (h : Messages2282 w Γ s)
    {n : ℕ} (f : Fin n → Row 2) (hf : FirstFactors top f)
    (hregular : ∀ γ ∈ Γ, ∃ i, RegularAt 1 (f i) (extend (s γ))) :
    ∃ C : NodeFamily w Γ s, Γ ⊆ C.labels ∧ C.n ≤ firstWidth top ∧
      C.totalCap ≤ firstMixedBudget top := by
  classical
  let part (i : Fin n) := Γ.filter fun γ => RegularAt 1 (f i) (extend (s γ))
  let cap (i : Fin n) :=
    MvPolynomial.cappedDegreeMixedVolume (f i).totalDegree (indexDegree (f i))
      (firstChartTotal top) (firstChartTop top)
  have hsub : ∀ i, part i ⊆ Γ := fun _ => Finset.filter_subset _ _
  have hlocal : ∀ i, NodeCapacity w (part i) s (cap i) := by
    intro i
    apply first_factor_capacity_2282 (top := top) (h.mono (hsub i)) (f i)
      (hf.irreducible i) (hf.positive i)
    · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (f j).totalDegree)
        (Finset.mem_univ i)).trans hf.total
    · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (indexDegree (f j)))
        (Finset.mem_univ i)).trans hf.index
    · exact fun γ hγ => (Finset.mem_filter.mp hγ).2
  let C : NodeFamily w Γ s := ⟨n, part, cap, hsub, hlocal⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨i, hi⟩ := hregular γ hγ
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, hi⟩⟩
  · change n ≤ firstWidth top
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ i, (f i).totalDegree := Finset.sum_le_sum fun i _ =>
        (Nat.succ_le_of_lt (hf.positive i)).trans (MvPolynomial.degreeOf_le_totalDegree _ _)
      _ ≤ firstWidth top := hf.total
  · change (∑ i, cap i) ≤ firstMixedBudget top
    simp only [cap, MvPolynomial.cappedDegreeMixedVolume, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right (firstChartTop top) hf.total)
      (Nat.mul_le_mul_right (firstChartTotal top - firstChartTop top) hf.index)

end FirstOrder

/-! ### Second-order non-whole (`c1`) cover for `Messages2282` -/

private theorem exists_properComponent {top : Fin 17} {n : ℕ} {f : Fin n → Row 3}
    (T : ∀ i, LiftedChart top (f i)) {i : Fin n} {S : Polynomial Geom}
    (hS : S.natDegree ≤ physicalDegree) (hr : RegularAt 2 (f i) S) (hw : ¬ Whole (f i)) :
    ∃ P, (i, P) ∈ properComponents f ∧ jetPoint S ∈ regularLocus (f i) P := by
  have hzero : jetPoint S ∈ MvPolynomial.zeroLocus GeometricX (oldCutIdeal (f i)) := by
    apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
    apply Ideal.span_le.mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    change g ∈ RingHom.ker (MvPolynomial.aeval (jetPoint S))
    rw [RingHom.mem_ker]
    change MvPolynomial.eval (jetPoint S) g = 0
    rcases hg with rfl | rfl
    · rw [eval_genericRow_at_point, hr.1, map_zero]
    · rw [eval_genericRow_at_point, (T i).actual S hS hr |>.1, map_zero]
  have hsep : MvPolynomial.eval (jetPoint S) (genericRow (separant (f i))) ≠ 0 := by
    rw [eval_genericRow_at_point]
    exact fun h => hr.2 ((map_eq_zero_iff genericCoeff genericCoeff_injective).mp h)
  obtain ⟨P, hP, hy⟩ := MvPolynomial.exists_retainedMinimalPrime_of_mem_zeroLocus
    (oldCutIdeal (f i)) (genericRow (separant (f i))) (jetPoint S) hzero hsep
  exact ⟨P, mem_properComponents.mpr ⟨hw, hP⟩, ⟨hy, hsep⟩⟩

private def componentMarks {n : ℕ} (f : Fin n → Row 3)
    (Γ : Finset K) (s : K → Polynomial K) (a : CurveIndex n) : Finset K := by
  classical
  exact Γ.filter fun γ => jetPoint (extend (s γ)) ∈ regularLocus (f a.1) a.2

private theorem mem_componentMarks {n : ℕ} {f : Fin n → Row 3} {Γ : Finset K}
    {s : K → Polynomial K} {a : CurveIndex n} {γ : K} : γ ∈ componentMarks f Γ s a ↔
    γ ∈ Γ ∧ jetPoint (extend (s γ)) ∈ regularLocus (f a.1) a.2 := by
  classical
  exact Finset.mem_filter

private theorem regular_of_componentMark {n : ℕ} {f : Fin n → Row 3} {a : CurveIndex n}
    {S : Polynomial Geom} (ha : a ∈ properComponents f) (hS : jetPoint S ∈ regularLocus (f a.1) a.2) :
    RegularAt 2 (f a.1) S := by
  have hp := (Ideal.mem_retainedMinimalPrimes.mp (mem_properComponents.mp ha).2).1.le
  have hz : genericRow (f a.1) ∈ oldCutIdeal (f a.1) := Ideal.subset_span (by simp)
  have he : MvPolynomial.eval (jetPoint S) (genericRow (f a.1)) = 0 :=
    hS.1 _ (hp hz)
  have hsep := hS.2
  rw [eval_genericRow_at_point] at he hsep
  refine ⟨?_, fun h => hsep (by rw [show atJet (separant (f a.1)) S = 0 from h, map_zero])⟩
  exact (map_eq_zero_iff genericCoeff genericCoeff_injective).mp he

private theorem mixedComponent_card_2282 {top : Fin 17} {w Γ s n f} (hm : Messages2282 w Γ s)
    {T : ∀ i, LiftedChart top (f i)} (M : MixedSections top (n := n) f T)
    {a : CurveIndex n} (ha : a ∈ properComponents f) (hi : ¬ SimpleInvariant (f a.1) a.2) :
    (componentMarks f Γ s a).card ≤ M.length a * M.degree a := by
  classical
  have hsub : componentMarks f Γ s a ⊆ Γ := fun _ hg => (mem_componentMarks.mp hg).1
  have hdeg (γ : K) (hγ : γ ∈ Γ) : (extend (s γ)).natDegree ≤ physicalDegree := by
    simpa only [Polynomial.natDegree_map] using hm.degree_le_70 hγ
  by_cases hlen : M.length a = 1
  · have hsimp : componentLength (f a.1) a.2 = 1 := by rw [← M.length_eq a ha, hlen, Nat.cast_one]
    have hn : genericRow (oldNext (f a.1)) ∉ a.2 := fun hn => hi ⟨hsimp, hn⟩
    obtain ⟨hfinite, hcard⟩ := M.points a ha hn
    let pt := fun γ => jetPoint (n := 3) (extend (s γ))
    have hpts : ↑((componentMarks f Γ s a).image pt) ⊆ nextCutLocus (f a.1) a.2 := by
      intro y hy
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hmem, hy⟩ := mem_componentMarks.mp hγ
      have hreg := regular_of_componentMark ha hy
      exact ⟨hy, by rw [eval_genericRow_at_point, ((T a.1).actual _ (hdeg γ hmem) hreg).2.1, map_zero]⟩
    have hle := (Set.ncard_le_ncard hpts hfinite).trans hcard
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn ((jetPoint_injOn s Γ hm.distinct).mono hsub)] at hle
    simpa [hlen] using hle
  · have htwo : 2 ≤ M.length a := by have := M.length_pos a ha; omega
    obtain ⟨Q, hprime, hdim, hd, hdegree, hrec⟩ := M.curves a ha htwo
    have hm' := hm.mono hsub
    have hcap := nodeCapacity_of_coefficient_curve_2282 hm' Q hprime hdim hdegree (by
      intro γ hγ
      obtain ⟨hmem, hy⟩ := mem_componentMarks.mp hγ
      have hreg := regular_of_componentMark ha hy
      rw [← ((T a.1).actual _ (hdeg γ hmem) hreg).2.2]
      exact hrec _ hy)
    exact (curveCount_le_twice_degree_2282 hm' hd hcap).trans (Nat.mul_le_mul_right _ htwo)

private def coefficientFamily_2282 {w Γ s} (hm : Messages2282 w Γ s)
    (C : Finset CoefficientIdeal) (d : CoefficientIdeal → ℕ)
    (hcut : ∀ Q ∈ C, Q.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      MvPolynomial.affineDegree Q ≤ (d Q : ℚ)) : NodeFamily w Γ s := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let part : Fin C.card → Finset K := fun i => Γ.filter fun γ =>
    coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX (e i).val
  have hs : ∀ i, part i ⊆ Γ := fun _ => Finset.filter_subset _ _
  refine ⟨C.card, part, fun i => d (e i).val, hs, ?_⟩
  intro i
  obtain ⟨hp, hdim, hd⟩ := hcut (e i).val (e i).property
  exact nodeCapacity_of_coefficient_curve_2282 (hm.mono (hs i)) (e i).val hp hdim hd
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)

private theorem coefficientFamily_2282_total {w Γ s} (hm : Messages2282 w Γ s)
    (C : Finset CoefficientIdeal) (d : CoefficientIdeal → ℕ) (hcut) :
    (coefficientFamily_2282 hm C d hcut).totalCap = ∑ Q ∈ C, d Q := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  change (∑ i : Fin C.card, d (e i).val) = ∑ Q ∈ C, d Q
  rw [Equiv.sum_comp e (fun P : C => d P.val), Finset.sum_coe_sort]

private theorem mem_coefficientFamily_2282 {w Γ s} (hm : Messages2282 w Γ s)
    (C : Finset CoefficientIdeal) (d : CoefficientIdeal → ℕ) (hcut) {γ : K} (hγ : γ ∈ Γ)
    {Q : CoefficientIdeal} (hQ : Q ∈ C)
    (hy : coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX Q) :
    γ ∈ (coefficientFamily_2282 hm C d hcut).labels := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  rw [NodeFamily.labels]
  let i := e.symm ⟨Q, hQ⟩
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, ?_⟩⟩
  change coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX (e i).val
  simpa [i] using hy

private def emptyFamily (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : NodeFamily w Γ s where
  n := 0
  part := Fin.elim0
  cap := Fin.elim0
  sub i := Fin.elim0 i
  localCapacity i := Fin.elim0 i

private theorem proper_cover_2282 {top : Fin 17} {w Γ s} (hm : Messages2282 w Γ s)
    (n : ℕ) (f : Fin n → Row 3) (hf : SecondFactors top f)
    (marks : ∀ γ ∈ Γ, ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ ¬ Whole (f i)) :
    Nonempty (ProperCover top w Γ s) := by
  classical
  have h1 : Height2307LeadingLeading_1.c1 top :=
    Height2307LeadingLeading_1_1.of_children Height2307LeadingLeading_1_1_1.proof
      Height2307LeadingLeading_1_1_2.proof Height2307LeadingLeading_1_1_3.proof
  have h2 : Height2307LeadingLeading_1.c2 top := Height2307LeadingLeading_1_2.proof
  have h3 : Height2307LeadingLeading_1.c3 top := Height2307LeadingLeading_1_3.proof
  let T (i : Fin n) := Classical.choice (lifted_chart n f hf i)
  obtain ⟨M⟩ := h1 n f hf T
  let direct := (properComponents f).filter fun a => ¬ SimpleInvariant (f a.1) a.2
  let isolated := direct.biUnion (componentMarks f Γ s)
  have hmixed : isolated.card ≤ mixedBudget top := by
    calc
      _ ≤ ∑ a ∈ direct, (componentMarks f Γ s a).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ direct, M.length a * M.degree a := Finset.sum_le_sum fun a ha =>
        mixedComponent_card_2282 hm M (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      _ ≤ ∑ a ∈ properComponents f, M.length a * M.degree a :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ _ := M.total
  let stable := (properComponents f).filter fun a => SimpleInvariant (f a.1) a.2
  have heach (a : stable) := h2 n f hf a.val (Finset.mem_filter.mp a.property).1
    (Finset.mem_filter.mp a.property).2
  choose Q hQ hrec using heach
  let C := stable.attach.image Q
  have hfresh : ∀ P ∈ C, ∃ i, ¬ Whole (f i) ∧ ActualSolutionCurve (f i) P := by
    intro P hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    have ha := (Finset.mem_filter.mp a.property).1
    exact ⟨a.val.1, (mem_properComponents.mp ha).1, hQ a⟩
  obtain ⟨d, hd, hsum⟩ := h3 n f hf (fun i => ordinary_bound (f i)) C hfresh
  have hcut (P : CoefficientIdeal) (hp : P ∈ C) : P.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1 ∧
      MvPolynomial.affineDegree P ≤ (d P : ℚ) := by
    obtain ⟨i, _, h⟩ := hfresh P hp
    exact ⟨h.prime, h.dimension.le, (hd P hp).2⟩
  let F := coefficientFamily_2282 hm C d hcut
  have hFnum : F.n ≤ invariantBudget top := by
    calc
      F.n = ∑ P ∈ C, 1 := Finset.card_eq_sum_ones C
      _ ≤ ∑ P ∈ C, d P := Finset.sum_le_sum fun P hp => (hd P hp).1
      _ ≤ _ := hsum
  refine ⟨⟨isolated, emptyFamily w Γ s, F, ?_, ?_, ?_, ?_⟩⟩
  · intro γ hγ
    obtain ⟨i, hi, hw⟩ := marks γ hγ
    have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
      simpa only [Polynomial.natDegree_map] using hm.degree_le_70 hγ
    obtain ⟨P, hp, hy⟩ := exists_properComponent T hdeg hi hw
    by_cases hs : SimpleInvariant (f i) P
    · let a : stable := ⟨(i, P), Finset.mem_filter.mpr ⟨hp, hs⟩⟩
      have hQC : Q a ∈ C := Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_union_right _ (mem_coefficientFamily_2282 hm C d hcut hγ hQC
        (hrec a _ hdeg hy))
    · have hγiso : γ ∈ isolated := Finset.mem_biUnion.mpr
        ⟨(i, P), Finset.mem_filter.mpr ⟨hp, hs⟩, mem_componentMarks.mpr ⟨hγ, hy⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hγiso)
  · have hz : (emptyFamily w Γ s).totalCap = 0 := by
      change (∑ i : Fin 0, (Fin.elim0 i : ℕ)) = 0
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simpa [hz] using hmixed
  · exact (coefficientFamily_2282_total hm C d hcut).trans_le hsum
  · change 0 + F.n ≤ 2 * invariantBudget top
    omega

/-! ### Second-order whole (`c2`) cover for `Messages2282` -/

section WholeCover
open K1_13_5_5 (CoeffRing CoeffIndex coeffPoint valueCut valueCut_degree valueCut_eval
  nodeCapacity_of_sections curve_degree_nat freshRow FreshField)

private theorem coeffPoint_injOn_2282 {w Γ s} (h : Messages2282 w Γ s) :
    Set.InjOn (fun γ => coeffPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ η hη heq
  apply h.distinct hγ hη
  apply Polynomial.ext
  intro j
  by_cases hj : j < K1_13.taylorLength
  · exact embed.injective (by simpa [coeffPoint] using congrFun heq ⟨j, hj⟩)
  · change ¬ j < 133672 at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := s γ) (by
          have hdeg : (s γ).natDegree ≤ 133378 := h.degree_le_70 hγ
          omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := s η) (by
          have hdeg : (s η).natDegree ≤ 133378 := h.degree_le_70 hη
          omega)]

private theorem zeroDim_count_2282 {w Γ s} (h : Messages2282 w Γ s) (P : Ideal CoeffRing)
    (hdim : (affineHilbertPolynomial P).natDegree = 0)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ affineDegree P := by
  classical
  let A := Γ.image (fun γ => coeffPoint (extend (s γ)))
  have hA : A.card = Γ.card := card_image_of_injOn (coeffPoint_injOn_2282 h)
  have hsub : (A : Set _) ⊆ zeroLocus Geom P := by
    intro y hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy
    exact hpoints γ hγ
  obtain ⟨hfinite, hdegree⟩ :=
    finite_zeroLocus_and_ncard_le_affineDegree (K := Geom) P hdim
  have hn := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset, hA] at hn
  exact (Nat.cast_le.mpr hn).trans hdegree

private theorem section_count_2282 {w Γ s} (h : Messages2282 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (x a : K) (hmiss : ∃ γ ∈ Γ, (s γ).eval x ≠ a)
    {c : ℚ} (hc : 0 ≤ c)
    (bound : ∀ (V : Finset K), V ⊆ Γ → ∀ (Q : Ideal CoeffRing), Q.IsPrime →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      (∀ γ ∈ V, coeffPoint (extend (s γ)) ∈ zeroLocus Geom Q) →
      (V.card : ℚ) ≤ c * affineDegree Q) :
    ((Γ.filter fun γ => (s γ).eval x = a).card : ℚ) ≤ c * affineDegree P := by
  classical
  let _ := hP
  let cut := valueCut x a
  let Ps := (P ⊔ Ideal.span {cut}).minimalPrimesFinset
  let U := Γ.filter fun γ => (s γ).eval x = a
  let part (Q : Ideal CoeffRing) := U.filter fun γ => coeffPoint (extend (s γ)) ∈ zeroLocus Geom Q
  have hdegree (γ : K) (hγ : γ ∈ Γ) : (s γ).natDegree ≤ 133671 :=
    (h.degree_le_70 hγ).trans (by decide : 133378 ≤ 133671)
  have hproper : cut ∉ P := by
    obtain ⟨γ, hγ, hv⟩ := hmiss
    intro hm
    exact hv ((valueCut_eval (hdegree γ hγ) x a).mp (hpoints γ hγ _ hm))
  have hcover : U ⊆ Ps.biUnion part := by
    intro γ hγ
    obtain ⟨hγΓ, hv⟩ := mem_filter.mp hγ
    have hp : coeffPoint (extend (s γ)) ∈ zeroLocus Geom (P ⊔ Ideal.span {cut}) :=
      mem_zeroLocus_sup_span_singleton_iff.mpr
        ⟨hpoints γ hγΓ, (valueCut_eval (hdegree γ hγΓ) x a).mpr hv⟩
    obtain ⟨Q, hQ, hγQ⟩ := exists_retainedMinimalPrime_of_mem_zeroLocus _ 1 _ hp (by simp)
    exact mem_biUnion.mpr ⟨Q, Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,
      mem_filter.mpr ⟨hγ, hγQ⟩⟩
  have hsum : U.card ≤ ∑ Q ∈ Ps, (part Q).card :=
    (card_le_card hcover).trans card_biUnion_le
  have hdeg : (∑ Q ∈ Ps, affineDegree Q) ≤ affineDegree P := by
    simpa only [Ps, Nat.cast_one, one_mul] using
      principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
  change (U.card : ℚ) ≤ c * affineDegree P
  calc
    _ ≤ ∑ Q ∈ Ps, ((part Q).card : ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ Q ∈ Ps, c * affineDegree Q := by
      apply sum_le_sum
      intro Q hQ
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      exact bound _ ((filter_subset _ _).trans (filter_subset _ _)) Q hmin.isPrime
        (principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin)
        (fun _ hγ => (mem_filter.mp hγ).2)
    _ ≤ c * affineDegree P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hdeg hc

private theorem curve_count_2282 {w Γ s} (h : Messages2282 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 1)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ 2 * affineDegree P := by
  classical
  obtain ⟨δ, hδ, hdeg⟩ := curve_degree_nat P hP hdim
  have hcap : NodeCapacity w Γ s δ := by
    apply nodeCapacity_of_sections
    intro i hi
    have hcount := section_count_2282 h hP hpoints (node i) (w i) hi (c := 1) zero_le_one
      (fun V hV Q _ hQ hp => by
        rw [one_mul]
        exact zeroDim_count_2282 (h.mono hV) Q (by omega) hp)
    rw [one_mul, hdeg] at hcount
    exact_mod_cast hcount
  have hi : Γ.card ≤ 2 * δ := curveCount_le_twice_degree_2282 h hδ hcap
  rw [hdeg]
  exact_mod_cast hi

private theorem surface_nodeCapacity_2282 {w Γ s} {d : ℕ} (h : Messages2282 w Γ s)
    {P : Ideal CoeffRing} (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 2)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (hd : 2 * affineDegree P ≤ (d : ℚ)) :
    NodeCapacity w Γ s d := by
  classical
  apply nodeCapacity_of_sections
  intro i hi
  have hcount := section_count_2282 h hP hpoints (node i) (w i) hi (c := 2) (by norm_num)
    (fun _ hV _ hQ hdimQ hp => curve_count_2282 (h.mono hV) hQ (by omega) hp)
  exact_mod_cast hcount.trans hd

private theorem freshRow_degree_le (f : Row 3) : (freshRow f).totalDegree ≤ f.totalDegree := by
  unfold freshRow MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset (algebraMap (Polynomial Geom) FreshField) f)

private theorem whole_cover_2282 {top : Fin 17} {w Γ s} (hm : Messages2282 w Γ s)
    (n : ℕ) (f : Fin n → Row 3) (hf : SecondFactors top f)
    (hcover : ∀ γ ∈ Γ, ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)) :
    ∃ C : NodeFamily w Γ s, Γ ⊆ C.labels ∧ C.n ≤ lowerWidth top ∧
      C.totalCap ≤ 133378 * lowerWidth top := by
  classical
  let part (i : Fin n) := Γ.filter fun γ => RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)
  let cap (i : Fin n) := 133378 * (f i).totalDegree
  have hsub (i : Fin n) : part i ⊆ Γ := filter_subset _ _
  have hlocal (i : Fin n) : NodeCapacity w (part i) s (cap i) := by
    by_cases hi : Whole (f i)
    · have htop : (f i).degreeOf 2 ≤ 30 :=
        (single_le_sum (f := fun j => (f j).degreeOf 2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
          (hf.coordinate.trans (by fin_cases top <;> decide))
      obtain ⟨P, hp, hsupport, hall⟩ := Height2307LeadingLeading_2.chart_of_whole _
        (hf.irreducible i) (hf.positive i) htop (hf.weight i) hi
      obtain ⟨hdim, hdeg⟩ := Height2307LeadingLeading_2.chart_degree _ _ _ hp hsupport
      change 2 * affineDegree P ≤ (133378 : ℚ) * ((freshRow (f i)).totalDegree : ℚ) at hdeg
      apply surface_nodeCapacity_2282 (hm.mono (hsub i)) hp.prime hdim
      · intro γ hγ
        have hγΓ := hsub i hγ
        exact hall _ (Polynomial.natDegree_map_le.trans (hm.degree_le_70 hγΓ))
          (mem_filter.mp hγ).2.1
      · have hle : ((freshRow (f i)).totalDegree : ℚ) ≤ ((f i).totalDegree : ℚ) :=
          Nat.cast_le.mpr (freshRow_degree_le (f i))
        simpa only [cap, Nat.cast_mul, Nat.cast_ofNat] using
          hdeg.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    · have hempty : part i = ∅ := by simp [part, hi]
      rw [hempty]
      exact ⟨∅, by simp, by simp⟩
  let C : NodeFamily w Γ s := ⟨n, part, cap, hsub, hlocal⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨i, hi, hwhole⟩ := hcover γ hγ
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hγ, hi, hwhole⟩⟩
  · change n ≤ lowerWidth top
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, (f i).totalDegree := sum_le_sum fun i _ =>
        (hf.positive i).trans_le (degreeOf_le_totalDegree _ _)
      _ ≤ lowerWidth top := hf.total
  · change (∑ i, 133378 * (f i).totalDegree) ≤ 133378 * lowerWidth top
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ hf.total

end WholeCover

/-! ### Final lower-row count theorem for `Messages2282` -/

private theorem roots_card_le_2282 {w Γ s} (h : Messages2282 w Γ s)
    (u : Polynomial (Polynomial Geom)) (hu : u ≠ 0)
    (hr : ∀ γ ∈ Γ, u.eval (extend (s γ)) = 0) :
    Γ.card ≤ u.natDegree := by
  classical
  let a : K → Polynomial Geom := fun γ => extend (s γ)
  have hinj : Set.InjOn a (Γ : Set K) :=
    fun _ hx _ hy heq => h.distinct hx hy (Polynomial.map_injective embed embed.injective heq)
  have hb : (Γ.image a).card ≤ u.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    change b ∈ Γ.image a at hb
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    exact (Polynomial.mem_roots hu).mpr (hr γ hγ)
  rw [Finset.card_image_of_injOn hinj] at hb
  exact hb

private theorem first_count_2282 {top : Fin 17} {w Γ s} (h : Messages2282 w Γ s)
    (q : Row 2) (hq : FirstRow top q) (hr : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    scaleDen * Γ.card ≤
      82433 * (82414 * firstMixedBudget top + 46352 * (firstWidth top * firstWidth top)) := by
  classical
  obtain ⟨n, f, u, hf, hu, hd, hc⟩ := Height2307LeadingLeadingFirst.proof q hq
  let ordinary := Γ.filter fun γ => u.eval (extend (s γ)) = 0
  let regular := Γ.filter fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))
  have hr₀ : ordinary.card ≤ firstWidth top * (firstWidth top - 1) :=
    (roots_card_le_2282 (h.mono (Finset.filter_subset _ _)) u hu
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)).trans hd
  have hr₀s : scaleDen * ordinary.card ≤ 82433 * (46352 * (firstWidth top * (firstWidth top - 1))) := by
    have := scale_le_of_le hr₀
    dsimp only [scaleNum] at this
    linarith
  obtain ⟨C, hC, hn, hcap⟩ := first_order_cover_2282 (top := top)
    (h.mono (Finset.filter_subset _ _)) f hf (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hr₁ := nodeFamily_count_2282 C (h.mono (Finset.filter_subset _ _))
  have hr₁' : scaleDen * regular.card ≤ 82433 * (82414 * C.totalCap + 46352 * C.n) :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card hC)).trans hr₁
  have covers : Γ ⊆ ordinary ∪ regular := by
    intro γ hγ
    rcases hc _ (hr γ hγ) with ho | hreg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, ho⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hreg⟩)
  have htotal := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have hw : 1 ≤ firstWidth top := by fin_cases top <;> decide
  have hs : firstWidth top * (firstWidth top - 1) + firstWidth top =
      firstWidth top * firstWidth top := by
    calc
      _ = firstWidth top * (firstWidth top - 1) + firstWidth top * 1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hw]
  calc
    scaleDen * Γ.card ≤ scaleDen * (ordinary.card + regular.card) := Nat.mul_le_mul_left _ htotal
    _ = scaleDen * ordinary.card + scaleDen * regular.card := Nat.mul_add ..
    _ ≤ 82433 * (46352 * (firstWidth top * (firstWidth top - 1))) +
        82433 * (82414 * C.totalCap + 46352 * C.n) := Nat.add_le_add hr₀s hr₁'
    _ = 82433 * (82414 * C.totalCap + 46352 * (firstWidth top * (firstWidth top - 1) + C.n)) := by ring
    _ ≤ 82433 * (82414 * firstMixedBudget top +
          46352 * (firstWidth top * (firstWidth top - 1) + firstWidth top)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hcap)
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _)))
    _ = _ := by rw [hs]

private theorem proper_count_2282 {top : Fin 17} {w Γ s} (C : ProperCover top w Γ s)
    (h : Messages2282 w Γ s) :
    scaleDen * Γ.card ≤
      82433 * (46352 * mixedBudget top + (82414 + 2 * 46352) * invariantBudget top) := by
  classical
  have hiso : scaleDen * C.isolated.card ≤ 82433 * (46352 * C.isolated.card) := by
    have := scale_le_of_le (le_refl C.isolated.card)
    dsimp only [scaleNum] at this
    linarith
  have hm := nodeFamily_count_2282 C.multiple h
  have hi := nodeFamily_count_2282 C.invariant h
  have hc := (Finset.card_le_card C.cover).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hmix := C.mixed
  have hf := C.fresh
  have hn := C.components
  have h1 : scaleDen * Γ.card ≤
      scaleDen * C.isolated.card + scaleDen * C.multiple.labels.card +
        scaleDen * C.invariant.labels.card := by
    calc
      scaleDen * Γ.card ≤ scaleDen * (C.isolated.card + C.multiple.labels.card + C.invariant.labels.card) :=
        Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have h2 : 46352 * C.isolated.card + (82414 * C.multiple.totalCap + 46352 * C.multiple.n) +
      (82414 * C.invariant.totalCap + 46352 * C.invariant.n) ≤
      46352 * mixedBudget top + (82414 + 2 * 46352) * invariantBudget top := by omega
  calc
    scaleDen * Γ.card ≤ 82433 * (46352 * C.isolated.card) +
        82433 * (82414 * C.multiple.totalCap + 46352 * C.multiple.n) +
        82433 * (82414 * C.invariant.totalCap + 46352 * C.invariant.n) :=
      h1.trans (Nat.add_le_add (Nat.add_le_add hiso hm) hi)
    _ = 82433 * (46352 * C.isolated.card + (82414 * C.multiple.totalCap + 46352 * C.multiple.n) +
        (82414 * C.invariant.totalCap + 46352 * C.invariant.n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem lower_count_2282 {t : ℕ} (ht : t ≤ 16) {w Γ s} (h : Messages2282 w Γ s)
    (g : Row 3) (hg : LowerRow t g) (hr : ∀ γ ∈ Γ, atJet g (extend (s γ)) = 0) :
    scaleDen * Γ.card ≤ scaleNum * lowerCap t := by
  classical
  let top : Fin 17 := ⟨t, by omega⟩
  obtain ⟨n, f, q, hf, hq, hc⟩ := factor_cover (top := top) g hg
  let first := Γ.filter fun γ => atJet q (extend (s γ)) = 0
  let proper := Γ.filter fun γ => ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ ¬ Whole (f i)
  let whole := Γ.filter fun γ => ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)
  have hfirst := first_count_2282 (top := top) (h.mono (Finset.filter_subset _ _)) q hq
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hpmsg : Messages2282 w proper s := h.mono (Finset.filter_subset _ _)
  obtain ⟨P⟩ := proper_cover_2282 (top := top) hpmsg n f hf (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hproper := proper_count_2282 P hpmsg
  have hwmsg : Messages2282 w whole s := h.mono (Finset.filter_subset _ _)
  obtain ⟨W, hW, hn, hcap⟩ := whole_cover_2282 (top := top) hwmsg n f hf
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hwhole : scaleDen * whole.card ≤ 82433 * (82414 * W.totalCap + 46352 * W.n) :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card hW)).trans (nodeFamily_count_2282 W hwmsg)
  have hwhole' : scaleDen * whole.card ≤
      82433 * (82414 * (133378 * lowerWidth top) + 46352 * lowerWidth top) :=
    hwhole.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hcap)
      (Nat.mul_le_mul_left _ hn)))
  have covers : Γ ⊆ first ∪ proper ∪ whole := by
    intro γ hγ
    rcases hc _ (hr γ hγ) with hlow | ⟨i, hreg⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hlow⟩))
    by_cases hw : Whole (f i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, i, hreg, hw⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hγ, i, hreg, hw⟩))
  have htotal := (Finset.card_le_card covers).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hnumeric_all : ∀ k : Fin 17,
      82414 * firstMixedBudget k + 46352 * (firstWidth k * firstWidth k) +
        (46352 * mixedBudget k + (82414 + 2 * 46352) * invariantBudget k) +
        (82414 * (133378 * lowerWidth k) + 46352 * lowerWidth k) ≤
      46352 * lowerCap k.val := by
    decide
  have hnum := hnumeric_all top
  have hcomb : scaleDen * Γ.card ≤
      82433 * (82414 * firstMixedBudget top + 46352 * (firstWidth top * firstWidth top) +
        (46352 * mixedBudget top + (82414 + 2 * 46352) * invariantBudget top) +
        (82414 * (133378 * lowerWidth top) + 46352 * lowerWidth top)) := by
    calc
      scaleDen * Γ.card ≤ scaleDen * (first.card + proper.card + whole.card) :=
        Nat.mul_le_mul_left _ htotal
      _ = scaleDen * first.card + scaleDen * proper.card + scaleDen * whole.card := by ring
      _ ≤ 82433 * (82414 * firstMixedBudget top + 46352 * (firstWidth top * firstWidth top)) +
          82433 * (46352 * mixedBudget top + (82414 + 2 * 46352) * invariantBudget top) +
          82433 * (82414 * (133378 * lowerWidth top) + 46352 * lowerWidth top) :=
        Nat.add_le_add (Nat.add_le_add hfirst hproper) hwhole'
      _ = _ := by ring
  exact scale_of_mul_46352 hcomb (lowerCap t) hnum

end
end Koala6972.Low2282Lower
