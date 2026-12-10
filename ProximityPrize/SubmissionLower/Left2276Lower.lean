import ProximityPrize.SubmissionLower.Left2276Base
import ProximityPrize.SubmissionLower.E6970ReceiptBase

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

/-!
# LeftBank 2256-2276 Leading Lower-Row Bound (`⟨146, 61, 16⟩`, `anchorCutoff = 19,590,905`)

Adapts `Height2307LeadingLeading` to the `⟨146, 61, 16⟩` anchor box (`lowerWidth2276 top = 146 - top`,
`lowerIndex2276 top = 61 - 3 * top`, `lowerTop2276 top = (61 - 3 * top) / 2`,
`anchorCutoff2276 = 19,590,905`) and exact unscaled `Messages2276` (`GAP = 46,344`, `ERR = 82,453`).
Proves `lower_count_2276 : Γ.card ≤ lowerCap2276 t` for all `t ≤ 16`.
-/

namespace Koala6974.Left2276Lower

noncomputable section

open Finset MvPolynomial UniqueFactorizationMonoid
open scoped Polynomial
open P3 (I K node)
open K1_13 (Geom Row Shape embed extend atJet indexDegree)
open K1_13_5 (RegularAt NodeCapacity NodeFamily separant)
open K1_13_5_4 (GeometricX GeoRow genericRow genericCoeff genericCoeff_injective
  jetPoint regularLocus eval_genericRow_at_point jetPoint_injOn InLiftedBox RepresentsOnGraph
  graph liftRow graphIdeal graphPoint extendedAtJet)
open K1_13_5_4_2 (JetPoint ExponentSpace boxExponents graphLocus graphCurve capBody mixedVolume4
  fourCutIdeal pointIdeal pointLength downBody localLength_lt_top eval_represents_iff
  graphPoint_injective eval_liftRow_graphPoint eval_graph_graphPoint lift_generic_ne_zero
  ratio_image_degree box_mono)
open Low6969Prices (TrueWeightLE taylorLength physicalDegree)
open Height2307LeadingLeading (Whole)
open Height2307LeadingLeading_1 (Coefficients CoefficientIdeal CurveIndex coefficientPoint
  coefficientPolynomial oldCut oldNext oldCutIdeal properComponents mem_properComponents
  componentLength SimpleInvariant nextCutLocus reconstruct ActualSolutionCurve ordinary_bound)
open Height2307LeadingLeading_1_1 (factorCurves mem_factorCurves properComponents_eq
  sum_properComponents componentLength_of_retained componentLength_toNat componentLength_toNat_pos)
open Koala6974.Left2276Base (Messages2276 LowerRow2276 lowerWidth2276 lowerIndex2276 lowerTop2276
  anchorCutoff2276 gap2276 err2276 nodeCapacity_count_2276)
open scoped BigOperators Polynomial

/-! ### Exact `⟨146, 61, 16⟩` Lower-Row Parameters and Capacities -/

def lowerCap2276 : ℕ → ℕ
  | 0 => 34198259507359876
  | 1 => 31038703719239066
  | 2 => 28018497254789905
  | 3 => 25140487538304716
  | 4 => 22406205692721639
  | 5 => 19818363257623311
  | 6 => 17378619802823804
  | 7 => 15089564731228338
  | 8 => 12952972106469961
  | 9 => 10971323352858117
  | 10 => 9146492664738502
  | 11 => 7480868055955801
  | 12 => 5976409078412656
  | 13 => 4635425313669379
  | 14 => 3459946487980482
  | 15 => 2452219138851672
  | 16 => 1614327573634874
  | _ => 0

abbrev lowBox2276 : Shape := ⟨146, 61, 30⟩

abbrev graphBox2276 (top : Fin 17) : Shape :=
  ⟨lowerWidth2276 top, lowerIndex2276 top + 1, (lowerIndex2276 top + 1) / 2⟩

def liftedBox2276 (top : Fin 17) (L : ℕ) : Shape :=
  let j := 3 + (L - 4) * (lowerIndex2276 top - 1)
  ⟨1 + (L - 4) * lowerWidth2276 top, j, min (1 + (L - 4) * (lowerTop2276 top + 2)) (j / 2)⟩

def firstWidth2276 (top : Fin 17) : ℕ :=
  max (lowerWidth2276 top) ((2 * lowerTop2276 top - 1) * lowerWidth2276 top - lowerTop2276 top ^ 2)

def firstIndex2276 (top : Fin 17) : ℕ :=
  max (lowerIndex2276 top) ((2 * lowerTop2276 top - 1) * lowerIndex2276 top - 2 * lowerTop2276 top ^ 2)

def mixedCoefficients2276 (top : Fin 17) : ℕ × ℕ × ℕ :=
  ![(98197926088375, 325404998434566, 61620402),
    (88725031064630, 311088931291475, 4144997708981),
    (79732451826121, 300517536860304, 62153912),
    (71220188106092, 285383154206655, 4180577090747),
    (63188240171299, 274029023113182, 62687422),
    (55636607754986, 258076324948975, 4216156472513),
    (48565291123909, 245939457193200, 63220932),
    (41974290011312, 229168443518435, 4251735854279),
    (35863604683951, 216248839100358, 63754442),
    (30233234875070, 198659509915035, 4287315236045),
    (25083180851425, 184957168834656, 64287952),
    (20413442346260, 166549524138775, 4322894617811),
    (16224019626331, 152064446396094, 64821462),
    (12514912424882, 132838486189655, 4358473999577),
    (9286121008669, 117570671784672, 65354972),
    (6537645110936, 97526396067675, 4394053381343),
    (4269484998439, 81475845000390, 65888482)] top

def mixedBudget2276 (top : Fin 17) : ℕ :=
  let (b, j, r) := mixedCoefficients2276 top
  b * lowerWidth2276 top + j * lowerIndex2276 top + r * lowerTop2276 top

def invariantBudget2276 (top : Fin 17) : ℕ :=
  lowerWidth2276 top * (1 + (2 * (taylorLength + 1) - 7) * (lowerWidth2276 top - 1))

abbrev firstExponent2276 : ℕ := 2 * taylorLength - 5
abbrev firstChartTotal2276 (top : Fin 17) : ℕ := 1 + firstExponent2276 * (firstWidth2276 top - 1)
abbrev firstChartTop2276 (top : Fin 17) : ℕ :=
  min (firstChartTotal2276 top) (firstExponent2276 * (firstIndex2276 top - 1) + taylorLength - 1)

def firstMixedBudget2276 (top : Fin 17) : ℕ :=
  firstWidth2276 top * firstChartTop2276 top +
    firstIndex2276 top * (firstChartTotal2276 top - firstChartTop2276 top)

private structure FirstRow2276 (top : Fin 17) (q : Row 2) : Prop where
  ne_zero : q ≠ 0
  total : q.totalDegree ≤ firstWidth2276 top
  index : indexDegree q ≤ firstIndex2276 top

private structure FirstFactors2276 (top : Fin 17) {n : ℕ} (f : Fin n → Row 2) : Prop where
  irreducible : ∀ i, Irreducible (f i)
  positive : ∀ i, 0 < (f i).degreeOf 1
  total : (∑ i, (f i).totalDegree) ≤ firstWidth2276 top
  index : (∑ i, indexDegree (f i)) ≤ firstIndex2276 top

private structure SecondFactors2276 (top : Fin 17) {n : ℕ} (f : Fin n → Row 3) : Prop where
  irreducible : ∀ i, Irreducible (f i)
  positive : ∀ i, 0 < (f i).degreeOf 2
  weight : ∀ i, TrueWeightLE (f i) anchorCutoff2276
  total : (∑ i, (f i).totalDegree) ≤ lowerWidth2276 top
  index : (∑ i, indexDegree (f i)) ≤ lowerIndex2276 top
  coordinate : (∑ i, (f i).degreeOf 2) ≤ lowerTop2276 top

private structure ProperCover2276 (top : Fin 17) (w : I → K) (Γ : Finset K)
    (s : K → Polynomial K) where
  isolated : Finset K
  multiple : NodeFamily w Γ s
  invariant : NodeFamily w Γ s
  cover : Γ ⊆ isolated ∪ multiple.labels ∪ invariant.labels
  mixed : isolated.card + 2 * multiple.totalCap ≤ mixedBudget2276 top
  fresh : invariant.totalCap ≤ invariantBudget2276 top
  components : multiple.n + invariant.n ≤ 2 * invariantBudget2276 top

private structure LiftedChart2276 (top : Fin 17) (f : Row 3) where
  cut : GeoRow 4
  next : GeoRow 4
  numerator : Fin taylorLength → GeoRow 4
  graph_box : InLiftedBox (graph f) (graphBox2276 top) 1
  cut_box : InLiftedBox cut (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1)
  next_box : InLiftedBox next (liftedBox2276 top (taylorLength + 2)) taylorLength
  coefficient_box : ∀ i, InLiftedBox (numerator i) (liftedBox2276 top taylorLength) (taylorLength - 2)
  cut_represents : RepresentsOnGraph f (oldCut f) cut
  next_represents : RepresentsOnGraph f (oldNext f) next
  actual : ∀ S : Polynomial Geom, S.natDegree ≤ physicalDegree → RegularAt 2 f S →
    atJet (oldCut f) S = 0 ∧ atJet (oldNext f) S = 0 ∧
      reconstruct f numerator (jetPoint S) = coefficientPoint S

private structure MixedSections2276 (top : Fin 17) {n : ℕ} (f : Fin n → Row 3)
    (T : ∀ i, LiftedChart2276 top (f i)) where
  length : CurveIndex n → ℕ
  degree : CurveIndex n → ℕ
  length_eq : ∀ a ∈ properComponents f, (length a : ℕ∞) = componentLength (f a.1) a.2
  length_pos : ∀ a ∈ properComponents f, 0 < length a
  total : (∑ a ∈ properComponents f, length a * degree a) ≤ mixedBudget2276 top
  points : ∀ a ∈ properComponents f, genericRow (oldNext (f a.1)) ∉ a.2 →
    (nextCutLocus (f a.1) a.2).Finite ∧ (nextCutLocus (f a.1) a.2).ncard ≤ degree a
  curves : ∀ a ∈ properComponents f, 2 ≤ length a →
    ∃ Q : CoefficientIdeal, Q.IsPrime ∧ (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      0 < degree a ∧ MvPolynomial.affineDegree Q ≤ (degree a : ℚ) ∧
      ∀ y ∈ regularLocus (f a.1) a.2,
        reconstruct (f a.1) (T a.1).numerator y ∈ MvPolynomial.zeroLocus GeometricX Q

/-! ### Unscaled Node-Family and Coefficient-Curve Incidence for `Messages2276` -/

private theorem nodeFamily_count_2276 {w Γ s} (C : NodeFamily w Γ s) (h : Messages2276 w Γ s) :
    gap2276 * C.labels.card ≤ err2276 * C.totalCap + gap2276 * C.n := by
  classical
  calc
    gap2276 * C.labels.card ≤ gap2276 * ∑ i, (C.part i).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, gap2276 * (C.part i).card := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (err2276 * C.cap i + gap2276) :=
      Finset.sum_le_sum fun i _ => nodeCapacity_count_2276 (h.mono (C.sub i)) (C.localCapacity i)
    _ = err2276 * C.totalCap + gap2276 * C.n := by
      simp [NodeFamily.totalCap, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]

private theorem recover_coefficients_2276 (S : Polynomial Geom) (hS : S.natDegree ≤ physicalDegree) :
    coefficientPolynomial (coefficientPoint S) = S.map (algebraMap Geom GeometricX) := by
  unfold coefficientPolynomial coefficientPoint
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    Polynomial.monomial j (algebraMap Geom GeometricX (S.coeff j)))]
  conv_rhs => rw [Polynomial.as_sum_range' S taylorLength (Nat.lt_succ_of_le hS)]
  simp only [Polynomial.map_sum, Polynomial.map_monomial]

private theorem coefficientPoint_injOn_2276 {w Γ s} (h : Messages2276 w Γ s) :
    Set.InjOn (fun γ => coefficientPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ δ hδ heq
  apply h.distinct hγ hδ
  apply Polynomial.map_injective embed embed.injective
  apply Polynomial.map_injective (algebraMap Geom GeometricX) (algebraMap Geom GeometricX).injective
  have hdeg : ∀ η ∈ Γ, (extend (s η)).natDegree ≤ physicalDegree := by
    intro η hη
    simpa only [Polynomial.natDegree_map] using h.degree_le_70 hη
  rw [← recover_coefficients_2276 _ (hdeg _ hγ), ← recover_coefficients_2276 _ (hdeg _ hδ)]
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

private theorem eval_nodeCut1_iff {w Γ s} (h : Messages2276 w Γ s) {γ : K} (hγ : γ ∈ Γ) (i : I) :
    MvPolynomial.eval (coefficientPoint (extend (s γ))) (nodeCut1 w i) = 0 ↔
      (s γ).eval (node i) = w i := by
  have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
    simpa only [Polynomial.natDegree_map] using h.degree_le_70 hγ
  rw [nodeCut1, eval_valueCut1, recover_coefficients_2276 _ hdeg, sub_eq_zero]
  unfold constantEmbed
  simp only [RingHom.comp_apply, Polynomial.eval_map_apply]
  exact (algebraMap Geom GeometricX).injective.eq_iff.trans embed.injective.eq_iff

private theorem nodeCapacity_of_coefficient_curve_2276 {w Γ s} {d : ℕ} (h : Messages2276 w Γ s)
    (Q : CoefficientIdeal) (hp : Q.IsPrime)
    (hdim : (MvPolynomial.affineHilbertPolynomial Q).natDegree ≤ 1)
    (hdegree : MvPolynomial.affineDegree Q ≤ (d : ℚ))
    (hcurve : ∀ γ ∈ Γ, coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX Q) :
    NodeCapacity w Γ s d := by
  classical
  let A := fun γ => coefficientPoint (extend (s γ))
  have hinj : Set.InjOn A (Γ : Set K) := coefficientPoint_injOn_2276 h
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

private theorem curveCount_le_twice_degree_2276 {w Γ s} {d : ℕ} (h : Messages2276 w Γ s)
    (hd : 0 < d) (hc : NodeCapacity w Γ s d) : Γ.card ≤ 2 * d := by
  have hcount := nodeCapacity_count_2276 h hc
  dsimp only [gap2276, err2276] at hcount
  omega

/-! ### Factor Cover (`g : Row 3`) and First-Order Elimination (`q : Row 2`) -/

section FactorAndFirst2276
open K1_13_5_1
open K1_13_1 (coeff_flatten)

private theorem trueWeight_iff_2276 {n D : ℕ} (P : Row n) :
    TrueWeightLE P D ↔
      ((MvPolynomial.optionEquivRight Geom (Fin n)).symm P).weightedTotalDegree
        (fun v => v.elim 1 (fun i => physicalDegree - i.val)) ≤ D := by
  classical
  rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
  constructor
  · intro h u hu
    have hc : (P.coeff u.some).coeff (u none) ≠ 0 := by
      rw [← coeff_flatten, Finsupp.optionElim_some]
      exact MvPolynomial.mem_support_iff.mp hu
    have hm : u.some ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (fun hz => hc (by simp [hz]))
    have hi := Polynomial.le_natDegree_of_ne_zero hc
    rw [← Finsupp.optionElim_some u, Finsupp.weight_optionElim, one_mul]
    apply (Nat.add_le_add_right hi _).trans
    simpa only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm] using h _ hm
  · intro h m hm
    let d := (P.coeff m).natDegree
    have hc : (P.coeff m).coeff d ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hm)
    have hu : m.optionElim d ∈ ((MvPolynomial.optionEquivRight Geom (Fin n)).symm P).support :=
      MvPolynomial.mem_support_iff.mpr (by rwa [coeff_flatten])
    have hb := h _ hu
    rw [Finsupp.weight_optionElim, one_mul] at hb
    simpa only [Finsupp.weight_apply, smul_eq_mul, Nat.mul_comm] using hb

private theorem increase_budget_2276 {a b c C t d : ℕ} (hc : 0 < c) (hC : c ≤ C)
    (ht : a * t ≤ 2 * b) (hd : d + a * c ^ 2 ≤ (2 * c - 1) * b) :
    d + a * c ^ 2 + a * ((C - c) * t) ≤ (2 * C - 1) * b := by
  have hincr := Nat.mul_le_mul_left (C - c) ht
  have he : 2 * C - 1 = (2 * c - 1) + 2 * (C - c) := by omega
  rw [he, Nat.add_mul]
  rw [show a * ((C - c) * t) = (C - c) * (a * t) by ring,
    show 2 * (C - c) * b = (C - c) * (2 * b) by ring]
  exact Nat.add_le_add hd hincr

private theorem aggregate_contracted_2276 {ι : Type*} (T : Finset ι) (b c d : ι → ℕ) (B a r : ℕ)
    (hb : ∑ i ∈ T, b i ≤ B) (hc : ∑ i ∈ T, c i ≤ r) (hB : a * r ≤ B)
    (hbase : ∀ i ∈ T, a * c i ≤ b i)
    (hzero : ∀ i ∈ T, c i = 0 → d i ≤ b i)
    (hpos : ∀ i ∈ T, 0 < c i → d i + a * (c i) ^ 2 ≤ (2 * c i - 1) * b i) :
    ∑ i ∈ T, d i ≤ max B ((2 * r - 1) * B - a * r ^ 2) := by
  let C := ∑ i ∈ T, c i
  have hci (i : ι) (hi : i ∈ T) : c i ≤ C := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) hi
  by_cases hC : C = 0
  · have h := (Finset.sum_le_sum fun i hi => hzero i hi (by have := hci i hi; omega)).trans hb
    exact h.trans (le_max_left _ _)
  have hCpos := Nat.pos_of_ne_zero hC
  have hterm (i : ι) (hi : i ∈ T) : d i + a * (C * c i) ≤ (2 * C - 1) * b i := by
    by_cases hi₀ : c i = 0
    · rw [hi₀, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
      exact (hzero i hi hi₀).trans (by
        simpa using Nat.mul_le_mul_right (b i) (show 1 ≤ 2 * C - 1 by omega))
    · have h := increase_budget_2276 (Nat.pos_of_ne_zero hi₀) (hci i hi)
        ((hbase i hi).trans (by omega : b i ≤ 2 * b i)) (hpos i hi (Nat.pos_of_ne_zero hi₀))
      have he : C = c i + (C - c i) := by have := hci i hi; omega
      have hweight : a * (C * c i) = a * (c i) ^ 2 + a * ((C - c i) * c i) := by
        calc
          _ = a * ((c i + (C - c i)) * c i) := congrArg (fun n => a * (n * c i)) he
          _ = _ := by ring
      rw [hweight, ← Nat.add_assoc]
      exact h
  have hs : (∑ i ∈ T, (d i + a * (C * c i))) ≤ (2 * C - 1) * B :=
    (Finset.sum_le_sum hterm).trans (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hb)
  have hjoint : (∑ i ∈ T, d i) + a * C ^ 2 ≤ (2 * C - 1) * B := by
    simp only [Finset.sum_add_distrib, ← Nat.mul_assoc, ← Finset.mul_sum] at hs
    change (∑ i ∈ T, d i) + (a * C) * C ≤ _ at hs
    rwa [Nat.mul_assoc, ← pow_two] at hs
  have ha : a * (r + C) ≤ 2 * B := by
    calc
      _ ≤ a * (r + r) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hc r)
      _ = 2 * (a * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 hB
  have hfinal := increase_budget_2276 hCpos hc ha hjoint
  have he : r = C + (r - C) := by omega
  have hsq : a * C ^ 2 + a * ((r - C) * (r + C)) = a * r ^ 2 := by
    calc
      _ = a * C ^ 2 + a * ((r - C) * ((C + (r - C)) + C)) :=
        congrArg (fun n => a * C ^ 2 + a * ((r - C) * (n + C))) he
      _ = a * (C + (r - C)) ^ 2 := by ring
      _ = _ := by rw [← he]
  exact (Nat.le_sub_of_add_le (by simpa only [Nat.add_assoc, hsq] using hfinal)).trans (le_max_right _ _)

private theorem factor_cover_2276 {top : Fin 17} (g : Row 3) (hg : LowerRow2276 top g) :
    ∃ (n : ℕ) (f : Fin n → Row 3) (q : Row 2), SecondFactors2276 top f ∧ FirstRow2276 top q ∧
      ∀ S : Polynomial Geom, atJet g S = 0 →
        atJet q S = 0 ∨ ∃ i, RegularAt 2 (f i) S := by
  classical
  obtain ⟨hg₀, hgt₀, hgi₀, hgw⟩ := hg
  let _ : StrongNormalizationMonoid (Row 3) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let A := normalizedFactors g
  let T := A.toFinset
  let c (f : Row 3) := (view f).natDegree
  let P := T.filter fun f => 0 < c f
  let n := Fintype.card ↥P
  let e : Fin n ≃ ↥P := (Fintype.equivFin ↥P).symm
  let f : Fin n → Row 3 := fun i => (e i).val
  let q : Row 2 := ∏ a ∈ T, elimination a
  have hmem (a : Row 3) (ha : a ∈ T) : a ∈ A := Multiset.mem_toFinset.mp ha
  have hirr (a : Row 3) (ha : a ∈ T) : Irreducible a :=
    irreducible_of_normalized_factor a (hmem a ha)
  have hf (i : Fin n) : f i ∈ T ∧ 0 < c (f i) := Finset.mem_filter.mp (e i).property
  have hdvd : (∏ a ∈ T, a) ∣ g :=
    (Multiset.toFinset_prod_dvd_prod A).trans (prod_normalizedFactors hg₀).dvd
  have hsum (w : Fin 3 → ℕ) :
      (∑ a ∈ T, a.weightedTotalDegree w) ≤ g.weightedTotalDegree w :=
    sum_weightedTotalDegree_le_of_prod_dvd w T id hg₀ hdvd
  have htop (a : Row 3) : c a = a.degreeOf 2 := view_degree a
  have hc : ∑ a ∈ T, c a ≤ lowerTop2276 top := by
    have hbound : g.weightedTotalDegree (fun i => i.val) ≤ lowerIndex2276 top :=
      (K1_13_1.indexDegree_eq g) ▸ hgi₀
    have h : 2 * (∑ a ∈ T, c a) ≤ lowerIndex2276 top := calc
      _ = ∑ a ∈ T, (2 * c a) := Finset.mul_sum T c 2
      _ ≤ ∑ a ∈ T, a.weightedTotalDegree (fun i => i.val) := by
        apply Finset.sum_le_sum
        intro a _
        exact (Nat.le_add_left _ _).trans (view_coeff_weight (fun i => i.val) a (c a) le_rfl)
      _ ≤ _ := (hsum _).trans hbound
    unfold lowerTop2276
    omega
  have hr : lowerTop2276 top < K1.p := by fin_cases top <;> decide
  have he₀ (a : Row 3) (ha : a ∈ T) : elimination a ≠ 0 := by
    have hca := (Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) ha).trans hc
    exact elimination_ne_zero (hirr a ha) (hca.trans_lt hr)
  have hq (w : Fin 3 → ℕ) (B : ℕ) (hb : g.weightedTotalDegree w ≤ B)
      (hB : w 2 * lowerTop2276 top ≤ B) :
      q.weightedTotalDegree (fun i => w i.castSucc) ≤
        max B ((2 * lowerTop2276 top - 1) * B - w 2 * lowerTop2276 top ^ 2) := by
    let v : Fin 2 → ℕ := fun i => w i.castSucc
    rw [show q = ∏ a ∈ T, elimination a from rfl, weightedTotalDegree_prod v T _ he₀]
    apply aggregate_contracted_2276 T (fun a => a.weightedTotalDegree w) c
      (fun a => (elimination a).weightedTotalDegree v) B (w 2) (lowerTop2276 top)
      ((hsum w).trans hb) hc hB
    · intro a _
      exact (Nat.le_add_left _ _).trans (view_coeff_weight w a (c a) le_rfl)
    · intro a _ ha
      exact elimination_weight_zero w a ha
    · intro a _ ha
      exact elimination_weight_positive w a ha
  have hqtotal : q.totalDegree ≤ firstWidth2276 top := by
    have hb : g.totalDegree ≤ lowerWidth2276 top := hgt₀
    have h := hq (1 : Fin 3 → ℕ) (lowerWidth2276 top)
      (by simpa only [weightedTotalDegree_one] using hb)
      (by fin_cases top <;> decide)
    have hv : (fun i : Fin 2 => (1 : Fin 3 → ℕ) i.castSucc) = (1 : Fin 2 → ℕ) := by
      funext i; simp
    rw [hv, weightedTotalDegree_one, Pi.one_apply, one_mul] at h
    exact h
  have hqindex : indexDegree q ≤ firstIndex2276 top := by
    rw [K1_13_1.indexDegree_eq] at hgi₀ ⊢
    have hbudget : (2 : ℕ) * lowerTop2276 top ≤ lowerIndex2276 top := by
      unfold lowerTop2276; omega
    exact hq (fun i => i.val) (lowerIndex2276 top) hgi₀ hbudget
  have hsub (d : Row 3 → ℕ) : (∑ i, d (f i)) ≤ ∑ a ∈ T, d a := by
    calc
      _ = ∑ a : ↥P, d a.val := e.sum_comp _
      _ = ∑ a ∈ P, d a := Finset.sum_coe_sort P d
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine ⟨n, f, q, ⟨fun i => hirr _ (hf i).1, fun i => htop _ ▸ (hf i).2, ?_, ?_, ?_, ?_⟩,
    ⟨Finset.prod_ne_zero_iff.mpr he₀, hqtotal, hqindex⟩, ?_⟩
  · intro i
    let E := MvPolynomial.optionEquivRight Geom (Fin 3)
    have hdi := map_dvd E.symm (dvd_of_mem_normalizedFactors (hmem _ (hf i).1))
    have hgn : E.symm g ≠ 0 := fun hz => hg₀ (E.symm.injective (hz.trans (map_zero _).symm))
    exact (trueWeight_iff_2276 _).mpr
      ((weightedTotalDegree_le_of_dvd _ hdi hgn).trans ((trueWeight_iff_2276 _).mp hgw))
  · exact (hsub _).trans ((by simpa only [weightedTotalDegree_one] using hsum (1 : Fin 3 → ℕ) :
      (∑ a ∈ T, a.totalDegree) ≤ g.totalDegree).trans hgt₀)
  · exact (hsub _).trans ((by simpa only [← K1_13_1.indexDegree_eq] using hsum (fun i => i.val) :
      (∑ a ∈ T, indexDegree a) ≤ indexDegree g).trans hgi₀)
  · simpa only [htop] using (hsub c).trans hc
  · intro S hS
    have hz := map_dvd (eval (K1_13.jet S)) (prod_normalizedFactors hg₀).symm.dvd
    change atJet g S ∣ eval (K1_13.jet S) A.prod at hz
    rw [hS, zero_dvd_iff, map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
    obtain ⟨a, ha, hzero⟩ := hz
    have haT : a ∈ T := Multiset.mem_toFinset.mpr ha
    rcases elimination_eval a S hzero with h | ⟨hp, hr⟩
    · left
      change eval (K1_13.jet S) (∏ a ∈ T, elimination a) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero haT h
    · right
      let j : ↥P := ⟨a, Finset.mem_filter.mpr ⟨haT, hp⟩⟩
      refine ⟨e.symm j, ?_⟩
      change RegularAt 2 ((e (e.symm j)).val) S
      rw [Equiv.apply_symm_apply]
      exact hr

private def firstView2276 : Row 2 ≃ₐ[(Polynomial Geom)] (Polynomial (Row 1)) :=
  (renameEquiv (Polynomial Geom) finSuccEquivLast).trans (optionEquivLeft (Polynomial Geom) (Fin 1))
private abbrev valueView2276 : Row 1 ≃ₐ[(Polynomial Geom)] (Polynomial (Polynomial Geom)) :=
  uniqueAlgEquiv (Polynomial Geom) (Fin 1)

private theorem firstView2276_degree (f : Row 2) : (firstView2276 f).natDegree = f.degreeOf 1 := by
  change (optionEquivLeft _ _ (rename finSuccEquivLast f)).natDegree = f.degreeOf 1
  rw [natDegree_optionEquivLeft]
  exact degreeOf_rename_of_injective finSuccEquivLast.injective (Fin.last 1)

private theorem firstView2276_pderiv (f : Row 2) :
    firstView2276 (pderiv 1 f) = (firstView2276 f).derivative := by
  change optionEquivLeft _ _ (rename finSuccEquivLast (pderiv 1 f)) =
    (optionEquivLeft _ _ (rename finSuccEquivLast f)).derivative
  rw [← pderiv_rename finSuccEquivLast.injective,
    show finSuccEquivLast (1 : Fin 2) = none from finSuccEquivLast_last,
    optionEquivLeft_pderiv_none]

private theorem valueView2276_eval (g : Row 1) (S : Polynomial Geom) :
    (valueView2276 g).eval S = MvPolynomial.eval (K1_13.jet S) g := by
  have h := eval₂_uniqueAlgEquiv (f := g) (φ := RingHom.id (Polynomial Geom)) (a := K1_13.jet S)
  have hzero : K1_13.jet S (default : Fin 1) = S := by
    change Polynomial.hasseDeriv 0 S = S; simp
  simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id, hzero] using h

private theorem firstView2276_eval (f : Row 2) (S : Polynomial Geom) :
    ((firstView2276 f).map (MvPolynomial.eval (K1_13.jet S))).eval (K1_13.jet S (1 : Fin 2)) =
      atJet f S := by
  rw [firstView2276, AlgEquiv.trans_apply, renameEquiv_apply, ← optionEquivLeft_elim_eval,
    eval_rename, atJet]
  apply congrArg (fun x : Fin 2 → Polynomial Geom => MvPolynomial.eval x f)
  funext i; fin_cases i <;> rfl

private theorem valueView2276_degree_le (g : Row 1) : (valueView2276 g).natDegree ≤ g.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [valueView2276, coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  change (Finsupp.single (default : Fin 1) k).degree ≤ g.totalDegree at h
  rw [Finsupp.degree_single] at h
  exact (not_le_of_gt hk) h

private theorem firstView2276_coeff_bound (f : Row 2) (k : ℕ) (hk : k ≤ f.totalDegree) :
    k + (valueView2276 ((firstView2276 f).coeff k)).natDegree ≤ f.totalDegree := by
  change k + (valueView2276 ((optionEquivLeft _ _ (rename finSuccEquivLast f)).coeff k)).natDegree ≤ _
  have hdeg : (rename finSuccEquivLast f).totalDegree = f.totalDegree :=
    totalDegree_renameEquiv finSuccEquivLast f
  have hh := totalDegree_coeff_optionEquivLeft_add_le (Polynomial Geom) (Fin 1)
    (rename finSuccEquivLast f) k (by rw [hdeg]; exact hk)
  rw [hdeg] at hh
  exact (Nat.add_le_add_left (valueView2276_degree_le _) _).trans (by simpa [add_comm] using hh)

private def eliminant2276 (f : Row 2) : Polynomial (Polynomial Geom) :=
  let A := firstView2276 f
  if 0 < A.natDegree then
    valueView2276 (A.resultant A.derivative A.natDegree (A.natDegree - 1))
  else valueView2276 (A.coeff 0)

private theorem eliminant2276_spec {top : Fin 17} (f : Row 2) (hf : Irreducible f)
    (hb : f.totalDegree ≤ firstWidth2276 top) :
    eliminant2276 f ≠ 0 ∧ (eliminant2276 f).natDegree ≤ f.totalDegree * (firstWidth2276 top - 1) ∧
      ∀ S : Polynomial Geom, atJet f S = 0 → (eliminant2276 f).eval S = 0 ∨
        (0 < f.degreeOf 1 ∧ RegularAt 1 f S) := by
  let A := firstView2276 f
  let c := A.natDegree
  let b := f.totalDegree
  have hcb : c ≤ b := (firstView2276_degree f).le.trans (f.degreeOf_le_totalDegree 1)
  have hAb : A ≠ 0 := (map_ne_zero_iff _ firstView2276.injective).mpr hf.ne_zero
  by_cases hc : 0 < c
  · let R := A.resultant A.derivative c (c - 1)
    have hform : eliminant2276 f = valueView2276 R := ite_eq_left hc
    have hcast : (c : Row 1) ≠ 0 := by
      have : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
      have : CharP (Polynomial Geom) K1.p :=
        charP_of_injective_ringHom (Polynomial.C_injective (R := Geom)) K1.p
      have : CharP (Row 1) K1.p :=
        charP_of_injective_ringHom (MvPolynomial.C_injective (σ := Fin 1) (R := Polynomial Geom)) K1.p
      intro h
      have hp : K1.p ∣ c := (CharP.cast_eq_zero_iff (Row 1) K1.p c).mp h
      exact (not_le_of_gt (hcb.trans_lt (hb.trans_lt (by fin_cases top <;> decide : firstWidth2276 top < K1.p))))
        (Nat.le_of_dvd hc hp)
    have hder : A.derivative ≠ 0 := by
      intro h
      have hz := congrArg (fun P : Polynomial (Row 1) => P.coeff (c - 1)) h
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hc, Polynomial.coeff_zero] at hz
      have hnat : (((c - 1 : ℕ) : Row 1) + 1) = (c : Row 1) := calc
        (((c - 1 : ℕ) : Row 1) + 1) = (((c - 1 + 1 : ℕ) : Row 1)) := by rw [Nat.cast_add, Nat.cast_one]
        _ = (c : Row 1) := congrArg (fun k : ℕ => (k : Row 1)) (Nat.sub_add_cancel hc)
      rw [hnat] at hz
      exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAb) hcast) hz
    have hR : R ≠ 0 :=
      Polynomial.resultant_derivative_ne_zero_of_irreducible A (hf.map firstView2276) hder
    have hdeg : (valueView2276 R).natDegree + c ^ 2 ≤ (2 * c - 1) * b := by
      let B := A.map valueView2276.toRingHom
      have h := Polynomial.natDegree_resultant_derivative_padded_add_sq_le B c b (by
        intro k hk
        rw [Polynomial.coeff_map]
        exact firstView2276_coeff_bound f k (hk.trans hcb))
      dsimp only [B] at h
      rw [Polynomial.derivative_map, Polynomial.resultant_map_map] at h
      exact h
    have hbudget : (valueView2276 R).natDegree ≤ b * (b - 1) := by
      have hbpos : 1 ≤ b := hc.trans_le hcb
      have hcpos : 1 ≤ 2 * c := by omega
      zify [hbpos, hcpos] at hdeg ⊢
      nlinarith [sq_nonneg ((b : ℤ) - (c : ℤ))]
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView2276.injective).mpr hR, ?_, ?_⟩
    · rw [hform]
      exact hbudget.trans (Nat.mul_le_mul_left b (Nat.sub_le_sub_right hb 1))
    · intro S hS
      by_cases hS' : atJet (pderiv 1 f) S = 0
      · left
        rw [hform, valueView2276_eval]
        exact Polynomial.map_resultant_eq_zero_of_common_root (MvPolynomial.eval (K1_13.jet S))
          A A.derivative le_rfl (Polynomial.natDegree_derivative_le A) (Or.inl hc.ne')
          (K1_13.jet S (1 : Fin 2)) ((firstView2276_eval f S).trans hS) (by
            rw [show A.derivative = firstView2276 (pderiv 1 f) from (firstView2276_pderiv f).symm]
            exact (firstView2276_eval _ S).trans hS')
      · exact Or.inr ⟨(firstView2276_degree f) ▸ hc, hS, hS'⟩
  · have hform : eliminant2276 f = valueView2276 (A.coeff 0) := ite_eq_right hc
    have hAc : A = Polynomial.C (A.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero (Nat.eq_zero_of_not_pos hc).le
    have hA0 : A.coeff 0 ≠ 0 := fun h => hAb (by simpa [h] using hAc)
    refine ⟨by rw [hform]; exact (map_ne_zero_iff _ valueView2276.injective).mpr hA0, ?_, ?_⟩
    · rw [hform]
      have h := firstView2276_coeff_bound f 0 (Nat.zero_le _)
      exact (by simpa using h : (valueView2276 (A.coeff 0)).natDegree ≤ b).trans
        (by simpa using Nat.mul_le_mul_left b (by fin_cases top <;> decide : 1 ≤ firstWidth2276 top - 1))
    · intro S hS
      left
      have h := (firstView2276_eval f S).trans hS
      change (A.map _).eval _ = 0 at h
      conv at h => lhs; rw [hAc]
      rw [hform, valueView2276_eval]
      simpa only [Polynomial.map_C, Polynomial.eval_C] using h

private theorem first_elim_2276 {top : Fin 17} (q : Row 2) (hq : FirstRow2276 top q) :
    ∃ (n : ℕ) (f : Fin n → Row 2) (u : Polynomial (Polynomial Geom)),
      FirstFactors2276 top f ∧ u ≠ 0 ∧
      u.natDegree ≤ firstWidth2276 top * (firstWidth2276 top - 1) ∧
      ∀ S : Polynomial Geom, atJet q S = 0 →
        u.eval S = 0 ∨ ∃ i, RegularAt 1 (f i) S := by
  classical
  let _ : StrongNormalizationMonoid (Row 2) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let M := normalizedFactors q
  let A := M.toFinset
  let T := A.filter fun g => 0 < g.degreeOf 1
  let n := Fintype.card ↥T
  let e : Fin n ≃ ↥T := (Fintype.equivFin ↥T).symm
  let f : Fin n → Row 2 := fun i => (e i).val
  have hA : ∀ g ∈ A, Irreducible g := fun g hg =>
    irreducible_of_normalized_factor g (Multiset.mem_toFinset.mp hg)
  have hdiv : (∏ g ∈ A, g) ∣ q :=
    (Multiset.toFinset_prod_dvd_prod M).trans (prod_normalizedFactors hq.ne_zero).dvd
  have hcap : (∑ g ∈ A, g.totalDegree) ≤ firstWidth2276 top := by
    have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) A id hq.ne_zero hdiv
    simp only [id_eq, weightedTotalDegree_one] at h
    exact h.trans hq.total
  have hfactor : ∀ i, f i ∈ A ∧ 0 < (f i).degreeOf 1 := fun i =>
    Finset.mem_filter.mp (e i).property
  have hfdiv : (∏ i, f i) ∣ q := by
    rw [show (∏ i, f i) = ∏ g : ↥T, id g.val from e.prod_comp Subtype.val,
      Finset.prod_coe_sort T id]
    exact (Finset.prod_dvd_prod_of_subset T A id (Finset.filter_subset _ _)).trans hdiv
  have hf : FirstFactors2276 top f := by
    refine ⟨fun i => hA _ (hfactor i).1, fun i => (hfactor i).2, ?_, ?_⟩
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (1 : Fin 2 → ℕ) Finset.univ f hq.ne_zero hfdiv
      simp only [weightedTotalDegree_one] at h
      exact h.trans hq.total
    · have h := sum_weightedTotalDegree_le_of_prod_dvd (fun i : Fin 2 => i.val)
        Finset.univ f hq.ne_zero hfdiv
      simp only [← K1_13_1.indexDegree_eq] at h
      exact h.trans hq.index
  have hspec (g : Row 2) (hg : g ∈ A) :=
    eliminant2276_spec (top := top) g (hA g hg)
      ((Finset.single_le_sum (fun x _ => Nat.zero_le x.totalDegree) hg).trans hcap)
  let u := ∏ g ∈ A, eliminant2276 g
  refine ⟨n, f, u, hf, Finset.prod_ne_zero_iff.mpr (fun g hg => (hspec g hg).1), ?_, ?_⟩
  · calc
      u.natDegree ≤ ∑ g ∈ A, (eliminant2276 g).natDegree := Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ g ∈ A, g.totalDegree * (firstWidth2276 top - 1) :=
        Finset.sum_le_sum fun g hg => (hspec g hg).2.1
      _ ≤ firstWidth2276 top * (firstWidth2276 top - 1) := by
        rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hcap
  · intro S hS
    have hroot : MvPolynomial.eval (K1_13.jet S) M.prod = 0 := by
      have hd := map_dvd (MvPolynomial.eval (K1_13.jet S)) (prod_normalizedFactors hq.ne_zero).symm.dvd
      change atJet q S ∣ _ at hd
      rwa [hS, zero_dvd_iff] at hd
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hroot
    obtain ⟨g, hgM, hgS⟩ := hroot
    have hgA : g ∈ A := Multiset.mem_toFinset.mpr hgM
    rcases (hspec g hgA).2.2 S hgS with hzero | ⟨hpos, hreg⟩
    · left
      change Polynomial.evalRingHom S u = 0
      rw [show u = ∏ g ∈ A, eliminant2276 g from rfl, map_prod]
      exact Finset.prod_eq_zero_iff.mpr ⟨g, hgA, hzero⟩
    · right
      let j := e.symm ⟨g, Finset.mem_filter.mpr ⟨hgA, hpos⟩⟩
      have hj : f j = g := congrArg Subtype.val (e.apply_symm_apply _)
      exact ⟨j, hj ▸ hreg⟩

end FactorAndFirst2276

/-! ### First-Order Regular Cover for `Messages2276` -/

section FirstOrder2276
open K1_13_5_3 (CenterField toCenter constants center chart plane marked toCenter_inj
  marked_injective aeval_plane plane_ne_zero plane_prime chart_degree chart_top
  degreeOf_le_index mem_capped capped_cut_card eval_at_center specialization_flatten flatten)
open PolynomialDifferential

private theorem exponent_sufficient_2276 :
    TaylorExponentSufficient 1 taylorLength firstExponent2276 :=
  taylorExponentSufficient_firstOrder_tight 133378

private theorem chart_cut_agreement_2276 {f : Row 2} {S : Polynomial Geom} (hS : RegularAt 1 f S)
    (hD : S.natDegree ≤ 133378) (x y : Geom) :
    MvPolynomial.aeval (marked S)
      (taylorAgreementEquation center (chart f) taylorLength firstExponent2276 (constants x) (constants y))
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
  rw [taylorAgreementEquation_eq_zero_iff center (chart f) exponent_sufficient_2276 (marked S)
      (by rwa [aeval_initialJetSeparant]) (constants x) (constants y)]
  rw [marked, rationalTaylorPolynomial_polynomialJet center (chart f) (S.map constants)
    hsol hsep hdeg hpiv, Polynomial.eval_map_apply, constants.injective.eq_iff]

private theorem plane_capped_2276 (f : Row 2) :
    plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (indexDegree f) := by
  intro m hm
  have hf := MvPolynomial.support_map_subset toCenter f hm
  exact ⟨MvPolynomial.le_totalDegree hf,
    (MvPolynomial.monomial_le_degreeOf 1 hf).trans (degreeOf_le_index f)⟩

private def firstNodeCut2276 (w : I → K) (f : Row 2) (i : I) : MvPolynomial (Fin 2) CenterField :=
  taylorAgreementEquation center (chart f) taylorLength firstExponent2276
    (constants (embed (node i))) (constants (embed (w i)))

private theorem firstNodeCut_capped_2276 {top : Fin 17} (w : I → K) (f : Row 2)
    (hB : f.totalDegree ≤ firstWidth2276 top) (hJ : indexDegree f ≤ firstIndex2276 top) (i : I) :
    firstNodeCut2276 w f i ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      (firstChartTotal2276 top) (firstChartTop2276 top) := by
  have ht : (firstNodeCut2276 w f i).totalDegree ≤ firstChartTotal2276 top := by
    refine (totalDegree_taylorAgreementEquation_le center (chart f)
      exponent_sufficient_2276 _ _).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left firstExponent2276
      (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1
  refine mem_capped _ ht (le_min ((MvPolynomial.degreeOf_le_totalDegree _ _).trans ht) ?_)
  exact degreeOf_taylorAgreementEquation_firstOrder_le center (chart f) (firstIndex2276 top)
    taylorLength firstExponent2276 exponent_sufficient_2276
    ((chart_top f).trans ((degreeOf_le_index f).trans hJ)) _ _

private theorem firstNodeCut_vanishes_2276 {w : I → K} {f : Row 2} {S : Polynomial K}
    (hreg : RegularAt 1 f (extend S)) (hD : S.natDegree ≤ 133378) (i : I) :
    MvPolynomial.aeval (marked (extend S)) (firstNodeCut2276 w f i) = 0 ↔
      S.eval (node i) = w i := by
  rw [firstNodeCut2276, chart_cut_agreement_2276 hreg (Polynomial.natDegree_map_le.trans hD),
    Polynomial.eval_map_apply, embed.injective.eq_iff]

private theorem first_factor_capacity_2276 {top : Fin 17} {w Γ s} (h : Messages2276 w Γ s)
    (f : Row 2) (hf : Irreducible f) (hp : 0 < f.degreeOf 1)
    (hB : f.totalDegree ≤ firstWidth2276 top) (hJ : indexDegree f ≤ firstIndex2276 top)
    (hreg : ∀ γ ∈ Γ, RegularAt 1 f (extend (s γ))) :
    NodeCapacity w Γ s
      (MvPolynomial.cappedDegreeMixedVolume f.totalDegree (indexDegree f)
        (firstChartTotal2276 top) (firstChartTop2276 top)) := by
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
      MvPolynomial.aeval (x γ) (firstNodeCut2276 w f i) = 0 ↔ (s γ).eval (node i) = w i :=
    firstNodeCut_vanishes_2276 (hreg γ hγ) (h.degree_le_70 hγ) i
  refine ⟨Finset.univ.filter (fun i => firstNodeCut2276 w f i ∈ P), ?_, ?_⟩
  · intro i hi γ hγ
    apply (hxe γ hγ i).mp
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Finset.mem_filter.mp hi).2
    rw [hq, map_mul, hxg γ hγ, zero_mul]
  · intro i hi
    have hi' : firstNodeCut2276 w f i ∉ P := fun hh =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    let hits := Γ.filter fun γ => (s γ).eval (node i) = w i
    have hh : (hits.image x).card ≤ _ :=
      capped_cut_card (by fin_cases top <;> decide : 0 < firstChartTotal2276 top)
        (by fin_cases top <;> decide : 0 < firstChartTop2276 top)
        (plane_ne_zero hf.ne_zero) (plane_prime hf hp)
        (plane_capped_2276 f) (firstNodeCut_capped_2276 (top := top) w f hB hJ i) hi' (hits.image x) (by
          intro z hz
          obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨hm, hh⟩ := Finset.mem_filter.mp hγ
          exact ⟨hxg γ hm, (hxe γ hm i).mpr hh⟩)
    rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hh

private theorem first_order_cover_2276 {top : Fin 17} {w Γ s} (h : Messages2276 w Γ s)
    {n : ℕ} (f : Fin n → Row 2) (hf : FirstFactors2276 top f)
    (hregular : ∀ γ ∈ Γ, ∃ i, RegularAt 1 (f i) (extend (s γ))) :
    ∃ C : NodeFamily w Γ s, Γ ⊆ C.labels ∧ C.n ≤ firstWidth2276 top ∧
      C.totalCap ≤ firstMixedBudget2276 top := by
  classical
  let part (i : Fin n) := Γ.filter fun γ => RegularAt 1 (f i) (extend (s γ))
  let cap (i : Fin n) :=
    MvPolynomial.cappedDegreeMixedVolume (f i).totalDegree (indexDegree (f i))
      (firstChartTotal2276 top) (firstChartTop2276 top)
  have hsub : ∀ i, part i ⊆ Γ := fun _ => Finset.filter_subset _ _
  have hlocal : ∀ i, NodeCapacity w (part i) s (cap i) := by
    intro i
    apply first_factor_capacity_2276 (top := top) (h.mono (hsub i)) (f i)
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
  · change n ≤ firstWidth2276 top
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ i, (f i).totalDegree := Finset.sum_le_sum fun i _ =>
        (Nat.succ_le_of_lt (hf.positive i)).trans (MvPolynomial.degreeOf_le_totalDegree _ _)
      _ ≤ firstWidth2276 top := hf.total
  · change (∑ i, cap i) ≤ firstMixedBudget2276 top
    simp only [cap, MvPolynomial.cappedDegreeMixedVolume, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right (firstChartTop2276 top) hf.total)
      (Nat.mul_le_mul_right (firstChartTotal2276 top - firstChartTop2276 top) hf.index)

end FirstOrder2276

/-! ### Lifted Charts (`lifted_chart_2276`) for `⟨146, 61, 16⟩` -/

section LiftedChart2276Sec
open K1_13_5_4_1 (liftRaw liftSep graphRaw thirdVelocityNumerator thirdNumerator
  padJet jetNumerator centre partialFlow_lift generic_graph eval_genericRow graphPoint_of_actual
  atJet_padJet taylor_coefficients_aux genericCoeff_ne_zero third_atJet_zero actual_zero_of_represents)
open K1_13_5_4_1_1 (mul_bound partialFlow_bound liftSep_eq liftedStep_bound generic_bound
  totalWeight indexWeight topWeight heightWeight lift_weight fits)
open K1_13_5_4_1_2 (represents)
open K1_13_7_1 (weight_const_mul_le weight_X_le)

local notation "W" => weightedTotalDegree

private def coeffNum2276 (m : ℕ) (f : Row 3) (i : Fin m) : GeoRow 4 :=
  ∑ j : Fin m, MvPolynomial.C (((Polynomial.X - Polynomial.C centre) ^ j.val).coeff i.val) *
    genericRow (padJet f (m - 4) j.val)
private def cut2276 (m : ℕ) (f : Row 3) : GeoRow 4 := genericRow (thirdNumerator f (m - 3))
private def next2276 (m : ℕ) (f : Row 3) : GeoRow 4 := genericRow (thirdNumerator f (m - 2))

private theorem padded_bound_2276 (w : Fin 4 → ℕ) {initial step m : ℕ} {f : Row 3}
    (hinit : ∀ i, w i ≤ initial) (hs : W w (liftSep f) ≤ step)
    (hthird : ∀ k, W w (thirdNumerator f k) ≤ w 3 + k * step) (j : Fin m) :
    W w (padJet f (m - 4) j.val) ≤ initial + (m - 4) * step := by
  unfold padJet jetNumerator
  have hpow := (weightedTotalDegree_pow_le w (liftSep f) (m - 4 - (j.val - 3))).trans
    (Nat.mul_le_mul_left _ hs)
  split_ifs with hj
  · have hz : j.val - 3 = 0 := by omega
    rw [hz, Nat.sub_zero] at hpow ⊢
    exact (mul_bound hpow ((weight_X_le w _).trans (hinit _))).trans_eq (Nat.add_comm _ _)
  · have hsum : (m - 4 - (j.val - 3)) + (j.val - 3) = m - 4 := by have := j.isLt; omega
    calc
      _ ≤ (m - 4 - (j.val - 3)) * step + (w 3 + (j.val - 3) * step) :=
        mul_bound hpow ((weight_const_mul_le w _ _).trans (hthird _))
      _ = w 3 + ((m - 4 - (j.val - 3)) + (j.val - 3)) * step := by ring
      _ ≤ _ := by rw [hsum]; exact Nat.add_le_add_right (hinit 3) _

private theorem weight_bounds_2276 (w : Fin 4 → ℕ) (base delta step initial m : ℕ) {f : Row 3}
    (hf : W w (liftRaw f) ≤ base)
    (hshift : ∀ i : Fin 3, w i.succ ≤ w i.castSucc + delta)
    (hsep : base - w 2 + delta ≤ step) (hvelocity : base + 2 * delta ≤ w 3 + step)
    (hinit : ∀ i, w i ≤ initial) :
    W w (graph f) ≤ base + delta ∧
    (∀ k, W w (genericRow (thirdNumerator f k)) ≤ w 3 + k * step) ∧
    (∀ i, W w (coeffNum2276 m f i) ≤ initial + (m - 4) * step) := by
  have hg : W w (graphRaw f) ≤ base + delta := by
    rw [← partialFlow_lift]
    exact partialFlow_bound w hshift hf
  have hs : W w (liftSep f) ≤ base - w 2 := by
    rw [liftSep_eq]
    exact (weightedTotalDegree_pderiv_le_sub w 2 _).trans (Nat.sub_le_sub_right hf _)
  have hu : W w (thirdVelocityNumerator f) ≤ w 3 + step := by
    unfold thirdVelocityNumerator
    exact ((weight_const_mul_le w _ _).trans (partialFlow_bound w hshift hg)).trans (by omega)
  have hthird (k : ℕ) : W w (thirdNumerator f k) ≤ w 3 + k * step := by
    induction k with
    | zero =>
      simpa only [thirdNumerator, Nat.zero_mul, Nat.add_zero] using weight_X_le (R := Polynomial Geom) w 3
    | succ k ih =>
      rw [thirdNumerator, Nat.succ_mul, ← Nat.add_assoc]
      exact liftedStep_bound w hshift ih hs hsep hu k
  refine ⟨?_, fun k => (generic_bound w _).trans (hthird k), ?_⟩
  · rw [← generic_graph]; exact (generic_bound w _).trans hg
  · intro i
    unfold coeffNum2276
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sum_mem
    intro j _
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      ((weight_const_mul_le w _ _).trans ((generic_bound w _).trans
        (padded_bound_2276 w hinit (hs.trans ((Nat.le_add_right _ _).trans hsep)) hthird j)))

private theorem support_2276 {top : Fin 17} (f : Row 3)
    (hb : f.totalDegree ≤ lowerWidth2276 top) (hj : indexDegree f ≤ lowerIndex2276 top)
    (ht : f.degreeOf 2 ≤ lowerTop2276 top) :
    InLiftedBox (graph f) (graphBox2276 top) 1 ∧
    InLiftedBox (cut2276 taylorLength f) (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1) ∧
    InLiftedBox (next2276 taylorLength f) (liftedBox2276 top (taylorLength + 2)) taylorLength ∧
    ∀ i, InLiftedBox (coeffNum2276 taylorLength f i) (liftedBox2276 top taylorLength) (taylorLength - 2) := by
  have htotal : W totalWeight (liftRaw f) ≤ lowerWidth2276 top := by
    rw [lift_weight, show totalWeight ∘ Fin.castSucc = (1 : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, weightedTotalDegree_one]
    exact hb
  let tiltedIndex : Fin 4 → ℕ := ![0, 1, 2, 3]
  have weaken {p : GeoRow 4} {d : ℕ} (hp : W tiltedIndex p ≤ d) : W indexWeight p ≤ d := by
    rw [weightedTotalDegree, Finset.sup_le_iff] at hp ⊢
    intro m hm
    apply le_trans _ (hp _ hm)
    simp only [Finsupp.weight_apply, smul_eq_mul]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_left _ (show indexWeight i ≤ tiltedIndex i by fin_cases i <;> decide)
  have hindex : W tiltedIndex (liftRaw f) ≤ lowerIndex2276 top := by
    rw [lift_weight, show tiltedIndex ∘ Fin.castSucc = (Fin.val : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, ← K1_13_1.indexDegree_eq]
    exact hj
  have htop : W topWeight (liftRaw f) ≤ lowerTop2276 top := by
    rw [lift_weight, show topWeight ∘ Fin.castSucc = Pi.single (2 : Fin 3) 1 from by
      funext i; fin_cases i <;> decide, weightedTotalDegree_piSingle]
    exact ht
  have hheight : W heightWeight (liftRaw f) ≤ 0 := by
    rw [lift_weight, show heightWeight ∘ Fin.castSucc = (0 : Fin 3 → ℕ) from by
      funext i; fin_cases i <;> decide, weightedTotalDegree, Finset.sup_le_iff]
    intro a _; simp [Finsupp.weight_eq_sum]
  obtain ⟨bg, bn, bc⟩ := weight_bounds_2276 totalWeight (lowerWidth2276 top) 0 (lowerWidth2276 top) 1 taylorLength htotal
    (by intro i; fin_cases i <;> decide) (by fin_cases top <;> decide) (by fin_cases top <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨jg, jn, jc⟩ := weight_bounds_2276 tiltedIndex (lowerIndex2276 top) 1 (lowerIndex2276 top - 1) 3 taylorLength hindex
    (by intro i; fin_cases i <;> decide) (by fin_cases top <;> decide) (by fin_cases top <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨tg, tn, tc⟩ := weight_bounds_2276 topWeight (lowerTop2276 top) 1 (lowerTop2276 top + 2) 1 taylorLength htop
    (by intro i; fin_cases i <;> decide) (by fin_cases top <;> decide) (by fin_cases top <;> decide)
    (by intro i; fin_cases i <;> decide)
  obtain ⟨hg, hn, hc⟩ := weight_bounds_2276 heightWeight 0 1 1 1 taylorLength hheight
    (by intro i; fin_cases i <;> decide) (by fin_cases top <;> decide) (by fin_cases top <;> decide)
    (by intro i; fin_cases i <;> decide)
  have hrepl : min (lowerTop2276 top + 1) ((lowerIndex2276 top + 1) / 2) =
      (lowerIndex2276 top + 1) / 2 := by fin_cases top <;> decide
  have hGraphB : W totalWeight (graph f) ≤ lowerWidth2276 top := bg
  have hGraphH : W heightWeight (graph f) ≤ 1 := hg
  refine ⟨by simpa only [graphBox2276, hrepl] using fits hGraphB (weaken jg) tg hGraphH, ?_, ?_, ?_⟩
  · rw [show taylorLength - 1 = taylorLength + 1 - 2 by decide]
    exact fits ((bn (taylorLength - 3)).trans (by fin_cases top <;> decide))
      ((weaken (jn (taylorLength - 3))).trans (by fin_cases top <;> decide))
      ((tn (taylorLength - 3)).trans (by fin_cases top <;> decide))
      ((hn (taylorLength - 3)).trans (by decide))
  · change InLiftedBox (genericRow (thirdNumerator f (taylorLength - 2))) (liftedBox2276 top (taylorLength + 2)) taylorLength
    rw [show (taylorLength : ℕ) = taylorLength + 2 - 2 by decide]
    exact fits
      ((bn (taylorLength - 2)).trans (by fin_cases top <;> decide))
      ((weaken (jn (taylorLength - 2))).trans (by fin_cases top <;> decide))
      ((tn (taylorLength - 2)).trans (by fin_cases top <;> decide))
      ((hn (taylorLength - 2)).trans (by decide))
  · intro i
    exact fits (bc i) (weaken (jc i)) (tc i) ((hc i).trans (by decide))

private theorem lifted_chart_2276 {top : Fin 17} (n : ℕ) (f : Fin n → Row 3)
    (hf : SecondFactors2276 top f) (i : Fin n) : Nonempty (LiftedChart2276 top (f i)) := by
  have hb := (Finset.single_le_sum (f := fun k => (f k).totalDegree)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hf.total
  have hj := (Finset.single_le_sum (f := fun k => indexDegree (f k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hf.index
  have ht := (Finset.single_le_sum (f := fun k => (f k).degreeOf 2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hf.coordinate
  obtain ⟨hg, he, hn, hc⟩ := support_2276 (top := top) (f i) hb hj ht
  have hrep : RepresentsOnGraph (f i) (oldCut (f i)) (cut2276 taylorLength (f i)) :=
    represents (f i) (taylorLength - 3)
  have hrep' : RepresentsOnGraph (f i) (oldNext (f i)) (next2276 taylorLength (f i)) :=
    represents (f i) (taylorLength - 2)
  refine ⟨⟨cut2276 taylorLength (f i), next2276 taylorLength (f i), coeffNum2276 taylorLength (f i),
    hg, he, hn, hc, hrep, hrep', ?_⟩⟩
  intro S hdeg hS
  have hdeg' : S.natDegree < taylorLength := Nat.lt_succ_of_le hdeg
  have ht3 : 3 < taylorLength := by decide
  have hfirst : S.natDegree - 3 < taylorLength - 3 := by omega
  have hsecond : S.natDegree - 3 < taylorLength - 2 := by omega
  refine ⟨actual_zero_of_represents hS hrep ?_, actual_zero_of_represents hS hrep' ?_, ?_⟩
  · rw [cut2276, eval_genericRow, third_atJet_zero hS.1 _ hfirst, map_zero]
  · rw [next2276, eval_genericRow, third_atJet_zero hS.1 _ hsecond, map_zero]
  · funext idx
    rw [reconstruct, graphPoint_of_actual hS, eval_genericRow]
    let s := genericCoeff (atJet (separant (f i)) S)
    have hs : s ≠ 0 := genericCoeff_ne_zero hS.2
    have hp : taylorLength < K1.p := by decide
    unfold coeffNum2276
    rw [map_sum]
    change (∑ j : Fin taylorLength, MvPolynomial.eval (jetPoint S) _) / s ^ (taylorLength - 4) = _
    have hpad (j : Fin taylorLength) :
        atJet (padJet (f i) (taylorLength - 4) j.val) S =
          atJet (separant (f i)) S ^ (taylorLength - 4) * Polynomial.hasseDeriv j.val S :=
      atJet_padJet (f i) S hS.1 (taylorLength - 4) j.val (by omega) (j.isLt.trans hp)
    simp only [map_mul, MvPolynomial.eval_C, eval_genericRow, hpad, map_pow]
    change _ = algebraMap Geom GeometricX (S.coeff idx)
    rw [div_eq_iff (pow_ne_zero _ hs), ← taylor_coefficients_aux S taylorLength hdeg' idx.val,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change _ * (s ^ (taylorLength - 4) * _) = _ * s ^ (taylorLength - 4)
    rw [mul_comm (s ^ (taylorLength - 4)), ← mul_assoc]

end LiftedChart2276Sec

/-! ### Mixed-Sections Engine (`MixedSections2276`) for `⟨146, 61, 16⟩` -/

section MixedSections2276Sec
open RingTheory.Sequence
open K1_13_5_4_2_1 (quotient_regular_iff graph_dimension)
open K1_13_5_4_2_2 (linearForm fiberIdeal totalDegree_hyperplane_le_one zeroLocus_fiber_iff
  ncard_eq_affineDegree_of_radical)
open K1_13_5_4_2_3 (OpenRing onOpen onOpen_kills onOpen_isUnit onOpen_hom_ext openLift
  openLift_onOpen sep liftedSep three_isUnit graph_coord_unique represents_vanish
  graphCurve_comap graphCurve_le_point sep_notMem_point length_atPrime_le_length_principalCut)
open K1_13_5_4_2_3_1 (mem_iff_vanishes_regular)
open K1_13_5_4_2_3_2 (exists_open_prime openAtPrimeEquivQuotient colength_eq_of_quotient_equiv)
open K1_13_5_4_2_4 (Exponent Downward cutIdeal downSupport capSupport mem_downSupport mem_capSupport
  latticeBody latticeBody_downSupport latticeBody_capSupport mixed_eq_generic downSupport_downward
  capSupport_downward zero_mem_capSupport)
open K1_13_5_4_2_5 (FirstBody Chamber sumShape sumChamber sum_capBody capBody_zero
  firstBody_zero firstBody_row rowShape row_support downBody_subset)
open K1_13_5_4_2_5_2 (totalSupport indexSupport topSupport capFirstVariation volumeQuotient
  rest univ_eq_insert zero_notMem_rest weights polar_linear volume_zero_height)
open K1_13_5_4_2_5_2_1 (cap_polytope closedOrthant labelHull_eq positivePolynomial)
open K1_13_5_4_2_5_2_2 (realCap shiftedCap shiftedCap_tendsto form form_apply form_fun bounds
  mem_realCap support support_attains Pair nonparallel remaining slabMatrix slabRegion
  volume_slabRegion slabMap_apply)
open MeasureTheory Set Filter
open scoped Topology Pointwise ENNReal BigOperators

attribute [local instance] MvPolynomial.algebraMvPolynomial

private abbrev lastBox2276 (top : Fin 17) := liftedBox2276 top (taylorLength + 2)
private abbrev lastExponents2276 (top : Fin 17) := boxExponents (lastBox2276 top) taylorLength
private abbrev lastMap2276 (top : Fin 17) := monomialMap GeometricX (lastExponents2276 top)
private def sectionIdeal2276 (top : Fin 17) (f : Row 3) (P : Ideal (GeoRow 3)) :
    Ideal (MvPolynomial (lastExponents2276 top) GeometricX) :=
  (graphCurve f P).comap (lastMap2276 top)
private def IsSectionCurve2276 (top : Fin 17) (f : Row 3) (P : Ideal (GeoRow 3)) : Prop :=
  (sectionIdeal2276 top f P).IsPrime ∧ (affineHilbertPolynomial (sectionIdeal2276 top f P)).natDegree = 1
private def sectionDegree2276 (top : Fin 17) (f : Row 3) (P : Ideal (GeoRow 3)) : ℚ :=
  affineDegree (sectionIdeal2276 top f P)
private def lastMixedVolume2276 (top : Fin 17) (first : Set ExponentSpace) : ℝ :=
  mixedVolume4 ![first, capBody (graphBox2276 top) 1,
    capBody (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1),
    capBody (lastBox2276 top) taylorLength]

private structure GenericSection2276 (top : Fin 17) (f : Row 3) where
  polynomial : GeoRow 4
  support : InLiftedBox polynomial (lastBox2276 top) taylorLength
  points : Ideal (GeoRow 3) → Finset JetPoint
  card_eq : ∀ P ∈ factorCurves f, ((points P).card : ℚ) = sectionDegree2276 top f P
  proper : ∀ P ∈ factorCurves f, polynomial ∉ graphCurve f P
  roots : ∀ P ∈ factorCurves f, ∀ y ∈ points P, y ∈ graphLocus f P ∧ eval y polynomial = 0
  off_other_curves : ∀ P ∈ factorCurves f, ∀ P' ∈ factorCurves f, P ≠ P' →
    ∀ y ∈ points P, y ∉ graphLocus f P'

private theorem lastExponents2276_single {top : Fin 17} (i : Fin 4) :
    Finsupp.single i 1 ∈ lastExponents2276 top := by
  have hb : 1 ≤ (lastBox2276 top).b := by fin_cases top <;> decide
  have hj : 2 ≤ (lastBox2276 top).j := by fin_cases top <;> decide
  have ht : 1 ≤ (lastBox2276 top).t := by fin_cases top <;> decide
  have hh : 1 ≤ taylorLength := by decide
  change (Finsupp.single i 1) 0 + (Finsupp.single i 1) 1 + (Finsupp.single i 1) 2 ≤
    (lastBox2276 top).b ∧ (Finsupp.single i 1) 1 + 2 * (Finsupp.single i 1) 2 ≤ (lastBox2276 top).j ∧
    (Finsupp.single i 1) 2 ≤ (lastBox2276 top).t ∧ (Finsupp.single i 1) 3 ≤ taylorLength
  fin_cases i <;> norm_num [Finsupp.single_apply] <;> omega

private theorem section_curve_2276 {top : Fin 17} {f : Row 3} (hf : Irreducible f)
    {P : Ideal (GeoRow 3)} (hP : P ∈ factorCurves f) : IsSectionCurve2276 top f P := by
  have hm := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP).2
  let _ := hm.1.isPrime
  obtain ⟨hprime, hdim⟩ := graph_dimension f P hm.2
  refine ⟨hprime.comap (lastMap2276 top), ?_⟩
  unfold sectionIdeal2276
  rw [natDegree_affineHilbertPolynomial_comap_of_surjective (lastMap2276 top)
      (monomialMap_surjective lastExponents2276_single), hdim]
  exact Height2307LeadingLeading_1_2.component_dimension hf (mem_factorCurves.mp hP).1 (mem_factorCurves.mp hP).2

private theorem eval_factor_of_regular_2276 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves f) {x : Fin 3 → GeometricX} (hx : x ∈ regularLocus f P) :
    eval x (genericRow f) = 0 :=
  hx.1 _ ((Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP).2).1.le
    (Ideal.subset_span (by simp)))

private theorem points_le_sectionDegree_2276 {top : Fin 17} {f : Row 3} {P : Ideal (GeoRow 3)}
    (hP : P ∈ factorCurves f) (hcurve : IsSectionCurve2276 top f P) (T : LiftedChart2276 top f)
    (hnext : genericRow (oldNext f) ∉ P) :
    (nextCutLocus f P).Finite ∧ ((nextCutLocus f P).ncard : ℚ) ≤ sectionDegree2276 top f P := by
  have hnot : T.next ∉ graphCurve f P := by
    intro hn
    have hm := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP).2
    let _ := hm.1.isPrime
    have hvanish : genericRow (separant f) * genericRow (oldNext f) ∈
        vanishingIdeal GeometricX (zeroLocus GeometricX P) := by
      intro x hx
      change eval x (_ * _) = 0
      rw [map_mul]
      by_cases hs : eval x (genericRow (separant f)) = 0
      · rw [hs, zero_mul]
      · have hr : x ∈ regularLocus f P := ⟨hx, hs⟩
        have he : eval (graphPoint f x) T.next = 0 := hn _ ⟨x, hr, rfl⟩
        rw [(eval_represents_iff T.next_represents (eval_factor_of_regular_2276 hP hr) hs).mp he, mul_zero]
    rw [IsPrime.vanishingIdeal_zeroLocus P] at hvanish
    exact (hm.1.isPrime.mem_or_mem hvanish).elim hm.2 hnext
  let h : T.next ∈ restrictSupport GeometricX (lastExponents2276 top) := T.next_box
  let l := monomialLift T.next h
  have hmap : (lastMap2276 top) l = T.next := monomialMap_monomialLift _ _
  have hl : l ∉ sectionIdeal2276 top f P := by
    intro hm; change (lastMap2276 top) l ∈ graphCurve f P at hm; rw [hmap] at hm; exact hnot hm
  let J := sectionIdeal2276 top f P ⊔ Ideal.span {l}
  obtain ⟨hdim, hbound⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hcurve.1 hl (totalDegree_monomialLift_le_one _ _)
  change (affineHilbertPolynomial J).natDegree ≤ _ at hdim
  rw [hcurve.2] at hdim hbound
  have hzero : (affineHilbertPolynomial J).natDegree = 0 := Nat.eq_zero_of_le_zero hdim
  have hdeg : affineDegree J ≤ sectionDegree2276 top f P := by
    rw [sectionDegree2276, affineDegree_of_natDegree_eq_zero hzero, affineDegree, hcurve.2]
    simpa [J] using hbound
  obtain ⟨hfinite, hcard⟩ :=
    finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) J hzero
  let m := fun x => monomialPoint (lastExponents2276 top) (graphPoint f x)
  have hinj : Function.Injective m :=
    (monomialPoint_injective lastExponents2276_single).comp (graphPoint_injective f)
  have hsubset : m '' nextCutLocus f P ⊆ zeroLocus GeometricX J := by
    rintro _ ⟨x, hx, rfl⟩
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    apply sup_le
    · apply mem_zeroLocus_iff_le_ker_aeval.mp
      apply (monomialPoint_mem_zeroLocus_comap_iff lastExponents2276_single _ _).mpr
      exact zeroLocus_vanishingIdeal_le _ ⟨x, hx.1, rfl⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, aeval_monomialPoint, hmap]
      exact (eval_represents_iff T.next_represents (eval_factor_of_regular_2276 hP hx.1) hx.1.2).mpr hx.2
  refine ⟨(hfinite.subset hsubset).of_finite_image hinj.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ hinj]
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsubset hfinite)).trans (hcard.trans hdeg)

private theorem sparse_bound_2276 {top : Fin 17}
    (F G E L : GeoRow 4) (hF : F ≠ 0) (hG : InLiftedBox G (graphBox2276 top) 1)
    (hE : InLiftedBox E (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1))
    (hL : InLiftedBox L (lastBox2276 top) taylorLength) (points : Finset JetPoint)
    (hpoints : ∀ y ∈ points, pointIdeal y ∈ (fourCutIdeal F G E L).minimalPrimes) :
    (↑(∑ y ∈ points, (pointLength (fourCutIdeal F G E L) y).toNat) : ℝ) ≤
      lastMixedVolume2276 top (downBody F) := by
  classical
  have hdef : K1_13_5_4_2_4.c1 :=
    K1_13_5_4_2_4_1.of_children K1_13_5_4_2_4_1_1.proof K1_13_5_4_2_4_1_2.proof
  have hgen : K1_13_5_4_2_4.c2 :=
    K1_13_5_4_2_4_2.of_children K1_13_5_4_2_4_2_1.proof K1_13_5_4_2_4_2_2.proof
      (K1_13_5_4_2_4_2_3.of_children K1_13_5_4_2_4_2_3_1.proof K1_13_5_4_2_4_2_3_2.proof)
  let A : Fin 4 → Finset Exponent :=
    ![downSupport F, capSupport (graphBox2276 top) 1,
      capSupport (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1),
      capSupport (lastBox2276 top) taylorLength]
  let f : Fin 4 → GeoRow 4 := ![F, G, E, L]
  have hz : ∀ i, 0 ∈ A i := by
    intro i; fin_cases i
    · obtain ⟨e, he⟩ := support_nonempty.mpr hF
      exact mem_downSupport.mpr ⟨e, he, fun _ => Nat.zero_le _⟩
    · exact zero_mem_capSupport _ _
    · exact zero_mem_capSupport _ _
    · exact zero_mem_capSupport _ _
  have hd : ∀ i, Downward (A i) := by
    intro i; fin_cases i
    · exact downSupport_downward F
    · exact capSupport_downward _ _
    · exact capSupport_downward _ _
    · exact capSupport_downward _ _
  have hv (j : Fin 4) : ∃ i, Finsupp.single j 1 ∈ A i :=
    ⟨3, mem_capSupport.mpr (lastExponents2276_single j)⟩
  have hsup : ∀ i, (f i).support ⊆ A i := by
    intro i; fin_cases i
    · exact fun a ha => mem_downSupport.mpr ⟨a, ha, le_rfl⟩
    · exact fun a ha => mem_capSupport.mpr (hG a ha)
    · exact fun a ha => mem_capSupport.mpr (hE a ha)
    · exact fun a ha => mem_capSupport.mpr (hL a ha)
  have hJ : cutIdeal f = fourCutIdeal F G E L := by
    unfold cutIdeal fourCutIdeal
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f]
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  obtain ⟨hfinite, hmv⟩ := mixed_eq_generic hgen K1_13_5_4_2_4_3.proof A hz hd hv
  have hbound := hdef A hz hfinite f hsup points (by simpa only [hJ] using hpoints)
  have hbodies : (fun i => latticeBody (A i)) =
      ![downBody F, capBody (graphBox2276 top) 1,
        capBody (liftedBox2276 top (taylorLength + 1)) (taylorLength - 1),
        capBody (lastBox2276 top) taylorLength] := by
    funext i; fin_cases i
    · exact latticeBody_downSupport F
    · exact latticeBody_capSupport _ _
        (show (graphBox2276 top).j ≤ (graphBox2276 top).b by fin_cases top <;> decide)
        (show 2 * (graphBox2276 top).t ≤ (graphBox2276 top).j by fin_cases top <;> decide)
    · exact latticeBody_capSupport _ _
        (show (liftedBox2276 top (taylorLength + 1)).j ≤ (liftedBox2276 top (taylorLength + 1)).b by fin_cases top <;> decide)
        (show 2 * (liftedBox2276 top (taylorLength + 1)).t ≤ (liftedBox2276 top (taylorLength + 1)).j by fin_cases top <;> decide)
    · exact latticeBody_capSupport _ _
        (show (lastBox2276 top).j ≤ (lastBox2276 top).b by fin_cases top <;> decide)
        (show 2 * (lastBox2276 top).t ≤ (lastBox2276 top).j by fin_cases top <;> decide)
  simpa only [hJ, hmv, hbodies, lastMixedVolume2276] using (Nat.cast_le (α := ℝ)).mpr hbound

private theorem separator_box_2276 {top : Fin 17} {n : ℕ} {f : Fin n → Row 3}
    (hf : SecondFactors2276 top f) (i : Fin n) :
    InLiftedBox (liftRow (genericRow (separant (f i))))
      ⟨lowerWidth2276 top, lowerIndex2276 top - 2, lowerTop2276 top - 1⟩ 0 := by
  classical
  intro a ha
  rw [liftRow, support_rename_of_injective (Fin.castSucc_injective 3)] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have hs : b ∈ (separant (f i)).support := support_map_subset _ _ hb
  let m : Fin 3 →₀ ℕ := b + Finsupp.single 2 1
  have hm : m ∈ (f i).support := by
    rw [MvPolynomial.mem_support_iff, separant, coeff_pderiv] at hs
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have hb₀ : m.degree ≤ lowerWidth2276 top :=
    (le_totalDegree hm).trans ((Finset.single_le_sum (fun j _ => Nat.zero_le ((f j).totalDegree))
      (Finset.mem_univ i)).trans hf.total)
  have hj₀ : (m.sum fun j a => j.val * a) ≤ lowerIndex2276 top :=
    (Finset.le_sup hm).trans ((Finset.single_le_sum (fun j _ => Nat.zero_le (indexDegree (f j)))
      (Finset.mem_univ i)).trans hf.index)
  have ht₀ : m 2 ≤ lowerTop2276 top :=
    (monomial_le_degreeOf 2 hm).trans ((Finset.single_le_sum
      (fun j _ => Nat.zero_le ((f j).degreeOf 2)) (Finset.mem_univ i)).trans hf.coordinate)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hb₀
  rw [Finsupp.sum_fintype _ _ (fun j => mul_zero j.val), Fin.sum_univ_three] at hj₀
  have h0 : Finsupp.mapDomain Fin.castSucc b 0 = b 0 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 0
  have h1 : Finsupp.mapDomain Fin.castSucc b 1 = b 1 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 1
  have h2 : Finsupp.mapDomain Fin.castSucc b 2 = b 2 :=
    Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 3) b 2
  have h3 : Finsupp.mapDomain Fin.castSucc b 3 = 0 :=
    Finsupp.mapDomain_of_notMem_range b _ (fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj)
  simp only [h0, h1, h2, h3, le_refl, and_true]
  simp [m, Finsupp.add_apply] at hb₀ hj₀ ht₀
  omega

private theorem pow_separator_box_2276 {top : Fin 17} {n : ℕ} {f : Fin n → Row 3}
    (hf : SecondFactors2276 top f) (i : Fin n) (r : ℕ) :
    InLiftedBox (liftRow (genericRow (separant (f i))) ^ r)
      ⟨lowerWidth2276 top * r, (lowerIndex2276 top - 2) * r, (lowerTop2276 top - 1) * r⟩ 0 := by
  classical
  induction r with
  | zero =>
    simp only [pow_zero, InLiftedBox, support_one, Finset.mem_singleton]
    rintro a rfl; simp
  | succ r ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
    have ⟨hb₀, hb₁, hb₂, hb₃⟩ := ih b hb
    have ⟨hc₀, hc₁, hc₂, hc₃⟩ := separator_box_2276 hf i c hc
    simp only [Finsupp.add_apply, Nat.mul_succ] at *
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem coefficient_image_degree_2276 {top : Fin 17} {n : ℕ} {f : Fin n → Row 3}
    (hf : SecondFactors2276 top f) (i : Fin n) (P : Ideal (GeoRow 3)) (T : LiftedChart2276 top (f i))
    (hcurve : IsSectionCurve2276 top (f i) P) (hone : 1 ≤ sectionDegree2276 top (f i) P) :
    ∃ Q : CoefficientIdeal, Q.IsPrime ∧ (affineHilbertPolynomial Q).natDegree ≤ 1 ∧
      affineDegree Q ≤ sectionDegree2276 top (f i) P ∧
      ∀ y ∈ regularLocus (f i) P, reconstruct (f i) T.numerator y ∈ zeroLocus GeometricX Q := by
  let A := monomialPoint (lastExponents2276 top) '' graphLocus (f i) P
  have hA : sectionIdeal2276 top (f i) P = vanishingIdeal GeometricX A := by
    ext p
    constructor
    · intro hp; rintro _ ⟨z, hz, rfl⟩; rw [aeval_monomialPoint]; exact hp z hz
    · intro hp z hz; have he := hp _ ⟨z, hz, rfl⟩; rwa [aeval_monomialPoint] at he
  obtain ⟨D, hD_eq⟩ : ∃ D : GeoRow 4,
      D = liftRow (genericRow (separant (f i))) ^ (taylorLength - 4) := ⟨_, rfl⟩
  have hD : D ∈ restrictSupport GeometricX (lastExponents2276 top) := by
    have hbox : InLiftedBox D
        ⟨lowerWidth2276 top * (taylorLength - 4), (lowerIndex2276 top - 2) * (taylorLength - 4),
          (lowerTop2276 top - 1) * (taylorLength - 4)⟩ 0 := by
      rw [hD_eq]; exact pow_separator_box_2276 hf i (taylorLength - 4)
    change InLiftedBox D (lastBox2276 top) taylorLength
    exact box_mono
      (show lowerWidth2276 top * (taylorLength - 4) ≤ (lastBox2276 top).b by fin_cases top <;> decide)
      (show (lowerIndex2276 top - 2) * (taylorLength - 4) ≤ (lastBox2276 top).j by fin_cases top <;> decide)
      (show (lowerTop2276 top - 1) * (taylorLength - 4) ≤ (lastBox2276 top).t by fin_cases top <;> decide)
      (Nat.zero_le _) hbox
  have hN (j : Fin taylorLength) : T.numerator j ∈ restrictSupport GeometricX (lastExponents2276 top) := by
    change InLiftedBox (T.numerator j) (lastBox2276 top) taylorLength
    exact box_mono
      (show (liftedBox2276 top taylorLength).b ≤ (lastBox2276 top).b by fin_cases top <;> decide)
      (show (liftedBox2276 top taylorLength).j ≤ (lastBox2276 top).j by fin_cases top <;> decide)
      (show (liftedBox2276 top taylorLength).t ≤ (lastBox2276 top).t by fin_cases top <;> decide)
      (Nat.sub_le _ _) (T.coefficient_box j)
  let d := monomialLift D hD
  let ν (j : Fin taylorLength) := monomialLift (T.numerator j) (hN j)
  have hdeval (z : JetPoint) : eval (monomialPoint (lastExponents2276 top) z) d = eval z D := by
    have hmap : (lastMap2276 top) d = D := monomialMap_monomialLift D hD
    simpa only [aeval_eq_eval, hmap] using aeval_monomialPoint z d
  have hνeval (z : JetPoint) (j : Fin taylorLength) :
      eval (monomialPoint (lastExponents2276 top) z) (ν j) = eval z (T.numerator j) := by
    have hmap : (lastMap2276 top) (ν j) = T.numerator j := monomialMap_monomialLift _ _
    simpa only [aeval_eq_eval, hmap] using aeval_monomialPoint z (ν j)
  have hden (z) (hz : z ∈ A) : eval z d ≠ 0 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
    rw [hdeval, hD_eq, map_pow, eval_liftRow_graphPoint]
    exact pow_ne_zero _ hx.2
  obtain ⟨Q, hp, hd, hb, hz⟩ := ratio_image_degree A _ hA hcurve.1 hcurve.2 hone d ν
    (totalDegree_monomialLift_le_one _ _) (fun j => totalDegree_monomialLift_le_one _ _) hden
  refine ⟨Q, hp, hd, hb, fun x hx => ?_⟩
  have hz' := hz (monomialPoint (lastExponents2276 top) (graphPoint (f i) x)) ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  unfold reconstruct
  simpa only [hνeval, hdeval, hD_eq, map_pow, eval_liftRow_graphPoint] using hz'

private abbrev EmbeddedPoint2276 (top : Fin 17) := lastExponents2276 top → GeometricX
private def jetOfEmbedded2276 (top : Fin 17) (z : EmbeddedPoint2276 top) : JetPoint :=
  fun i => z ⟨Finsupp.single i 1, lastExponents2276_single i⟩

private theorem monomialPoint_jetOf_2276 {top : Fin 17} {f : Row 3} {P : Ideal (GeoRow 3)}
    {z : EmbeddedPoint2276 top} (hz : z ∈ zeroLocus GeometricX (sectionIdeal2276 top f P)) :
    monomialPoint (lastExponents2276 top) (jetOfEmbedded2276 top z) = z := by
  obtain ⟨y, hy⟩ := exists_monomialPoint_eq_of_mem_zeroLocus_ker lastExponents2276_single
    (zeroLocus_anti_mono (show RingHom.ker (lastMap2276 top) ≤ sectionIdeal2276 top f P from
      fun q hq => show (lastMap2276 top) q ∈ graphCurve f P from
        (RingHom.mem_ker.mp hq).symm ▸ (graphCurve f P).zero_mem) hz)
  rw [← hy]
  congr 1
  exact funext fun i => monomialPoint_single y (lastExponents2276_single i)

private theorem generic_section_2276 {top : Fin 17} (f : Row 3)
    (hC : ∀ P ∈ factorCurves f, IsSectionCurve2276 top f P) : Nonempty (GenericSection2276 top f) := by
  classical
  have retained (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves f) :
      P ∈ (oldCutIdeal f).minimalPrimes ∧ genericRow (separant f) ∉ P :=
    Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP).2
  have lift_mem (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves f) (g : GeoRow 3) :
      liftRow g ∈ graphCurve f P ↔ g ∈ P := by
    let _ : P.IsPrime := (retained P hP).1.isPrime
    change g ∈ (graphCurve f P).comap (rename Fin.castSucc).toRingHom ↔ g ∈ P
    rw [graphCurve_comap (retained P hP).2]
  have finite_cut (P : Ideal (GeoRow 3)) (hP : IsSectionCurve2276 top f P) {g : GeoRow 4}
      (hg : g ∉ graphCurve f P) :
      {z : EmbeddedPoint2276 top | z ∈ zeroLocus GeometricX (sectionIdeal2276 top f P) ∧
        eval (jetOfEmbedded2276 top z) g = 0}.Finite := by
    obtain ⟨G, hG⟩ := monomialMap_surjective lastExponents2276_single g
    have hnot : G ∉ sectionIdeal2276 top f P := by
      change (lastMap2276 top) G ∉ graphCurve f P; rwa [hG]
    obtain ⟨hdim, _⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hP.1 hnot (b := G.totalDegree) le_rfl
    rw [hP.2] at hdim
    have hn := Nat.eq_zero_of_le_zero hdim
    refine ((finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) _ hn).1).subset ?_
    intro z hz
    apply mem_zeroLocus_sup_span_singleton_iff.mpr
    refine ⟨hz.1, ?_⟩
    rw [← monomialPoint_jetOf_2276 hz.1, aeval_monomialPoint, hG, aeval_eq_eval]
    exact hz.2
  have mem_graph (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves f) {y : JetPoint}
      (hy : y ∈ zeroLocus GeometricX (graphCurve f P))
      (hs : eval y (liftRow (genericRow (separant f))) ≠ 0) : y ∈ graphLocus f P := by
    let x : Fin 3 → GeometricX := y ∘ Fin.castSucc
    have hs' : eval x (genericRow (separant f)) ≠ 0 := by simpa only [liftRow, eval_rename, x] using hs
    have hx : x ∈ regularLocus f P := by
      refine ⟨fun g hg => ?_, hs'⟩
      have h := hy (liftRow g) ((lift_mem P hP g).mpr hg)
      simpa only [aeval_eq_eval, liftRow, eval_rename, x] using h
    have hvan : graph f ∈ graphCurve f P := by rintro _ ⟨w, hw, rfl⟩; exact eval_graph_graphPoint hw.2
    have h := hy (graph f) hvan
    simp only [aeval_eq_eval, graph, map_add, map_mul, map_ofNat, eval_X, liftRow, eval_rename] at h
    refine ⟨x, hx, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.snoc_castSucc _ _ j) i
    rw [graphPoint, Fin.snoc_last, div_eq_iff (mul_ne_zero K1_13_5_4_2.three_ne_zero hs')]
    change -eval x (genericRow (K1_13_5.lowerTangent f)) = y 3 * (3 * eval x (genericRow (separant f)))
    linear_combination -h
  have exists_excl (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves f) (hCP : IsSectionCurve2276 top f P) :
      ∃ B : Finset (EmbeddedPoint2276 top),
        ∀ z ∈ zeroLocus GeometricX (sectionIdeal2276 top f P), z ∉ B →
          jetOfEmbedded2276 top z ∈ graphLocus f P ∧
          ∀ Q ∈ factorCurves f, P ≠ Q → jetOfEmbedded2276 top z ∉ graphLocus f Q := by
    have hbd : {z : EmbeddedPoint2276 top | z ∈ zeroLocus GeometricX (sectionIdeal2276 top f P) ∧
        jetOfEmbedded2276 top z ∉ graphLocus f P}.Finite := by
      have hsep : liftRow (genericRow (separant f)) ∉ graphCurve f P :=
        fun h => (retained P hP).2 ((lift_mem P hP _).mp h)
      refine (finite_cut P hCP hsep).subset fun z hz => ⟨hz.1, not_ne_iff.mp fun hs => hz.2 ?_⟩
      apply mem_graph P hP _ hs
      apply (monomialPoint_mem_zeroLocus_comap_iff lastExponents2276_single _ _).mp
      rw [monomialPoint_jetOf_2276 hz.1]; exact hz.1
    have hov (Q : Ideal (GeoRow 3)) (hQ : Q ∈ factorCurves f) (hne : P ≠ Q) :
        {z : EmbeddedPoint2276 top | z ∈ zeroLocus GeometricX (sectionIdeal2276 top f P) ∧
          jetOfEmbedded2276 top z ∈ graphLocus f Q}.Finite := by
      have h : ¬ Q ≤ P := Ideal.not_le_of_mem_minimalPrimes (retained Q hQ).1 (retained P hP).1 hne.symm
      obtain ⟨g, hgQ, hgP⟩ : ∃ g, g ∈ Q ∧ g ∉ P := by by_contra! hbad; exact h hbad
      refine (finite_cut P hCP (fun hg => hgP ((lift_mem P hP _).mp hg))).subset fun z hz => ⟨hz.1, ?_⟩
      obtain ⟨x, hx, he⟩ := hz.2; rw [← he, eval_liftRow_graphPoint]; exact hx.1 g hgQ
    let boundary := hbd.toFinset
    let overlap (Q : (factorCurves f).erase P) :=
      (hov Q.val (Finset.mem_of_mem_erase Q.property) (Finset.ne_of_mem_erase Q.property).symm).toFinset
    refine ⟨boundary ∪ Finset.univ.biUnion overlap, fun z hz hB => ⟨?_, ?_⟩⟩
    · by_contra hn; exact hB (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ⟨hz, hn⟩))
    · intro Q hQ hne hmeet
      let q : (factorCurves f).erase P := ⟨Q, Finset.mem_erase.mpr ⟨hne.symm, hQ⟩⟩
      exact hB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr ⟨hz, hmeet⟩⟩))
  have h1 := K1_13_5_4_2_2_1.proof
  have h2 := K1_13_5_4_2_2_2.proof
  have h3 := K1_13_5_4_2_2_3.proof
  let I (P : factorCurves f) := sectionIdeal2276 top f P.val
  obtain ⟨degreeBad, hdegreeBad⟩ := Classical.skolem.mp fun P : factorCurves f =>
    h1 GeometricX (lastExponents2276 top) (I P) (hC P.val P.property).1 (hC P.val P.property).2
  obtain ⟨separationBad, hseparationBad⟩ := Classical.skolem.mp fun P : factorCurves f =>
    h2 GeometricX (lastExponents2276 top) (I P) (hC P.val P.property).1 (hC P.val P.property).2
  let bad := Finset.univ.biUnion fun P => insert (separationBad P) (degreeBad P)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun V : bad => V.val) (by
    intro V
    obtain ⟨P, _, hV⟩ := Finset.mem_biUnion.mp V.property
    rcases Finset.mem_insert.mp hV with h | h
    · rw [h]; exact (hseparationBad P).1
    · exact (hdegreeBad P).1 _ h)
  have havoid (P : factorCurves f) (V : Submodule GeometricX (EmbeddedPoint2276 top))
      (hV : V ∈ insert (separationBad P) (degreeBad P)) : a ∉ V :=
    ha ⟨V, Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, hV⟩⟩
  have hdegree (P : factorCurves f) :=
    (hdegreeBad P).2 a (fun V hV => havoid P V (Finset.mem_insert_of_mem hV))
  obtain ⟨valueBad, hvalueBad⟩ := Classical.skolem.mp fun P : factorCurves f =>
    h3 GeometricX (lastExponents2276 top) (I P) (hC P.val P.property).1 a (hdegree P).1
      ((hseparationBad P).2 a (havoid P _ (Finset.mem_insert_self _ _)))
  obtain ⟨pointsBad, hpointsBad⟩ := Classical.skolem.mp fun P : factorCurves f =>
    exists_excl P.val P.property (hC P.val P.property)
  let value (z : EmbeddedPoint2276 top) := aeval z (linearForm a)
  let excludedValues := Finset.univ.biUnion fun P => valueBad P ∪ (pointsBad P).image value
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset excludedValues
  have hmiss (P : factorCurves f) : t ∉ valueBad P ∪ (pointsBad P).image value :=
    fun h => ht (Finset.mem_biUnion.mpr ⟨P, Finset.mem_univ _, h⟩)
  let L := linearForm a - MvPolynomial.C t
  let J (P : Ideal (GeoRow 3)) := fiberIdeal (sectionIdeal2276 top f P) a t
  have hcut (P) (hP : P ∈ factorCurves f) :
      (affineHilbertPolynomial (J P)).natDegree = 0 ∧
        affineDegree (J P) = sectionDegree2276 top f P := (hdegree ⟨P, hP⟩).2 t
  have hproper (P) (hP : P ∈ factorCurves f) : (lastMap2276 top) L ∉ graphCurve f P := by
    intro hmem
    have hL : L ∈ sectionIdeal2276 top f P := hmem
    have heq : J P = sectionIdeal2276 top f P :=
      sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hL)
    have hz := (hcut P hP).1; rw [heq, (hC P hP).2] at hz; omega
  have hfinite (P) (hP : P ∈ factorCurves f) : (zeroLocus GeometricX (J P)).Finite :=
    (finite_zeroLocus_and_ncard_le_affineDegree (K := GeometricX) _ (hcut P hP).1).1
  let points (P : Ideal (GeoRow 3)) : Finset JetPoint :=
    if hP : P ∈ factorCurves f then (hfinite P hP).toFinset.image (jetOfEmbedded2276 top) else ∅
  have hg (P) (hP : P ∈ factorCurves f) {z : EmbeddedPoint2276 top}
      (hz : z ∈ zeroLocus GeometricX (J P)) :
      jetOfEmbedded2276 top z ∈ graphLocus f P ∧
      (∀ Q ∈ factorCurves f, P ≠ Q → jetOfEmbedded2276 top z ∉ graphLocus f Q) := by
    obtain ⟨hzC, hzt⟩ := zeroLocus_fiber_iff.mp hz
    apply hpointsBad ⟨P, hP⟩ z hzC
    intro hbad; exact hmiss ⟨P, hP⟩ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hbad, hzt⟩))
  have hpoint (P) (hP : P ∈ factorCurves f) (y) (hy : y ∈ points P) :
      ∃ z ∈ zeroLocus GeometricX (J P), jetOfEmbedded2276 top z = y := by
    simp only [points, dite_eq_left hP] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨z, (Set.Finite.mem_toFinset _).mp hz, rfl⟩
  have hsupp : InLiftedBox ((lastMap2276 top) L) (lastBox2276 top) taylorLength := by
    have hz : (0 : Fin 4 →₀ ℕ) ∈ lastExponents2276 top := by
      change 0 + 0 + 0 ≤ (lastBox2276 top).b ∧ 0 + 2 * 0 ≤ (lastBox2276 top).j ∧
        0 ≤ (lastBox2276 top).t ∧ 0 ≤ taylorLength; simp
    have h := monomialMap_mem_restrictSupport_nsmul hz (totalDegree_hyperplane_le_one a t)
    rwa [one_nsmul] at h
  refine ⟨⟨(lastMap2276 top) L, hsupp, points, ?_, hproper, ?_, ?_⟩⟩
  · intro P hP
    have hrad := hvalueBad ⟨P, hP⟩ t (fun ht' => hmiss ⟨P, hP⟩ (Finset.mem_union_left _ ht'))
    have hinj : Set.InjOn (jetOfEmbedded2276 top) (zeroLocus GeometricX (J P)) := by
      intro x hx y hy hxy
      rw [← monomialPoint_jetOf_2276 (zeroLocus_fiber_iff.mp hx).1,
        ← monomialPoint_jetOf_2276 (zeroLocus_fiber_iff.mp hy).1, hxy]
    simp only [points, dite_eq_left hP]
    rw [Finset.card_image_of_injOn (by simpa using hinj), ← Set.ncard_eq_toFinset_card _ (hfinite P hP)]
    exact (ncard_eq_affineDegree_of_radical (J P) (hcut P hP).1 hrad).trans (hcut P hP).2
  · intro P hP y hy
    obtain ⟨z, hz, rfl⟩ := hpoint P hP y hy
    have hzC := (zeroLocus_fiber_iff.mp hz).1
    refine ⟨(hg P hP hz).1, ?_⟩
    have hev := (mem_zeroLocus_sup_span_singleton_iff.mp hz).2
    rw [← monomialPoint_jetOf_2276 hzC, aeval_monomialPoint, aeval_eq_eval] at hev
    exact hev
  · intro P hP Q hQ hne y hy
    obtain ⟨z, hz, rfl⟩ := hpoint P hP y hy
    exact (hg P hP hz).2 Q hQ hne

private theorem local_length_2276 {top : Fin 17} (f : Row 3) (hf : Irreducible f)
    (T : LiftedChart2276 top f) (L : GeoRow 4) (hL : ∀ P ∈ factorCurves f, L ∉ graphCurve f P)
    (P : Ideal (GeoRow 3)) (hP : P ∈ factorCurves f) (y : JetPoint)
    (hy : y ∈ graphLocus f P) (hLy : eval y L = 0) :
    let J := fourCutIdeal (liftRow (genericRow f)) (graph f) T.cut L
    pointIdeal y ∈ J.minimalPrimes ∧ componentLength f P ≤ pointLength J y := by
  let threeCut := graphIdeal f ⊔ Ideal.span {T.cut}
  let OldOpen := OpenRing (oldCutIdeal f) (sep f)
  let GraphOpen := OpenRing threeCut (liftedSep f)
  let oldMap := onOpen (oldCutIdeal f) (sep f)
  let graphMap := onOpen threeCut (liftedSep f)
  let newJet : OldOpen :=
    -oldMap (genericRow (K1_13_5.lowerTangent f)) *
      ↑(((three_isUnit (oldMap.comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit⁻¹)
  have newJet_eq : oldMap (genericRow (K1_13_5.lowerTangent f)) + 3 * newJet * oldMap (sep f) = 0 := by
    let a := oldMap (genericRow (K1_13_5.lowerTangent f))
    let s := oldMap (sep f)
    let u := ((three_isUnit (oldMap.comp C)).mul (onOpen_isUnit (oldCutIdeal f) (sep f))).unit
    have hu : (u : OldOpen) = 3 * s := IsUnit.unit_spec _
    change a + 3 * (-a * (↑u⁻¹ : OldOpen)) * s = 0
    calc
      _ = a + -a * ((↑u⁻¹ : OldOpen) * (u : OldOpen)) := by rw [hu]; ring
      _ = 0 := by simp
  let substitute : GeoRow 4 →+* OldOpen :=
    eval₂Hom (oldMap.comp C) (Fin.snoc (fun i => oldMap (MvPolynomial.X i)) newJet)
  have sub_lift (p : GeoRow 3) : substitute (liftRow p) = oldMap p := by
    rw [liftRow, eval₂Hom_rename, Fin.snoc_comp_castSucc]
    have h : eval₂Hom (oldMap.comp C) (fun i : Fin 3 => oldMap (MvPolynomial.X i)) = oldMap :=
      MvPolynomial.ringHom_ext (fun _ => by simp) (fun _ => by simp)
    rw [h]
  have sub_last : substitute (MvPolynomial.X (Fin.last 3)) = newJet := by
    rw [eval₂Hom_X']; exact Fin.snoc_last _ _
  have sub_graph : substitute (graph f) = 0 := by
    rw [graph, map_add, map_mul, map_mul, map_ofNat, sub_lift, sub_lift,
      show (3 : Fin 4) = Fin.last 3 from rfl, sub_last]
    exact newJet_eq
  have sub_kills : threeCut ≤ RingHom.ker substitute := by
    have hG : graphIdeal f ≤ RingHom.ker substitute := by
      rw [graphIdeal, Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.mem_ker]
      refine ⟨?_, sub_graph⟩
      rw [sub_lift]; exact onOpen_kills (Ideal.subset_span (by simp))
    have hs : IsUnit (substitute (liftedSep f)) := by rw [sub_lift]; exact onOpen_isUnit _ _
    refine sup_le hG ((Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ?_))
    apply (represents_vanish T.cut_represents _ hG hs).mpr
    rw [sub_lift]; exact onOpen_kills (Ideal.subset_span (by simp))
  let graphToOld : GraphOpen →+* OldOpen :=
    openLift _ _ substitute sub_kills (by rw [sub_lift]; exact onOpen_isUnit _ _)
  have hgt (b : GeoRow 4) : graphToOld (graphMap b) = substitute b := openLift_onOpen ..
  have oldToGraph_kills : oldCutIdeal f ≤ RingHom.ker (graphMap.comp (rename Fin.castSucc).toRingHom) := by
    let b := graphMap.comp (rename Fin.castSucc).toRingHom
    have hG : graphIdeal f ≤ RingHom.ker graphMap := fun u hu =>
      RingHom.mem_ker.mpr (onOpen_kills (show u ∈ threeCut from Ideal.mem_sup_left hu))
    change oldCutIdeal f ≤ RingHom.ker b
    rw [oldCutIdeal, Ideal.span_insert, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    refine ⟨hG (show liftRow (genericRow f) ∈ graphIdeal f from Ideal.subset_span (by simp)),
      RingHom.mem_ker.mpr ?_⟩
    exact (represents_vanish T.cut_represents _ hG (onOpen_isUnit _ _)).mp
      (onOpen_kills (show T.cut ∈ threeCut from Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  let oldToGraph : OldOpen →+* GraphOpen :=
    openLift _ _ (graphMap.comp (rename Fin.castSucc).toRingHom) oldToGraph_kills (onOpen_isUnit _ _)
  have hotg (a : GeoRow 3) : oldToGraph (oldMap a) = graphMap (liftRow a) := openLift_onOpen ..
  let gEquiv : OldOpen ≃+* GraphOpen := by
    refine RingEquiv.ofRingHom oldToGraph graphToOld ?_ ?_
    · apply onOpen_hom_ext
      have hcomp : graphToOld.comp graphMap = substitute := RingHom.ext hgt
      rw [RingHom.comp_assoc, RingHom.id_comp, hcomp]
      apply MvPolynomial.ringHom_ext
      · intro c
        change oldToGraph (substitute (MvPolynomial.C c)) = graphMap (MvPolynomial.C c)
        rw [show substitute (MvPolynomial.C c) = oldMap (MvPolynomial.C c) by simp [substitute]; rfl, hotg]
        simp [liftRow]
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hG : graphMap (graph f) = 0 := onOpen_kills (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
          have he := DFunLike.congr_arg oldToGraph newJet_eq
          rw [map_add, map_mul, map_mul, map_ofNat, map_zero, hotg, hotg] at he
          have h := graph_coord_unique f graphMap (onOpen_isUnit _ _) hG he
          change oldToGraph (substitute (MvPolynomial.X (Fin.last 3))) = graphMap (MvPolynomial.X (Fin.last 3))
          rw [sub_last]
          exact h.symm
        · change oldToGraph (substitute (MvPolynomial.X j.castSucc)) = graphMap (MvPolynomial.X j.castSucc)
          rw [show substitute (MvPolynomial.X j.castSucc) = oldMap (MvPolynomial.X j) by simp [substitute], hotg]
          simp [liftRow]
    · apply onOpen_hom_ext
      apply RingHom.ext
      intro a
      change graphToOld (oldToGraph (oldMap a)) = oldMap a
      rw [hotg, hgt, sub_lift]
  have hthreeLe {P' : Ideal (GeoRow 3)} (hP' : oldCutIdeal f ≤ P') : threeCut ≤ graphCurve f P' := by
    have hf' (x : Fin 3 → GeometricX) (hx : x ∈ regularLocus f P') : eval x (genericRow f) = 0 :=
      hx.1 _ (hP' (Ideal.subset_span (by simp)))
    apply sup_le
    · apply Ideal.span_le.mpr
      intro u hu z hz
      obtain ⟨x, hx, rfl⟩ := hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · simpa only [aeval_eq_eval, eval_liftRow_graphPoint] using hf' x hx
      · exact eval_graph_graphPoint hx.2
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      intro z hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact (eval_represents_iff T.cut_represents (hf' x hx) hx.2).mpr
        (hx.1 _ (hP' (Ideal.subset_span (by simp))))
  have prime_of_chart (Q : Ideal (GeoRow 4)) [Q.IsPrime] (hcut : threeCut ≤ Q) (hsep : liftedSep f ∉ Q) :
      let P' := Q.comap (rename Fin.castSucc).toRingHom
      oldCutIdeal f ≤ P' ∧ graphCurve f P' = Q := by
    let P' := Q.comap (rename Fin.castSucc).toRingHom
    let _ : P'.IsPrime := Ideal.comap_isPrime _ Q
    let F := FractionRing (GeoRow 4 ⧸ Q)
    let q : GeoRow 4 →+* F := (algebraMap (GeoRow 4 ⧸ Q) F).comp (Ideal.Quotient.mk Q)
    have hq (b : GeoRow 4) : q b = 0 ↔ b ∈ Q := by
      change algebraMap (GeoRow 4 ⧸ Q) F (Ideal.Quotient.mk Q b) = 0 ↔ b ∈ Q
      rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
    have hsq : q (liftedSep f) ≠ 0 := fun h => hsep ((hq _).mp h)
    let qOpen := openLift threeCut (liftedSep f) q
      (fun b hb => RingHom.mem_ker.mpr ((hq b).mpr (hcut hb))) (isUnit_iff_ne_zero.mpr hsq)
    have hqOpen (b : GeoRow 4) : qOpen (graphMap b) = q b := openLift_onOpen ..
    have hP' : oldCutIdeal f ≤ P' := by
      intro a ha; change liftRow a ∈ Q; apply (hq _).mp
      have heq : gEquiv (oldMap a) = graphMap (liftRow a) := hotg a
      rw [← hqOpen, ← heq, onOpen_kills ha, map_zero, map_zero]
    refine ⟨hP', SetLike.ext fun b => ?_⟩
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk (oldCutIdeal f) (sep f))
      (gEquiv.symm (graphMap b))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    change gEquiv.symm (graphMap b) * oldMap (sep f) ^ n = oldMap a at hc
    have hab : graphMap b * graphMap (liftedSep f) ^ n = graphMap (liftRow a) := by
      have h1 := congrArg gEquiv hc
      simp only [map_mul, map_pow, RingEquiv.apply_symm_apply] at h1
      change graphMap b * (oldToGraph (oldMap (sep f))) ^ n = oldToGraph (oldMap a) at h1
      rwa [hotg, hotg] at h1
    have hfrac := congrArg qOpen hab
    simp only [map_mul, map_pow, hqOpen] at hfrac
    have hQmem : b ∈ Q ↔ a ∈ P' := by
      change b ∈ Q ↔ liftRow a ∈ Q
      rw [← hq b, ← hq (liftRow a), ← hfrac, mul_eq_zero]
      simp only [pow_ne_zero n hsq, or_false]
    have hpoint (x : Fin 3 → GeometricX) (hx : x ∈ regularLocus f P') :
        eval (graphPoint f x) b * eval x (sep f) ^ n = eval x a := by
      have hs : eval (graphPoint f x) (liftedSep f) ≠ 0 := by rw [eval_liftRow_graphPoint]; exact hx.2
      have hkill : threeCut ≤ RingHom.ker (eval (graphPoint f x)) := fun g hg =>
        RingHom.mem_ker.mpr (hthreeLe hP' hg _ ⟨x, hx, rfl⟩)
      let w := openLift threeCut (liftedSep f) (eval (graphPoint f x)) hkill (isUnit_iff_ne_zero.mpr hs)
      have hw (g : GeoRow 4) : w (graphMap g) = eval (graphPoint f x) g := openLift_onOpen ..
      simpa only [map_mul, map_pow, hw, eval_liftRow_graphPoint] using congrArg w hab
    rw [hQmem, mem_iff_vanishes_regular (show sep f ∉ P' from hsep)]
    constructor
    · intro hb x hx; have hz : eval (graphPoint f x) b = 0 := hb _ ⟨x, hx, rfl⟩
      rw [← hpoint x hx, hz, zero_mul]
    · intro ha z hz; obtain ⟨x, hx, rfl⟩ := hz
      exact (mul_eq_zero.mp ((hpoint x hx).trans (ha x hx))).resolve_right (pow_ne_zero n hx.2)
  have graph_is_curve {P' : Ideal (GeoRow 3)} (hP' : P' ∈ factorCurves f) :
      (graphCurve f P').IsPrime ∧ (affineHilbertPolynomial (graphCurve f P')).natDegree = 1 := by
    obtain ⟨hm, hs⟩ := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP').2
    let _ : P'.IsPrime := hm.isPrime
    obtain ⟨hp, hdim⟩ := graph_dimension f P' hs
    exact ⟨hp, hdim.trans (Height2307LeadingLeading_1_2.component_dimension hf (mem_factorCurves.mp hP').1 (mem_factorCurves.mp hP').2)⟩
  have hJ : fourCutIdeal (liftRow (genericRow f)) (graph f) T.cut L = threeCut ⊔ Ideal.span {L} := by
    simp [fourCutIdeal, threeCut, graphIdeal, Ideal.span_insert, sup_assoc]
  dsimp only
  rw [hJ]
  have hisol : pointIdeal y ∈ (threeCut ⊔ Ideal.span {L}).minimalPrimes := by
    let m := pointIdeal y
    have hmsep : liftedSep f ∉ m := sep_notMem_point hy
    obtain ⟨hProper, hRet⟩ := mem_factorCurves.mp hP
    have hBm : threeCut ≤ m :=
      (hthreeLe (Ideal.mem_retainedMinimalPrimes.mp hRet).1.le).trans (graphCurve_le_point hy)
    have hmL : L ∈ m := (mem_vanishingIdeal_singleton_iff _ _).mpr hLy
    refine ⟨⟨inferInstance, sup_le hBm ((Ideal.span_singleton_le_iff_mem _).mpr hmL)⟩, ?_⟩
    intro Q hQ hQm
    let q := Q.comap (rename Fin.castSucc).toRingHom
    have hQsep : liftedSep f ∉ Q := fun h => hmsep (hQm h)
    let _ : Q.IsPrime := hQ.1
    let _ : q.IsPrime := hQ.1.comap _
    obtain ⟨hIq, hGQ⟩ := prime_of_chart Q (le_sup_left.trans hQ.2) hQsep
    obtain ⟨P', hP', hP'q⟩ := Ideal.exists_mem_retainedMinimalPrimes_le (Q := q) hIq hQsep
    have hP'f : P' ∈ factorCurves f := mem_factorCurves.mpr ⟨hProper, hP'⟩
    have hle : graphCurve f P' ≤ Q := by
      rw [← hGQ]
      exact vanishingIdeal_anti_mono (Set.image_mono fun _ hx => ⟨zeroLocus_anti_mono hP'q hx.1, hx.2⟩)
    obtain ⟨hp', hd⟩ := graph_is_curve hP'f
    have hcut := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
      hp' (hL P' hP'f) le_rfl).1
    rw [hd, Nat.sub_self] at hcut
    have hdeg := (natDegree_affineHilbertPolynomial_le_of_le (sup_le hle (le_sup_right.trans hQ.2))).trans hcut
    let _ : Module.Finite GeometricX (GeoRow 4 ⧸ Q) :=
      moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hfield : IsField (GeoRow 4 ⧸ Q) := isField_of_isIntegral_of_isField' (R := GeometricX) (Field.toIsField _)
    exact (Ideal.Quotient.maximal_of_isField Q hfield).eq_of_le (inferInstance : m.IsPrime).ne_top hQm |>.ge
  refine ⟨hisol, ?_⟩
  obtain ⟨hmin, hsep⟩ := Ideal.mem_retainedMinimalPrimes.mp (mem_factorCurves.mp hP).2
  let _ : P.IsPrime := hmin.isPrime
  let Q := graphCurve f P
  let _ : Q.IsPrime := (graph_is_curve hP).1
  have hQy : Q ≤ pointIdeal y := graphCurve_le_point hy
  have hLiftSep : liftedSep f ∉ Q := fun h => sep_notMem_point hy (hQy h)
  rw [componentLength, dite_eq_left hmin.isPrime]
  have hcol : Module.length (Localization.AtPrime P)
      (Localization.AtPrime P ⧸ (oldCutIdeal f).map (algebraMap (GeoRow 3) (Localization.AtPrime P))) =
      Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ threeCut.map (algebraMap (GeoRow 4) (Localization.AtPrime Q))) := by
    obtain ⟨q, hprime, hq⟩ := exists_open_prime (hthreeLe hmin.le) hLiftSep
    let _ : q.IsPrime := hprime
    let p := q.comap gEquiv.toRingHom
    let _ : p.IsPrime := Ideal.comap_isPrime _ q
    have hp : p.comap oldMap = P := by
      ext b
      change gEquiv (oldMap b) ∈ q ↔ b ∈ P
      change oldToGraph (oldMap b) ∈ q ↔ b ∈ P
      rw [hotg]
      change liftRow b ∈ q.comap graphMap ↔ b ∈ P
      rw [hq]
      change b ∈ Q.comap (rename Fin.castSucc).toRingHom ↔ b ∈ P
      rw [graphCurve_comap hsep]
    exact colength_eq_of_quotient_equiv
      ((openAtPrimeEquivQuotient p hp).symm.trans
        ((Localization.localRingEquiv p q gEquiv rfl).trans (openAtPrimeEquivQuotient q hq)))
  rw [hcol]
  exact length_atPrime_le_length_principalCut hQy ((mem_vanishingIdeal_singleton_iff _ _).mpr hLy) (hL P hP)

/-! ### Mixed Volume Formula for `lowBox2276 = ⟨146, 61, 30⟩` -/

private def boxShape2276 (top : Fin 17) : Fin 4 → Shape :=
  ![lowBox2276, graphBox2276 top, liftedBox2276 top (taylorLength + 1), lastBox2276 top]
private def boxHeight2276 : Fin 4 → ℕ := ![0, 1, taylorLength - 1, taylorLength]
private abbrev baseShape2276 (top : Fin 17) (S : Finset (Fin 4)) : Shape :=
  sumShape S (boxShape2276 top)
private def baseHeight2276 (S : Finset (Fin 4)) : ℕ := ∑ i ∈ S, boxHeight2276 i

private theorem box_chamber_2276 {top : Fin 17} (i : Fin 4) : Chamber ((boxShape2276 top) i) := by
  fin_cases top <;> fin_cases i <;> exact ⟨by decide, by decide⟩

private theorem mem_shifted_2276 {P : Set ExponentSpace} (h0 : 0 ∈ P)
    (hsub : P ⊆ capBody lowBox2276 0) {s : Shape} {h : ℕ} {t : ℝ} {x : ExponentSpace} :
    x ∈ shiftedCap P s h t ↔ x 3 ∈ Icc 0 (h : ℝ) ∧
      ∀ i, form i x ≤ bounds s i + t * support P i := by
  rw [shiftedCap, mem_realCap]
  have hlow (i : Fin 6) (hi : 3 ≤ i.val) : support P i = 0 := by
    have hzero : (0 : ℝ) ∈ form i '' P := ⟨0, h0, map_zero _⟩
    have hub : 0 ∈ upperBounds (form i '' P) := by
      rintro _ ⟨p, hp, rfl⟩
      have hn := (hsub hp).1
      fin_cases i <;> norm_num at hi
      all_goals simpa [form_apply] using hn _
    exact le_antisymm (csSup_le ⟨0, hzero⟩ hub) (le_csSup ⟨0, hub⟩ hzero)
  refine and_congr_right (fun _ => forall_congr' (fun i => ?_))
  fin_cases i
  · simp [bounds, K1_13_5_4_2_5_2_2.support, totalSupport, form_fun]
  · simp [bounds, K1_13_5_4_2_5_2_2.support, indexSupport, form_fun]
  · simp [bounds, K1_13_5_4_2_5_2_2.support, topSupport, form_fun]
  all_goals rw [hlow _ (by decide)]; simp [bounds]

private theorem form_bounded_2276 {P : Set ExponentSpace} (hsub : P ⊆ capBody lowBox2276 0)
    {x : ExponentSpace} (hx : x ∈ P) (i : Fin 6) : |form i x| ≤ 292 := by
  have hp := hsub hx
  have h0 := hp.1 0; have h1 := hp.1 1; have h2 := hp.1 2
  have hb := hp.2.1
  change x 0 + x 1 + x 2 ≤ (lowBox2276.b : ℝ) at hb
  norm_num [lowBox2276] at hb
  rw [abs_le, form_apply]
  fin_cases i <;> simp <;> constructor <;> linarith

private theorem shiftedCap_error_2276 {P : Set ExponentSpace} (hP : FirstBody P)
    (hsub : P ⊆ capBody lowBox2276 0) (s : Shape) (h : ℕ) (htop : 0 < s.t) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ),
      0 ≤ (volume (shiftedCap P s h t)).toReal - (volume (t • P + capBody s h)).toReal ∧
      (volume (shiftedCap P s h t)).toReal - (volume (t • P + capBody s h)).toReal ≤ K * t ^ 2 := by
  have hc : IsCompact P := by obtain ⟨v, hv, rfl⟩ := hP.polytope; exact hv.isCompact_convexHull ℝ
  choose pt hpt heq hmax using support_attains hc hP.zero_mem
  have hsup (i : Fin 6) : support P i ≤ 292 :=
    (heq i).symm.trans_le ((le_abs_self _).trans (form_bounded_2276 hsub (hpt i) i))
  let R : ℝ := (s.b : ℝ) + (h : ℝ) + 292
  let coeff (p : Pair) : ℝ := |(slabMatrix p).det⁻¹| * 4 * R ^ 2 * 292 ^ 2
  have hR : 0 ≤ R := by positivity
  refine ⟨∑ p, coeff p, ?_⟩
  have htop' : (0 : ℝ) < (s.t : ℝ) := by exact_mod_cast htop
  have hsmall : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), t < (s.t : ℝ) / 292 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos htop' (by norm_num : (0 : ℝ) < 292)))
  have hone : ∀ᶠ t : ℝ in 𝓝[Set.Ioi 0] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hone, hsmall]
      with t ht ht1 hts
  have ht' : 0 < t := ht
  let e : ℝ := t * 292
  have he : 0 ≤ e := by positivity
  let S := shiftedCap P s h t
  let C := t • P + capBody s h
  let E := fun p : Pair => slabRegion (bounds s) R e p
  have hCS : C ⊆ S := by
    rintro x hx
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_add.mp hx
    obtain ⟨y, hy, hwy⟩ := mem_smul_set.mp hw
    subst w
    have hz' := mem_realCap.mp (show z ∈ realCap s.b s.j s.t h from hz)
    refine (mem_shifted_2276 hP.zero_mem hsub).mpr ⟨?_, fun i => ?_⟩
    · simpa [Pi.add_apply, Pi.smul_apply, hP.zero_height y hy] using hz'.1
    · rw [map_add, map_smul, smul_eq_mul]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hmax i y hy) ht'.le) (hz'.2 i)).trans_eq (add_comm _ _)
  have hcube : S ⊆ Icc (0 : ExponentSpace) (fun _ => R) := by
    intro x hx
    obtain ⟨hn, hb, _, _, hh⟩ := (show x ∈ realCap _ _ _ _ from hx)
    have htotal : totalSupport P = K1_13_5_4_2_5_2_2.support P 0 := by simp [totalSupport, K1_13_5_4_2_5_2_2.support, form_fun]
    have hbx : x 0 + x 1 + x 2 ≤ (s.b : ℝ) + t * 292 := by
      rw [htotal] at hb
      exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hsup 0) ht'.le) _)
    refine ⟨hn, fun i => ?_⟩
    have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
    have hH : 0 ≤ (h : ℝ) := by positivity
    have hB : 0 ≤ (s.b : ℝ) := by positivity
    fin_cases i <;> dsimp [R] <;> linarith
  have hcover : S ⊆ C ∪ ⋃ p, E p := by
    intro x hx
    by_cases hxc : x ∈ C
    · exact Or.inl hxc
    have hb := (mem_shifted_2276 hP.zero_mem hsub).mp hx
    have hbase : x ∉ capBody s h := fun h =>
      hxc (mem_add.mpr ⟨0, ⟨0, hP.zero_mem, smul_zero _⟩, x, h, zero_add _⟩)
    have hviol : ¬ ∀ i, form i x ≤ bounds s i := fun h => hbase (mem_realCap.mpr ⟨hb.1, h⟩)
    push Not at hviol; obtain ⟨i, hi⟩ := hviol
    let y := x - t • pt i
    have hyh : y 3 ∈ Icc 0 (h : ℝ) := by
      simpa [y, Pi.sub_apply, Pi.smul_apply, hP.zero_height _ (hpt i)] using hb.1
    have hy : y ∉ capBody s h := fun h =>
      hxc (mem_add.mpr ⟨t • pt i, ⟨pt i, hpt i, rfl⟩, y, h, by dsimp [y]; abel⟩)
    have hother : ¬ ∀ j, form j y ≤ bounds s j := fun h => hy (mem_realCap.mpr ⟨hyh, h⟩)
    push Not at hother; obtain ⟨j, hj⟩ := hother
    have hshift (k : Fin 6) : form k y = form k x - t * form k (pt i) := by simp [y, smul_eq_mul]
    have hji : i ≠ j := by rintro rfl; rw [hshift, heq] at hj; linarith [hb.2 i]
    have hlo : bounds s j - e ≤ form j x := by
      have h := (abs_le.mp (form_bounded_2276 hsub (hpt i) j)).1
      rw [hshift] at hj; dsimp [e]; linarith [mul_le_mul_of_nonneg_left h ht'.le]
    have hhi (k : Fin 6) : form k x ≤ bounds s k + e :=
      (hb.2 k).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hsup k) ht'.le) _)
    have hpar : nonparallel (i, j) := by
      refine ⟨?_, hji, ?_⟩
      · have hn : ∀ k : Fin 4, 0 ≤ x k := (hcube hx).1
        fin_cases i <;> norm_num [bounds, form_apply] at hi ⊢
        · exact (not_lt_of_ge (hn 0)) hi
        · exact (not_lt_of_ge (hn 1)) hi
        · exact (not_lt_of_ge (hn 2)) hi
      · by_contra hn; push Not at hn; obtain ⟨rfl, rfl⟩ := hn
        simp [bounds, form_apply] at hi hlo
        linarith [show e < (s.t : ℝ) from (lt_div_iff₀ (by norm_num : (0 : ℝ) < 292)).mp hts]
    refine Or.inr (mem_iUnion.mpr ⟨(i, j), ?_⟩)
    change x ∈ slabRegion _ _ _ _
    simp only [slabRegion, hpar, ↓reduceIte, Set.mem_preimage, slabMap_apply, Set.mem_Icc]
    have hxl := (hcube hx).1; have hxu := (hcube hx).2
    constructor <;> intro k <;> fin_cases k
    · exact (sub_le_self _ he).trans hi.le
    · exact hlo
    · simpa using hxl (remaining (i, j))
    · simpa using hxl 3
    · exact hhi i
    · exact hhi j
    · simpa using hxu (remaining (i, j))
    · simpa using hxu 3
  have hevol : volume (⋃ p, E p) ≤ ENNReal.ofReal ((∑ p, coeff p) * t ^ 2) := calc
    _ ≤ ∑ p, volume (E p) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ p, ENNReal.ofReal (coeff p * t ^ 2) := Finset.sum_le_sum fun p _ => by
      have h := volume_slabRegion (bounds s) hR he p; convert h using 2; dsimp [coeff, e]; ring
    _ = _ := by rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
  have hS : volume S ≠ ∞ := measure_ne_top_of_subset hcube isCompact_Icc.measure_ne_top
  have hC : volume C ≠ ∞ := measure_ne_top_of_subset hCS hS
  have hevol' : volume S ≤ volume C + ENNReal.ofReal ((∑ p, coeff p) * t ^ 2) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_right hevol _))
  refine ⟨sub_nonneg.mpr (ENNReal.toReal_mono hS (measure_mono hCS)), ?_⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hC, ENNReal.ofReal_ne_top⟩) hevol'
  rw [ENNReal.toReal_add hC ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
  exact sub_le_iff_le_add'.mpr h

private theorem variation_eq_2276 {top : Fin 17} (P : Set ExponentSpace) (hP : FirstBody P)
    (hsub : P ⊆ capBody lowBox2276 0) :
    lastMixedVolume2276 top P =
      ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) *
        capFirstVariation (baseShape2276 top S) (baseHeight2276 S)
          (totalSupport P) (indexSupport P) (topSupport P) := by
  let base (S : Finset (Fin 4)) : Set ExponentSpace := capBody (baseShape2276 top S) (baseHeight2276 S)
  let slots (Q : Set ExponentSpace) : Fin 4 → Set ExponentSpace :=
    Function.update (fun i => capBody ((boxShape2276 top) i) (boxHeight2276 i)) 0 Q
  have mixed_eq (Q : Set ExponentSpace) : lastMixedVolume2276 top Q = mixedVolume4 (slots Q) := by
    unfold lastMixedVolume2276; congr 1; funext i; fin_cases i <;> rfl
  have slots_ne (i : Fin 4) : 0 ∈ slots P i := by
    by_cases hi : i = 0
    · simpa [slots, hi] using hP.zero_mem
    · simp [slots, Function.update_of_ne hi, capBody]
  have vol_poly : ∃ p : MvPolynomial (Fin 4) ℝ, p.IsHomogeneous 4 ∧
      ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → p.eval w = (volume (∑ i, w i • slots P i)).toReal := by
    classical
    have hslot (i : Fin 4) : ∃ v : Finset ExponentSpace, slots P i = convexHull ℝ (v : Set ExponentSpace) := by
      by_cases hi : i = 0
      · subst i; obtain ⟨s, hs, hr⟩ := hP.polytope; exact ⟨hs.toFinset, by simpa [slots] using hr⟩
      · dsimp only [slots]; rw [Function.update_of_ne hi]; exact cap_polytope _ _ (box_chamber_2276 i)
    choose v hv using hslot
    obtain ⟨p, hp, he⟩ := positivePolynomial K1_13_5_4_2_5_2_1_1.proof
      K1_13_5_4_2_5_2_1_2.proof (slots P) v hv
    refine ⟨p, hp, closedOrthant (slots P) ?_ slots_ne ?_ p he⟩
    · intro i; rw [hv i]; exact convex_convexHull _ _
    · intro w; rw [← labelHull_eq (slots P) v hv w]; exact (Set.finite_range _).isCompact_convexHull ℝ
  have mixed_scale (t : ℝ) (ht : 0 ≤ t) : lastMixedVolume2276 top (t • P) = t * lastMixedVolume2276 top P := by
    obtain ⟨p, hp, heval⟩ := vol_poly
    have hw (s : ℝ) (hs : 0 ≤ s) (S : Finset (Fin 4)) (i : Fin 4) : 0 ≤ weights s S i := by
      unfold weights; apply ite_nonneg _ (le_refl (0 : ℝ))
      fin_cases i
      · exact hs
      all_goals exact zero_le_one
    have hpol (s : ℝ) (hs : 0 ≤ s) (S : Finset (Fin 4)) :
        p.eval (weights s S) = (volume (∑ i ∈ S, slots (s • P) i)).toReal := by
      rw [heval _ (hw s hs S)]
      congr 2
      calc
        _ = ∑ i ∈ S, (![s, 1, 1, 1] : Fin 4 → ℝ) i • slots P i := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · exact Finset.sum_congr rfl fun i hi => by simp [weights, hi]
          · intro i _ hi; simp [weights, hi, Set.zero_smul_set (Set.nonempty_of_mem (slots_ne i))]
        _ = _ := Finset.sum_congr rfl fun i _ => by fin_cases i <;> simp [slots]
    simpa only [mixed_eq, mixedVolume4, hpol _ ht, hpol 1 zero_le_one, one_smul] using polar_linear p hp t
  have sum_slots {S : Finset (Fin 4)} (h0 : 0 ∉ S) : (∑ i ∈ S, slots P i) = base S := by
    change _ = capBody (sumShape S (boxShape2276 top)) (∑ i ∈ S, boxHeight2276 i)
    rw [← sum_capBody _ _ _ box_chamber_2276]
    exact Finset.sum_congr rfl fun i hi => by
      have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
      simp [slots, Function.update_of_ne hne]
  have mixed_inc (t : ℝ) : lastMixedVolume2276 top (t • P) =
      ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) *
        ((volume (t • P + base S)).toReal - (volume (base S)).toReal) := by
    rw [mixed_eq, mixedVolume4, univ_eq_insert, Finset.sum_powerset_insert zero_notMem_rest,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hsub' := Finset.mem_powerset.mp hS
    have h0 : (0 : Fin 4) ∉ S := fun h => zero_notMem_rest (hsub' h)
    have hs : S.card ≤ 3 := (Finset.card_le_card hsub').trans (by decide)
    have hsum' : (∑ i ∈ S, slots (t • P) i) = base S := by
      rw [← sum_slots h0]
      exact Finset.sum_congr rfl fun i hi => by
        have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
        simp [slots, Function.update_of_ne hne]
    rw [Finset.sum_insert h0, Finset.card_insert_of_notMem h0, hsum',
      show slots (t • P) 0 = t • P by simp [slots],
      show 4 - S.card = (3 - S.card) + 1 by omega, show 4 - (S.card + 1) = 3 - S.card by omega, pow_succ]
    ring
  have tendsto_q {S : Finset (Fin 4)} (_hS : S ⊆ rest) :
      Tendsto (volumeQuotient P (base S)) (𝓝[Set.Ioi 0] (0 : ℝ))
        (𝓝 (capFirstVariation (baseShape2276 top S) (baseHeight2276 S)
          (totalSupport P) (indexSupport P) (topSupport P))) := by
    by_cases he : S = ∅
    · subst S
      have h0 : volumeQuotient P (base ∅) = fun _ : ℝ => 0 := funext fun t => by
        have hbase : base ∅ = 0 := by simp [base, sumShape, baseHeight2276, capBody_zero]
        have hPz : volume (t • P) = 0 := volume_zero_height fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx; simp [Pi.smul_apply, hP.zero_height y hy]
        rw [volumeQuotient, hbase, add_zero, hPz, show (0 : Set ExponentSpace) = {0} by rfl]; simp
      rw [h0]; simp [capFirstVariation, sumShape, baseHeight2276]
    · have hn := Finset.nonempty_iff_ne_empty.mpr he
      have hch := sumChamber S (boxShape2276 top) box_chamber_2276
      have hjb : (baseShape2276 top S).j < (baseShape2276 top S).b :=
        Finset.sum_lt_sum_of_nonempty hn (fun i _ => by fin_cases top <;> fin_cases i <;> decide)
      have htp : 0 < (baseShape2276 top S).t :=
        Finset.sum_pos (fun i _ => by fin_cases top <;> fin_cases i <;> decide) hn
      obtain ⟨K, hK⟩ := shiftedCap_error_2276 hP hsub (baseShape2276 top S) (baseHeight2276 S) htp
      let f := fun t : ℝ =>
        ((volume (shiftedCap P (baseShape2276 top S) (baseHeight2276 S) t)).toReal -
          (volume (base S)).toReal) / t
      have hupper := shiftedCap_tendsto P (baseShape2276 top S) (baseHeight2276 S) hch hjb htp
      have hzero : Tendsto (fun t : ℝ => K * t) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := by
        have hid : Tendsto (fun t : ℝ => t) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hid.const_mul K
      have hlower : Tendsto (fun t => f t - K * t) (𝓝[Set.Ioi 0] (0 : ℝ))
          (𝓝 (capFirstVariation (baseShape2276 top S) (baseHeight2276 S)
            (totalSupport P) (indexSupport P) (topSupport P))) := by simpa using hupper.sub hzero
      apply hlower.squeeze' hupper
      · filter_upwards [hK, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht htpos
        have hpos : 0 < t := htpos
        have he' := (div_le_iff₀ hpos).mpr (show _ ≤ K * t * t by simpa only [pow_two, mul_assoc] using ht.2)
        have hd : f t - volumeQuotient P (base S) t =
            ((volume (shiftedCap P (baseShape2276 top S) (baseHeight2276 S) t)).toReal -
              (volume (t • P + base S)).toReal) / t := by
          unfold f volumeQuotient; rw [← sub_div]; congr 1; ring
        linarith
      · filter_upwards [hK, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht htpos
        have hpos : 0 < t := htpos
        exact div_le_div_of_nonneg_right (by linarith [ht.1]) hpos.le
  have hlim := tendsto_finsetSum rest.powerset (fun S hS =>
    (tendsto_q (Finset.mem_powerset.mp hS)).const_mul ((-1 : ℝ) ^ (3 - S.card)))
  have heq : (fun _ : ℝ => lastMixedVolume2276 top P) =ᶠ[𝓝[Set.Ioi 0] (0 : ℝ)]
      (fun t : ℝ => ∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) * volumeQuotient P (base S) t) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
    have ht' : 0 < t := ht
    have hquot : lastMixedVolume2276 top (t • P) / t = lastMixedVolume2276 top P := by
      rw [mixed_scale t ht'.le]; exact mul_div_cancel_left₀ _ ht'.ne'
    calc
      lastMixedVolume2276 top P = lastMixedVolume2276 top (t • P) / t := hquot.symm
      _ = _ := by simp only [mixed_inc, Finset.sum_div, volumeQuotient, mul_div_assoc]
  exact tendsto_const_nhds_iff.mp (hlim.congr' heq.symm)

private def coefficients2276 (s : Shape) (h : ℕ) : ℕ × ℕ × ℕ :=
  (2 * h * s.t * (s.j - s.t), h * s.t * (2 * (s.b - s.j) + s.t), h * (s.j - 2 * s.t) * (2 * s.b - s.j))
private def row2276 (top : Fin 17) (S : Finset (Fin 4)) : ℕ × ℕ × ℕ :=
  coefficients2276 (baseShape2276 top S) (baseHeight2276 S)
private def alternate2276 {A : Type*} [AddGroup A] (F : Finset (Fin 4) → A) : A :=
  F (insert 1 (insert 2 (insert 3 ∅))) -
    F (insert 1 (insert 2 ∅)) - F (insert 1 (insert 3 ∅)) - F (insert 2 (insert 3 ∅)) +
    F (insert 1 ∅) + F (insert 2 ∅) + F (insert 3 ∅) - F ∅
private def coordinate2276 (x : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![x.1, x.2.1, x.2.2]

private theorem mixed_receipt_2276 (top : Fin 17) (i : Fin 3) :
    alternate2276 (fun S => (coordinate2276 (row2276 top S) i : ℤ)) =
      2 * (coordinate2276 (mixedCoefficients2276 top) i : ℤ) := by
  fin_cases top <;> fin_cases i <;> decide

private theorem mixed_formula_2276 {top : Fin 17} (P : Set ExponentSpace) (hP : FirstBody P)
    (hsub : P ⊆ capBody lowBox2276 0) :
    lastMixedVolume2276 top P = (mixedCoefficients2276 top).1 * totalSupport P +
      (mixedCoefficients2276 top).2.1 * indexSupport P + (mixedCoefficients2276 top).2.2 * topSupport P := by
  rw [variation_eq_2276 P hP hsub]
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  generalize totalSupport P = B; generalize indexSupport P = J; generalize topSupport P = T
  rw [Finset.mul_sum]
  have htw (S : Finset (Fin 4)) :
      2 * capFirstVariation (baseShape2276 top S) (baseHeight2276 S) B J T =
        (row2276 top S).1 * B + (row2276 top S).2.1 * J + (row2276 top S).2.2 * T := by
    have hs := sumChamber S (boxShape2276 top) box_chamber_2276
    have hB : (baseShape2276 top S).j ≤ (baseShape2276 top S).b := hs.1
    have hJ : 2 * (baseShape2276 top S).t ≤ (baseShape2276 top S).j := hs.2
    have ht : (baseShape2276 top S).t ≤ (baseShape2276 top S).j := by omega
    have hb : (baseShape2276 top S).j ≤ 2 * (baseShape2276 top S).b := by omega
    simp only [capFirstVariation, row2276, coefficients2276, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_sub hB, Nat.cast_sub hJ, Nat.cast_sub ht, Nat.cast_sub hb]
    ring
  simp_rw [mul_left_comm (2 : ℝ), htw]
  have halt (F : Finset (Fin 4) → ℝ) :
      (∑ S ∈ rest.powerset, (-1 : ℝ) ^ (3 - S.card) * F S) = alternate2276 F := by
    unfold rest alternate2276
    simp only [
      Finset.sum_powerset_insert (a := (1 : Fin 4)) (s := insert 2 (insert 3 ∅)) (by decide),
      Finset.sum_powerset_insert (a := (2 : Fin 4)) (s := insert 3 ∅) (by decide),
      Finset.sum_powerset_insert (a := (3 : Fin 4)) (s := ∅) (by decide),
      Finset.powerset_empty, Finset.sum_singleton]
    norm_num [Finset.card_insert_of_notMem, Finset.mem_insert]; ring
  rw [halt]
  have hc (i : Fin 3) :
      alternate2276 (fun S => (coordinate2276 (row2276 top S) i : ℝ)) =
        2 * (coordinate2276 (mixedCoefficients2276 top) i : ℝ) := by
    have h := mixed_receipt_2276 top i
    unfold alternate2276 at h ⊢
    have hr := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at hr; exact hr
  have hB := hc 0; have hJ := hc 1; have hT := hc 2
  change alternate2276 (fun S => ((row2276 top S).1 : ℝ)) = 2 * ((mixedCoefficients2276 top).1 : ℝ) at hB
  change alternate2276 (fun S => ((row2276 top S).2.1 : ℝ)) = 2 * ((mixedCoefficients2276 top).2.1 : ℝ) at hJ
  change alternate2276 (fun S => ((row2276 top S).2.2 : ℝ)) = 2 * ((mixedCoefficients2276 top).2.2 : ℝ) at hT
  unfold alternate2276 at hB hJ hT ⊢
  linear_combination B * hB + J * hJ + T * hT

private theorem mixed_budget_bound_2276 {top : Fin 17} (n : ℕ) (f : Fin n → Row 3)
    (hf : SecondFactors2276 top f) :
    (∑ i, lastMixedVolume2276 top (downBody (liftRow (genericRow (f i))))) ≤
      (mixedBudget2276 top : ℝ) := by
  have sum_sub (S : Finset (Fin n)) (a : Shape)
      (ht : (∑ i, (f i).totalDegree) ≤ a.b) (hj : (∑ i, indexDegree (f i)) ≤ a.j)
      (htop : (∑ i, (f i).degreeOf 2) ≤ a.t) :
      (∑ i ∈ S, downBody (liftRow (genericRow (f i)))) ⊆ capBody a 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (Set.mem_finsetSum S _ x).mp hx
    have hb (i : Fin n) (hi : i ∈ S) : y i ∈ capBody (rowShape (f i)) 0 :=
      downBody_subset (row_support (f i)) (hy hi)
    have cap (degree : Fin n → ℕ) (b : ℕ) (h : (∑ i, degree i) ≤ b) :
        (∑ i ∈ S, (degree i : ℝ)) ≤ b := by
      rw [← Nat.cast_sum, Nat.cast_le]
      exact (Finset.sum_le_sum_of_subset (Finset.subset_univ S)).trans h
    simp only [capBody, Set.mem_ofPred_eq, Finset.sum_apply]
    refine ⟨fun j => Finset.sum_nonneg (fun i hi => (hb i hi).1 j), ?_, ?_, ?_, ?_⟩
    · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum (fun i hi => (hb i hi).2.1)).trans (cap _ _ ht)
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum (fun i hi => (hb i hi).2.2.1)).trans (cap _ _ hj)
    · exact (Finset.sum_le_sum (fun i hi => (hb i hi).2.2.2.1)).trans (cap _ _ htop)
    · rw [Nat.cast_zero]; exact Finset.sum_nonpos (fun i hi => by simpa using (hb i hi).2.2.2.2)
  have supp_add {P Q : Set ExponentSpace} (hP : FirstBody P) (hQ : FirstBody Q)
      (L : ExponentSpace → ℝ) (hL : Continuous L) (ha : ∀ x y, L (x + y) = L x + L y) :
      sSup (L '' (P + Q)) = sSup (L '' P) + sSup (L '' Q) := by
    let ℓ := AddMonoidHom.mk' L ha
    change sSup (ℓ '' (P + Q)) = _
    have bounded {U : Set ExponentSpace} (hU : FirstBody U) : BddAbove (L '' U) := by
      obtain ⟨v, hv, rfl⟩ := hU.polytope; exact (hv.isCompact_convexHull ℝ).bddAbove_image hL.continuousOn
    rw [Set.image_add ℓ]
    exact csSup_add ((Set.nonempty_of_mem hP.zero_mem).image L) (bounded hP)
      ((Set.nonempty_of_mem hQ.zero_mem).image L) (bounded hQ)
  let P (i : Fin n) := downBody (liftRow (genericRow (f i)))
  have hP (i : Fin n) : FirstBody (P i) := firstBody_row (hf.irreducible i).ne_zero
  have hB₀ : (∑ i, (f i).totalDegree) ≤ lowBox2276.b := hf.total.trans (by fin_cases top <;> decide)
  have hJ₀ : (∑ i, indexDegree (f i)) ≤ lowBox2276.j := hf.index.trans (by fin_cases top <;> decide)
  have hT₀ : (∑ i, (f i).degreeOf 2) ≤ lowBox2276.t := hf.coordinate.trans (by fin_cases top <;> decide)
  have hs (S : Finset (Fin n)) : (∑ i ∈ S, P i) ⊆ capBody lowBox2276 0 := sum_sub S lowBox2276 hB₀ hJ₀ hT₀
  have hsum_ind : ∀ S : Finset (Fin n),
      FirstBody (∑ i ∈ S, P i) ∧ (∑ i ∈ S, lastMixedVolume2276 top (P i)) = lastMixedVolume2276 top (∑ i ∈ S, P i) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨firstBody_zero, ?_⟩
      have hz : (0 : Set ExponentSpace) ⊆ capBody lowBox2276 0 := by simpa using hs ∅
      rw [mixed_formula_2276 _ firstBody_zero hz]
      simp [totalSupport, indexSupport, topSupport, show (0 : Set ExponentSpace) = {0} from rfl]
    | @insert i S hi ih =>
      let Q := ∑ j ∈ S, P j
      have hPi : P i ⊆ capBody lowBox2276 0 := by simpa using hs {i}
      have hPQ : P i + Q ⊆ capBody lowBox2276 0 := by simpa only [Q, Finset.sum_insert hi] using hs (insert i S)
      have hbody := (hP i).add ih.1
      simp only [Finset.sum_insert hi, ih.2]
      refine ⟨hbody, ?_⟩
      rw [mixed_formula_2276 (P i) (hP i) hPi, mixed_formula_2276 Q ih.1 (hs S),
        mixed_formula_2276 _ hbody hPQ]
      have hB : totalSupport (P i + Q) = totalSupport (P i) + totalSupport Q :=
        supp_add (hP i) ih.1 _ (by fun_prop) (fun x y => by simp only [Pi.add_apply]; ring)
      have hJ : indexSupport (P i + Q) = indexSupport (P i) + indexSupport Q :=
        supp_add (hP i) ih.1 _ (by fun_prop) (fun x y => by simp only [Pi.add_apply]; ring)
      have hT : topSupport (P i + Q) = topSupport (P i) + topSupport Q :=
        supp_add (hP i) ih.1 _ (by fun_prop) (fun _ _ => rfl)
      rw [hB, hJ, hT]; ring
  obtain ⟨hbody, hsum⟩ := hsum_ind Finset.univ
  have hpeq : (mixedCoefficients2276 top).1 * (lowerWidth2276 top : ℝ) +
      (mixedCoefficients2276 top).2.1 * (lowerIndex2276 top : ℝ) +
      (mixedCoefficients2276 top).2.2 * (lowerTop2276 top : ℝ) = (mixedBudget2276 top : ℝ) := by
    unfold mixedBudget2276; rcases h : mixedCoefficients2276 top with ⟨b, j, r⟩; simp only [Nat.cast_add, Nat.cast_mul]
  rw [hsum, mixed_formula_2276 _ hbody (hs _), ← hpeq]
  let bds : Shape := ⟨lowerWidth2276 top, lowerIndex2276 top, lowerTop2276 top⟩
  have hsT : (∑ i, P i) ⊆ capBody bds 0 := sum_sub _ bds hf.total hf.index hf.coordinate
  have sbd (L : ExponentSpace → ℝ) {x : ℝ} (hx : ∀ p ∈ ∑ i, P i, L p ≤ x) :
      sSup (L '' (∑ i, P i)) ≤ x :=
    csSup_le ((Set.nonempty_of_mem hbody.zero_mem).image L) (by rintro _ ⟨p, hp, rfl⟩; exact hx p hp)
  have hB : totalSupport (∑ i, P i) ≤ (lowerWidth2276 top : ℝ) := sbd _ (fun _ hx => (hsT hx).2.1)
  have hJ : indexSupport (∑ i, P i) ≤ (lowerIndex2276 top : ℝ) := sbd _ (fun _ hx => (hsT hx).2.2.1)
  have hT : topSupport (∑ i, P i) ≤ (lowerTop2276 top : ℝ) := sbd _ (fun _ hx => (hsT hx).2.2.2.1)
  gcongr

private theorem mixed_sections_2276 {top : Fin 17} (n : ℕ) (f : Fin n → Row 3)
    (hf : SecondFactors2276 top f) (T : ∀ i, LiftedChart2276 top (f i)) :
    Nonempty (MixedSections2276 top f T) := by
  classical
  have hcurve (i : Fin n) (P) (hP : P ∈ factorCurves (f i)) : IsSectionCurve2276 top (f i) P :=
    section_curve_2276 (hf.irreducible i) hP
  let S (i : Fin n) := Classical.choice (generic_section_2276 (f i) (hcurve i))
  let e : CurveIndex n → ℕ := fun a => (componentLength (f a.1) a.2).toNat
  let d : CurveIndex n → ℕ := fun a => ((S a.1).points a.2).card
  have hdeg (a : CurveIndex n) (ha : a ∈ properComponents f) :
      (d a : ℚ) = sectionDegree2276 top (f a.1) a.2 :=
    (S a.1).card_eq a.2 (Height2307LeadingLeading_1_1.mem_properComponents.mp ha)
  have section_cost (i : Fin n) :
      (↑(∑ P ∈ factorCurves (f i), (componentLength (f i) P).toNat * ((S i).points P).card) : ℝ) ≤
        lastMixedVolume2276 top (downBody (liftRow (genericRow (f i)))) := by
    let J := fourCutIdeal (liftRow (genericRow (f i))) (graph (f i)) (T i).cut (S i).polynomial
    let pts := (factorCurves (f i)).biUnion (S i).points
    have hloc (P) (hP : P ∈ factorCurves (f i)) (y) (hy : y ∈ (S i).points P) :
        pointIdeal y ∈ J.minimalPrimes ∧ componentLength (f i) P ≤ pointLength J y :=
      local_length_2276 (f i) (hf.irreducible i) (T i) (S i).polynomial (S i).proper P hP y
        ((S i).roots P hP y hy).1 ((S i).roots P hP y hy).2
    have hmin : ∀ y ∈ pts, pointIdeal y ∈ J.minimalPrimes := fun y hy => by
      obtain ⟨P, hP, hyP⟩ := Finset.mem_biUnion.mp hy; exact (hloc P hP y hyP).1
    have hd : Set.PairwiseDisjoint (↑(factorCurves (f i))) (S i).points := by
      intro P hP P' hP' hne
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact (S i).off_other_curves P hP P' hP' hne y hy ((S i).roots P' hP' y hy').1
    have hcost : (∑ P ∈ factorCurves (f i), (componentLength (f i) P).toNat * ((S i).points P).card) ≤
        ∑ y ∈ pts, (pointLength J y).toNat := by
      change _ ≤ ∑ y ∈ (factorCurves (f i)).biUnion (S i).points, (pointLength J y).toNat
      rw [Finset.sum_biUnion hd]
      refine Finset.sum_le_sum fun P hP => ?_
      calc
        _ = ∑ _ ∈ (S i).points P, (componentLength (f i) P).toNat := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun y hy =>
          ENat.toNat_le_toNat (hloc P hP y hy).2 (localLength_lt_top (hmin y
            (Finset.mem_biUnion.mpr ⟨P, hP, hy⟩))).ne
    exact (Nat.cast_le.mpr hcost).trans
      (sparse_bound_2276 _ _ _ _ (lift_generic_ne_zero (hf.irreducible i).ne_zero)
        (T i).graph_box (T i).cut_box (S i).support pts hmin)
  refine ⟨⟨e, d, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun _ ha => componentLength_toNat (Height2307LeadingLeading_1_1.mem_properComponents.mp ha)
  · exact fun _ ha => componentLength_toNat_pos (Height2307LeadingLeading_1_1.mem_properComponents.mp ha)
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [sum_properComponents, Nat.cast_sum]
    exact (Finset.sum_le_sum fun i _ => section_cost i).trans (mixed_budget_bound_2276 n f hf)
  · intro a ha hn
    have hp := Height2307LeadingLeading_1_1.mem_properComponents.mp ha
    obtain ⟨hfin, hcard⟩ := points_le_sectionDegree_2276 hp (hcurve _ _ hp) (T a.1) hn
    exact ⟨hfin, Nat.cast_le.mp (hcard.trans_eq (hdeg a ha).symm)⟩
  · intro a ha _
    have hp := Height2307LeadingLeading_1_1.mem_properComponents.mp ha
    have hC := hcurve _ _ hp
    have hpos : 0 < d a := by
      have h : (0 : ℚ) < (d a : ℚ) := by rw [hdeg a ha]; exact affineDegree_pos hC.1.ne_top
      exact_mod_cast h
    have hone : 1 ≤ sectionDegree2276 top (f a.1) a.2 := by
      rw [← hdeg a ha]; exact_mod_cast (Nat.succ_le_of_lt hpos)
    obtain ⟨Q, hprime, hdim, hb, hrec⟩ := coefficient_image_degree_2276 hf a.1 a.2 (T a.1) hC hone
    exact ⟨Q, hprime, hdim, hpos, hb.trans_eq (hdeg a ha).symm, hrec⟩

end MixedSections2276Sec

/-! ### Stable Curves (`c2`) and Invariant Budget (`c3`) for `⟨146, 61, 16⟩` -/

section StableAndInvariant2276
open K1_13_5_4_3 (TangentStable pointEval taylorAt coefficientImage coefficientPolynomial_reconstructAt
  curveIdeal eval_trajectory_at_centre reconstructAt reconstructAt_mark regularLocus_nonempty
  solves_on_closure)
open K1_13_5_4_3_2
open K1_13_5_4_4
open K1_13_5_4_4 (flat_of_injective regular_cut_of_flat_map curve_minimal)
open Height2307LeadingLeading_1_2 (numerator_mem tangent_stable component_dimension)
open Height2307LeadingLeading_1_3 (length_le pad pad_injective pad_actual pad_degree pad_points)
open K1_13_5_5 (curve_degree_nat)

private theorem stable_taylor_2276 {f : Row 3} {P : Ideal (GeoRow 3)}
    (hf : TrueWeightLE f anchorCutoff2276) (hc : oldCutIdeal f ≤ P)
    (h : TangentStable f P) {y : Fin 3 → GeometricX} (hy : y ∈ regularLocus f P) :
    (taylorAt f (pointEval y)).natDegree ≤ physicalDegree ∧
      extendedAtJet f (taylorAt f (pointEval y)) = 0 := by
  have hrow : genericRow f ∈ P := hc (Ideal.subset_span (by simp))
  have hcut : genericRow (oldCut f) ∈ P := hc (Ideal.subset_span (by simp))
  have hold : K1_13_5_4.oldCutIdeal f ≤ P := by
    apply Ideal.span_le.mpr
    intro b hb
    rcases (show b = genericRow f ∨ b = genericRow (K1_13_5_4.oldCut f) by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb) with rfl | rfl
    · exact hrow
    · exact numerator_mem h hcut (by decide)
  have hU : (localTaylor f P).natDegree ≤ physicalDegree := by
    rw [localTaylor, Polynomial.natDegree_taylor, Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hsmall : 3 ≤ j := by change 133378 < j at hj; omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hsmall
    rw [Nat.add_comm 3 n, centred, coeff_jetPolynomial]
    have hn : taylorLength - 3 ≤ n := by change 133378 < 3 + n at hj; change 133376 ≤ n; omega
    have hz : localJet f P (n + 3) = 0 := by
      rw [localJet, chart_zero f P (numerator_mem h hcut hn), mul_zero, zero_mul, zero_mul]
    split_ifs with hj'
    · exact hz
    · rfl
  refine ⟨by rw [← specialize_taylor hy]; exact Polynomial.natDegree_map_le.trans hU, ?_⟩
  have hOne : delta h (1 : Chart f P) = 0 := by simpa only [map_one] using delta_constants h (1 : Geom)
  have hShift : Polynomial.taylor (chartEval f P (MvPolynomial.C Polynomial.X)) (localTaylor f P) =
      centred f P := by
    rw [localTaylor, Polynomial.taylor_taylor, add_neg_cancel, Polynomial.taylor_zero]
  have hdegT : (K1_13_5_4_3.trajectory (constants (chartEval f P)) f (localTaylor f P)).natDegree ≤
      anchorCutoff2276 := by
    classical
    rw [K1_13_5_4_3.trajectory, MvPolynomial.eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => Polynomial.natDegree_mul_le.trans ?_
    apply le_trans _ (hf m hm)
    apply Nat.add_le_add Polynomial.natDegree_map_le
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le _ _).trans
      (Nat.sub_le_sub_right hU _)) |>.trans_eq (Nat.mul_comm _ _)
  have hidentity := fresh_identity (delta h) hOne (delta_mul h) (constants (chartEval f P))
    (delta_constants h) _ (delta_centre h) f (localTaylor f P) (centred f P) hShift
    (centred_step h hold) (initial_residual hold)
    (hdegT.trans_lt (by decide : anchorCutoff2276 < K1.p))
    (fun n hn hp => by
      rw [← map_natCast (constants (chartEval f P))]
      exact (natCast_geom_ne_zero hn hp).isUnit.map _)
  rw [← specialize_trajectory hy, hidentity, Polynomial.map_zero]

private theorem stable_curve_2276 {top : Fin 17} (n : ℕ) (f : Fin n → Row 3)
    (hf : SecondFactors2276 top f) (a : CurveIndex n) (ha : a ∈ properComponents f)
    (hs : SimpleInvariant (f a.1) a.2) :
    ∃ Q : CoefficientIdeal, ActualSolutionCurve (f a.1) Q ∧
      ∀ S : Polynomial Geom, S.natDegree ≤ physicalDegree → jetPoint S ∈ regularLocus (f a.1) a.2 →
        coefficientPoint S ∈ MvPolynomial.zeroLocus GeometricX Q := by
  have length_le : taylorLength ≤ K1_13.taylorLength := by decide
  let pad' (b : Fin taylorLength → GeometricX) (i : Fin K1_13.taylorLength) : GeometricX :=
    if h : i.val < taylorLength then b ⟨i.val, h⟩ else 0
  let trunc : GeoRow K1_13.taylorLength →ₐ[GeometricX] GeoRow taylorLength :=
    aeval fun i => if h : i.val < taylorLength then MvPolynomial.X ⟨i.val, h⟩ else 0
  have hT : Function.Surjective trunc := by
    let r := rename (R := GeometricX) (Fin.castLE length_le)
    have he : trunc.comp r = AlgHom.id GeometricX (GeoRow taylorLength) := by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, rename_X, MvPolynomial.aeval_X, AlgHom.id_apply]; exact dite_eq_left i.isLt
    exact fun p => ⟨r p, DFunLike.congr_fun he p⟩
  have eval_trunc (b : Coefficients) (p : GeoRow K1_13.taylorLength) :
      MvPolynomial.eval b (trunc p) = MvPolynomial.eval (pad' b) p := by
    change (aeval b).comp trunc p = aeval (pad' b) p
    have hcomp : (aeval b).comp trunc = aeval (pad' b) := by
      apply MvPolynomial.algHom_ext; intro i
      simp only [AlgHom.comp_apply, trunc, MvPolynomial.aeval_X, pad']
      split_ifs <;> simp only [MvPolynomial.aeval_X, map_zero]
    exact DFunLike.congr_fun hcomp p
  have pad_rest (b : Fin K1_13.taylorLength → GeometricX)
      (hz : ∀ j : Fin K1_13.taylorLength, taylorLength ≤ j.val → b j = 0) :
      pad' (b ∘ Fin.castLE length_le) = b := by
    funext j; simp only [pad']; split_ifs with hj
    · exact congrArg b (Fin.ext rfl)
    · exact (hz j (Nat.le_of_not_lt hj)).symm
  have poly_pad (b : Coefficients) :
      K1_13_5_4.coefficientPolynomial (pad' b) = coefficientPolynomial b := by
    change (∑ i : Fin K1_13.taylorLength, Polynomial.monomial i.val (pad' b i)) =
      ∑ i : Fin taylorLength, Polynomial.monomial i.val (b i)
    let c : ℕ → GeometricX := fun j => if hj : j < taylorLength then b ⟨j, hj⟩ else 0
    have he : (∑ i : Fin taylorLength, Polynomial.monomial i.val (b i)) = jetPolynomial taylorLength c :=
      Finset.sum_congr rfl fun i _ => by simp only [c, dite_eq_left i.isLt, Fin.eta]
    change jetPolynomial K1_13.taylorLength c = _
    rw [he]; ext j; simp only [coeff_jetPolynomial]
    by_cases hj : j < taylorLength
    · rw [ite_eq_left hj, ite_eq_left (hj.trans_le length_le)]
    · rw [ite_eq_right hj]; split_ifs
      · dsimp only [c]; rw [dite_eq_right hj]
      · rfl
  rcases a with ⟨i, P⟩
  obtain ⟨hw, hm⟩ := mem_properComponents.mp ha
  obtain ⟨hmin, hsep⟩ := Ideal.mem_retainedMinimalPrimes.mp hm
  have hp := hmin.isPrime; have hle := hmin.le
  have hstable := tangent_stable hp hle hsep hs
  have hdim := component_dimension (hf.irreducible i) hw hm
  obtain ⟨hprime, hcurve⟩ := K1_13_5_4_3_4.proof (f i) P hp hsep hdim
  have hTaylor := fun y hy => stable_taylor_2276 (hf.weight i) hle hstable (y := y) hy
  let C := coefficientImage (f i) P
  let Q := vanishingIdeal GeometricX ((fun b => b ∘ Fin.castLE length_le) '' C)
  have hz : ∀ b ∈ C, ∀ j : Fin K1_13.taylorLength, taylorLength ≤ j.val → b j = 0 := by
    rintro b ⟨y, hy, rfl⟩ j hj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hTaylor y hy).1.trans_lt (Nat.lt_of_succ_le hj))
  have hQ : curveIdeal (f i) P = Q.comap trunc.toRingHom := by
    ext p; constructor
    · rintro hp' _ ⟨b, hb, rfl⟩
      change MvPolynomial.eval (b ∘ Fin.castLE length_le) (trunc p) = 0
      rw [eval_trunc, pad_rest b (hz b hb)]; exact hp' b hb
    · intro hp' b hb
      have ha' := hp' (b ∘ Fin.castLE length_le) ⟨b, hb, rfl⟩
      change MvPolynomial.eval (b ∘ Fin.castLE length_le) (trunc p) = 0 at ha'
      rwa [eval_trunc, pad_rest b (hz b hb)] at ha'
  have hQprime : Q.IsPrime := by
    have hker : RingHom.ker trunc.toRingHom ≤ curveIdeal (f i) P := by
      rw [hQ]; intro p hp'; change trunc p = 0 at hp'; change trunc p ∈ Q; rw [hp']; exact Q.zero_mem
    let _ := hprime
    have hmap := Ideal.map_isPrime_of_surjective (f := trunc.toRingHom) hT hker
    rwa [hQ, Ideal.map_comap_of_surjective trunc.toRingHom hT] at hmap
  have hQdim : (affineHilbertPolynomial Q).natDegree = 1 := by
    rw [hQ] at hcurve
    change (affineHilbertPolynomial (Q.comap trunc)).natDegree = 1 at hcurve
    rwa [natDegree_affineHilbertPolynomial_comap_of_surjective trunc hT Q] at hcurve
  have hmem (b : K1_13_5_4.Coefficients) (hb : b ∈ C) :
      b ∘ Fin.castLE length_le ∈ zeroLocus GeometricX Q :=
    zeroLocus_vanishingIdeal_le _ ⟨b, hb, rfl⟩
  refine ⟨Q, ⟨hQprime, hQdim, ?_, ?_⟩, ?_⟩
  · intro b hb
    have hpad : pad' b ∈ zeroLocus GeometricX (curveIdeal (f i) P) := fun p hp' => by
      change MvPolynomial.eval (pad' b) p = 0; rw [← eval_trunc]; have htp : trunc p ∈ Q := by rw [hQ] at hp'; exact hp'
      exact hb (trunc p) htp
    rw [← poly_pad b]
    exact solves_on_closure _ _ (fun y hy => (hTaylor y hy).2) _ hpad
  · obtain ⟨y, hy⟩ := regularLocus_nonempty (f i) P hp hsep
    let b := reconstructAt (f i) y
    have hb : b ∈ C := ⟨y, hy, rfl⟩
    refine ⟨b ∘ Fin.castLE length_le, hmem b hb, ?_⟩
    rw [← poly_pad, pad_rest b (hz b hb), coefficientPolynomial_reconstructAt]
    intro hzero; apply hy.2; rw [← eval_trajectory_at_centre (f i), hzero, Polynomial.eval_zero]
  · intro S hS hy
    have hfP : genericRow (f i) ∈ P := hle (Ideal.subset_span (by simp))
    have he : MvPolynomial.eval (jetPoint S) (genericRow (f i)) = 0 := hy.1 _ hfP
    have hn : MvPolynomial.eval (jetPoint S) (genericRow (separant (f i))) ≠ 0 := hy.2
    rw [eval_genericRow_at_point] at he hn
    have hr : RegularAt 2 (f i) S :=
      ⟨genericCoeff_injective (he.trans genericCoeff.map_zero.symm),
        fun h => hn (by rw [show K1_13.atJet (separant (f i)) S = 0 from h, map_zero])⟩
    have hS' : S.natDegree ≤ 133671 := hS.trans (by decide)
    have hres := hmem (reconstructAt (f i) (jetPoint S)) ⟨jetPoint S, hy, rfl⟩
    rwa [reconstructAt_mark (f i) S hS' hr] at hres

private theorem donorCharts_2276 : K1_13_5_4_4.c1 :=
  K1_13_5_4_4_1.of_children K1_13_5_4_4_1_1.proof K1_13_5_4_4_1_2.proof

private def projectedIdeal2276 (Q : CoefficientIdeal) : FreshJetIdeal := freshImage (pad Q)
private def retunedDivisor2276 (f : Row 3) : FreshJetIdeal :=
  freshHypersurface f ⊔ Ideal.span {freshRow (oldCut f)}

private theorem curve_family_bound_2276 (f : Row 3) (hf : Irreducible f) (hw : ¬ Whole f)
    (C : Finset CoefficientIdeal) (hC : ∀ Q ∈ C, ActualSolutionCurve f Q) :
    (∑ Q ∈ C, affineDegree Q) ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
  classical
  have hcut0 (S : Polynomial GeometricX) (hS : S.natDegree < taylorLength)
      (hfS : extendedAtJet f S = 0) : extendedAtJet (oldCut f) S = 0 := by
    have hk : taylorLength - 3 + 3 = taylorLength := rfl
    change extendedAtJet (K1_13_5.compatibilityNumerator f (taylorLength - 3)) S = 0
    have h := K1_13_5_4_4_1_2.proof f S (hS.trans_le length_le) hfS (taylorLength - 3) (hk.le.trans length_le)
    rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree S (taylorLength - 3 + 3) (hk.symm ▸ hS),
      mul_zero, mul_zero] at h
    have htwo : (2 : Polynomial GeometricX) ≠ 0 := by
      let g : K1.K →+* Polynomial GeometricX :=
        Polynomial.C.comp ((algebraMap Geom GeometricX).comp embed)
      have hne : (2 : K1.K) ≠ 0 := by decide
      exact fun hz => hne (g.injective (by simpa only [map_ofNat, map_zero] using hz))
    exact (mul_eq_zero.mp h).resolve_left htwo
  have hproj_div {Q : CoefficientIdeal} (hQ : ActualSolutionCurve f Q) :
      retunedDivisor2276 f ≤ projectedIdeal2276 Q := by
    have hold := pad_actual hQ
    have hrow : freshHypersurface f ≤ projectedIdeal2276 Q :=
      le_sup_left.trans (((donorCharts_2276 f).1 (pad Q) hold).on_divisor)
    refine sup_le hrow ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    change freshProjection (freshRow (oldCut f)) ∈ extendIdeal (pad Q)
    rw [(K1_13_5_4_4_1_1.proof (pad Q) hold.prime).2]
    intro b hb
    obtain ⟨ha, he⟩ := pad_points hb
    have hdeg (a : Height2307LeadingLeading_1.Coefficients) : (coefficientPolynomial a).natDegree < taylorLength := by
      apply Nat.lt_succ_of_le
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt j.isLt)
    rw [K1_13_5_4_4_1.point_projected, K1_13_5_4_4_1.eval_row, he,
      hcut0 _ (hdeg _) (hQ.solves _ ha), map_zero]
  have hproj_cmp {Q : CoefficientIdeal} (hQ : ActualSolutionCurve f Q) :
      (projectedIdeal2276 Q).IsPrime ∧ (affineHilbertPolynomial (projectedIdeal2276 Q)).natDegree = 1 ∧
        affineDegree Q ≤ affineDegree (projectedIdeal2276 Q) := by
    have hold := pad_actual hQ
    have hc := (donorCharts_2276 f).1 (pad Q) hold
    obtain ⟨hdim, hdeg⟩ := K1_13_5_4_4_2.proof (pad Q) hold.prime hold.dimension
      hc.extended_prime hc.birational
    exact ⟨hc.extended_prime.comap freshProjection, hdim, (pad_degree Q).symm.trans_le hdeg⟩
  have hreg : IsLeftRegular (Ideal.Quotient.mk (freshHypersurface f) (freshRow (oldCut f))) := by
    let _ : (Ideal.span {f} : Ideal (Row 3)).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
    have hc : oldCut f ∉ (Ideal.span {f} : Ideal (Row 3)) :=
      fun h => hw (Ideal.mem_span_singleton.mp h)
    apply regular_cut_of_flat_map freshCoeff (flat_of_injective freshCoeff freshCoeff_injective)
    · exact fun _ _ h => mul_left_cancel₀ hf.ne_zero h
    · exact fun _ _ h => mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hc) h
  have hfds (T : Finset FreshJetIdeal)
      (hT : ∀ Q ∈ T, Q.IsPrime ∧ retunedDivisor2276 f ≤ Q ∧
        (affineHilbertPolynomial Q).natDegree = 1) :
      (∑ Q ∈ T, affineDegree Q) ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
    by_cases hEmpty : T = ∅
    · rw [hEmpty, sum_empty]; positivity
    have hPproper : freshHypersurface f ≠ ⊤ := by
      obtain ⟨Q, hQ⟩ := nonempty_iff_ne_empty.mpr hEmpty
      exact ne_top_of_le_ne_top (hT Q hQ).1.ne_top (le_sup_left.trans (hT Q hQ).2.1)
    have hPdim : (affineHilbertPolynomial (freshHypersurface f)).natDegree = 2 := by
      have h := natDegree_affineHilbertPolynomial_span_singleton_add_one
        (freshRow_ne_zero hf.ne_zero) hPproper
      rw [Nat.card_fin] at h
      change (affineHilbertPolynomial (freshHypersurface f)).natDegree + 1 = 3 at h
      omega
    have hcut := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le
      hreg (freshRow_degree_le (oldCut f))
    rw [hPdim] at hcut
    have hJdim : (affineHilbertPolynomial (retunedDivisor2276 f)).natDegree ≤ 1 := hcut.1
    have hsub : T ⊆ (retunedDivisor2276 f).minimalPrimesFinset := by
      intro Q hQ
      obtain ⟨hp, hle, hdim⟩ := hT Q hQ
      exact Ideal.mem_minimalPrimesFinset.mpr (curve_minimal hp hle hJdim hdim)
    have hdeg : affineDegree (freshHypersurface f) ≤ (f.totalDegree : ℚ) := by
      rw [freshHypersurface, affineDegree_span_singleton (freshRow_ne_zero hf.ne_zero)]
      exact_mod_cast freshRow_degree_le f
    calc
      (∑ Q ∈ T, affineDegree Q) = ∑ Q ∈ T, (affineHilbertPolynomial Q).coeff 1 := by
        apply sum_congr rfl
        intro Q hQ
        rw [affineDegree, (hT Q hQ).2.2, Polynomial.leadingCoeff, (hT Q hQ).2.2]
        simp
      _ ≤ ∑ Q ∈ (retunedDivisor2276 f).minimalPrimesFinset, (affineHilbertPolynomial Q).coeff 1 := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro Q hQ _
        have hle := (Ideal.mem_minimalPrimesFinset.mp hQ).le
        exact Polynomial.coeff_nonneg_of_natDegree_le_of_eventually_eval_natCast_nonneg
          ((natDegree_affineHilbertPolynomial_le_of_le hle).trans hJdim)
          (eventually_eval_affineHilbertPolynomial_nonneg Q)
      _ ≤ (affineHilbertPolynomial (retunedDivisor2276 f)).coeff 1 :=
        sum_coeff_affineHilbertPolynomial_minimalPrimes_le _ hJdim
      _ ≤ ((oldCut f).totalDegree : ℚ) * affineDegree (freshHypersurface f) := by
        simpa [retunedDivisor2276, affineDegree, hPdim, mul_assoc] using hcut.2
      _ ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
        rw [Nat.cast_mul, mul_comm (f.totalDegree : ℚ)]
        exact mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)
  have hinj : Set.InjOn projectedIdeal2276 (C : Set CoefficientIdeal) := by
    intro Q hQ R hR he
    exact pad_injective ((donorCharts_2276 f).2 (pad_actual (hC Q hQ)) (pad_actual (hC R hR)) he)
  calc
    (∑ Q ∈ C, affineDegree Q) ≤ ∑ Q ∈ C, affineDegree (projectedIdeal2276 Q) :=
      sum_le_sum fun Q hQ => (hproj_cmp (hC Q hQ)).2.2
    _ = ∑ P ∈ C.image projectedIdeal2276, affineDegree P := (sum_image hinj).symm
    _ ≤ ((f.totalDegree * (oldCut f).totalDegree : ℕ) : ℚ) := by
      apply hfds
      intro P hP
      obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hP
      have hc := hproj_cmp (hC Q hQ)
      exact ⟨hc.1, hproj_div (hC Q hQ), hc.2.1⟩

private theorem invariant_budget_2276 {top : Fin 17} (n : ℕ) (f : Fin n → Row 3)
    (hf : SecondFactors2276 top f)
    (hcut : ∀ i, (oldCut (f i)).totalDegree ≤ 1 + (2 * (taylorLength + 1) - 7) * ((f i).totalDegree - 1))
    (C : Finset CoefficientIdeal)
    (hsource : ∀ Q ∈ C, ∃ i, ¬ Whole (f i) ∧ ActualSolutionCurve (f i) Q) :
    ∃ d : CoefficientIdeal → ℕ,
      (∀ Q ∈ C, 0 < d Q ∧ MvPolynomial.affineDegree Q ≤ (d Q : ℚ)) ∧
        (∑ Q ∈ C, d Q) ≤ invariantBudget2276 top := by
  classical
  let cutterBound (b : ℕ) : ℕ := 1 + (2 * (taylorLength + 1) - 7) * (b - 1)
  have cmono : Monotone cutterBound := fun _ _ hab =>
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hab _)) _
  by_cases hEmpty : C = ∅
  · subst C; exact ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨Q₀, hQ₀⟩ := nonempty_iff_ne_empty.mpr hEmpty
  obtain ⟨i₀, _⟩ := hsource Q₀ hQ₀
  let pick (Q : CoefficientIdeal) : Fin n :=
    if hQ : Q ∈ C then Classical.choose (hsource Q hQ) else i₀
  have hpick (Q : CoefficientIdeal) (hQ : Q ∈ C) :
      ¬ Whole (f (pick Q)) ∧ ActualSolutionCurve (f (pick Q)) Q := by
    simpa only [pick, dite_eq_left hQ] using Classical.choose_spec (hsource Q hQ)
  let part (i : Fin n) := C.filter fun Q => pick Q = i
  have hlocal (i : Fin n) : (∑ Q ∈ part i, affineDegree Q) ≤
      ((f i).totalDegree * (oldCut (f i)).totalDegree : ℕ) := by
    have hpart (Q : CoefficientIdeal) (hQ : Q ∈ part i) :
        ¬ Whole (f i) ∧ ActualSolutionCurve (f i) Q := by
      obtain ⟨hm, hi⟩ := mem_filter.mp hQ; simpa only [hi] using hpick Q hm
    by_cases hw : Whole (f i)
    · have he : part i = ∅ := eq_empty_iff_forall_notMem.mpr fun Q hQ => (hpart Q hQ).1 hw
      rw [he, sum_empty]; positivity
    exact curve_family_bound_2276 _ (hf.irreducible i) hw _ fun Q hQ => (hpart Q hQ).2
  have hnat : (∑ i : Fin n, (f i).totalDegree * (oldCut (f i)).totalDegree) ≤ invariantBudget2276 top := calc
    _ ≤ ∑ i : Fin n, (f i).totalDegree * cutterBound (lowerWidth2276 top) := sum_le_sum fun i _ =>
      Nat.mul_le_mul_left _ ((hcut i).trans (cmono ((single_le_sum (f := fun j => (f j).totalDegree)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hf.total)))
    _ = (∑ i : Fin n, (f i).totalDegree) * cutterBound (lowerWidth2276 top) := by rw [sum_mul]
    _ ≤ invariantBudget2276 top := Nat.mul_le_mul_right _ hf.total
  have hsum : (∑ Q ∈ C, affineDegree Q) ≤ (invariantBudget2276 top : ℚ) := calc
    _ = ∑ i : Fin n, ∑ Q ∈ part i, affineDegree Q :=
      (sum_fiberwise_of_maps_to (t := (univ : Finset (Fin n))) (g := pick) (fun _ _ => mem_univ _) affineDegree).symm
    _ ≤ ∑ i : Fin n, (((f i).totalDegree * (oldCut (f i)).totalDegree : ℕ) : ℚ) := sum_le_sum fun i _ => hlocal i
    _ ≤ (invariantBudget2276 top : ℚ) := by exact_mod_cast hnat
  have hex (Q : CoefficientIdeal) : ∃ d : ℕ, Q ∈ C → 0 < d ∧ affineDegree Q = (d : ℚ) := by
    by_cases hQ : Q ∈ C
    · have hp := pad_actual (hpick Q hQ).2
      obtain ⟨d, hd, he⟩ := curve_degree_nat (pad Q) hp.prime hp.dimension
      exact ⟨d, fun _ => ⟨hd, (pad_degree Q).symm.trans he⟩⟩
    · exact ⟨0, fun h => False.elim (hQ h)⟩
  let d (Q : CoefficientIdeal) := Classical.choose (hex Q)
  have hd (Q : CoefficientIdeal) (hQ : Q ∈ C) : 0 < d Q ∧ affineDegree Q = (d Q : ℚ) :=
    Classical.choose_spec (hex Q) hQ
  refine ⟨d, fun Q hQ => ⟨(hd Q hQ).1, (hd Q hQ).2.le⟩, ?_⟩
  have hcast : (∑ Q ∈ C, (d Q : ℚ)) ≤ (invariantBudget2276 top : ℚ) :=
    (sum_congr rfl fun Q hQ => (hd Q hQ).2.symm).trans_le hsum
  exact_mod_cast hcast

end StableAndInvariant2276

/-! ### Second-Order Non-Whole (`ProperCover2276`) and Whole Cover for `Messages2276` -/

private theorem exists_properComponent_2276 {top : Fin 17} {n : ℕ} {f : Fin n → Row 3}
    (T : ∀ i, LiftedChart2276 top (f i)) {i : Fin n} {S : Polynomial Geom}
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

private def componentMarks2276 {n : ℕ} (f : Fin n → Row 3)
    (Γ : Finset K) (s : K → Polynomial K) (a : CurveIndex n) : Finset K := by
  classical
  exact Γ.filter fun γ => jetPoint (extend (s γ)) ∈ regularLocus (f a.1) a.2

private theorem regular_of_componentMark_2276 {n : ℕ} {f : Fin n → Row 3} {a : CurveIndex n}
    {S : Polynomial Geom} (ha : a ∈ properComponents f) (hS : jetPoint S ∈ regularLocus (f a.1) a.2) :
    RegularAt 2 (f a.1) S := by
  have hp := (Ideal.mem_retainedMinimalPrimes.mp (mem_properComponents.mp ha).2).1.le
  have he : MvPolynomial.eval (jetPoint S) (genericRow (f a.1)) = 0 :=
    hS.1 _ (hp (Ideal.subset_span (by simp)))
  have hsep := hS.2
  rw [eval_genericRow_at_point] at he hsep
  refine ⟨?_, fun h => hsep (by rw [show atJet (separant (f a.1)) S = 0 from h, map_zero])⟩
  exact (map_eq_zero_iff genericCoeff genericCoeff_injective).mp he

private theorem mixedComponent_card_2276 {top : Fin 17} {w Γ s n f} (hm : Messages2276 w Γ s)
    {T : ∀ i, LiftedChart2276 top (f i)} (M : MixedSections2276 top (n := n) f T)
    {a : CurveIndex n} (ha : a ∈ properComponents f) (hi : ¬ SimpleInvariant (f a.1) a.2) :
    (componentMarks2276 f Γ s a).card ≤ M.length a * M.degree a := by
  classical
  have hsub : componentMarks2276 f Γ s a ⊆ Γ := Finset.filter_subset _ _
  have hdeg (γ : K) (hγ : γ ∈ Γ) : (extend (s γ)).natDegree ≤ physicalDegree := by
    simpa only [Polynomial.natDegree_map] using hm.degree_le_70 hγ
  by_cases hlen : M.length a = 1
  · have hsimp : componentLength (f a.1) a.2 = 1 := by rw [← M.length_eq a ha, hlen, Nat.cast_one]
    have hn : genericRow (oldNext (f a.1)) ∉ a.2 := fun hn => hi ⟨hsimp, hn⟩
    obtain ⟨hfinite, hcard⟩ := M.points a ha hn
    let pt := fun γ => jetPoint (n := 3) (extend (s γ))
    have hpts : ↑((componentMarks2276 f Γ s a).image pt) ⊆ nextCutLocus (f a.1) a.2 := by
      intro y hy
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hmem, hy⟩ := Finset.mem_filter.mp hγ
      have hreg := regular_of_componentMark_2276 ha hy
      exact ⟨hy, by rw [eval_genericRow_at_point, ((T a.1).actual _ (hdeg γ hmem) hreg).2.1, map_zero]⟩
    have hle := (Set.ncard_le_ncard hpts hfinite).trans hcard
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn ((jetPoint_injOn s Γ hm.distinct).mono hsub)] at hle
    simpa [hlen] using hle
  · have htwo : 2 ≤ M.length a := by have := M.length_pos a ha; omega
    obtain ⟨Q, hprime, hdim, hd, hdegree, hrec⟩ := M.curves a ha htwo
    have hm' := hm.mono hsub
    have hcap := nodeCapacity_of_coefficient_curve_2276 hm' Q hprime hdim hdegree (by
      intro γ hγ
      obtain ⟨hmem, hy⟩ := Finset.mem_filter.mp hγ
      have hreg := regular_of_componentMark_2276 ha hy
      rw [← ((T a.1).actual _ (hdeg γ hmem) hreg).2.2]
      exact hrec _ hy)
    exact (curveCount_le_twice_degree_2276 hm' hd hcap).trans (Nat.mul_le_mul_right _ htwo)

private def coefficientFamily_2276 {w Γ s} (hm : Messages2276 w Γ s)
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
  exact nodeCapacity_of_coefficient_curve_2276 (hm.mono (hs i)) (e i).val hp hdim hd
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)

private theorem coefficientFamily_2276_total {w Γ s} (hm : Messages2276 w Γ s)
    (C : Finset CoefficientIdeal) (d : CoefficientIdeal → ℕ) (hcut) :
    (coefficientFamily_2276 hm C d hcut).totalCap = ∑ Q ∈ C, d Q := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  change (∑ i : Fin C.card, d (e i).val) = ∑ Q ∈ C, d Q
  rw [Equiv.sum_comp e (fun P : C => d P.val), Finset.sum_coe_sort]

private theorem mem_coefficientFamily_2276 {w Γ s} (hm : Messages2276 w Γ s)
    (C : Finset CoefficientIdeal) (d : CoefficientIdeal → ℕ) (hcut) {γ : K} (hγ : γ ∈ Γ)
    {Q : CoefficientIdeal} (hQ : Q ∈ C)
    (hy : coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX Q) :
    γ ∈ (coefficientFamily_2276 hm C d hcut).labels := by
  classical
  let e : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  rw [NodeFamily.labels]
  let i := e.symm ⟨Q, hQ⟩
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hγ, ?_⟩⟩
  change coefficientPoint (extend (s γ)) ∈ MvPolynomial.zeroLocus GeometricX (e i).val
  simpa [i] using hy

private def emptyFamily2276 (w : I → K) (Γ : Finset K) (s : K → Polynomial K) : NodeFamily w Γ s where
  n := 0
  part := Fin.elim0
  cap := Fin.elim0
  sub i := Fin.elim0 i
  localCapacity i := Fin.elim0 i

private theorem proper_cover_2276 {top : Fin 17} {w Γ s} (hm : Messages2276 w Γ s)
    (n : ℕ) (f : Fin n → Row 3) (hf : SecondFactors2276 top f)
    (marks : ∀ γ ∈ Γ, ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ ¬ Whole (f i)) :
    Nonempty (ProperCover2276 top w Γ s) := by
  classical
  let T (i : Fin n) := Classical.choice (lifted_chart_2276 n f hf i)
  obtain ⟨M⟩ := mixed_sections_2276 n f hf T
  let direct := (properComponents f).filter fun a => ¬ SimpleInvariant (f a.1) a.2
  let isolated := direct.biUnion (componentMarks2276 f Γ s)
  have hmixed : isolated.card ≤ mixedBudget2276 top := calc
    _ ≤ ∑ a ∈ direct, (componentMarks2276 f Γ s a).card := Finset.card_biUnion_le
    _ ≤ ∑ a ∈ direct, M.length a * M.degree a := Finset.sum_le_sum fun a ha =>
      mixedComponent_card_2276 hm M (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a ∈ properComponents f, M.length a * M.degree a := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ _ := M.total
  let stable := (properComponents f).filter fun a => SimpleInvariant (f a.1) a.2
  have heach (a : stable) := stable_curve_2276 n f hf a.val (Finset.mem_filter.mp a.property).1
    (Finset.mem_filter.mp a.property).2
  choose Q hQ hrec using heach
  let C := stable.attach.image Q
  have hfresh : ∀ P ∈ C, ∃ i, ¬ Whole (f i) ∧ ActualSolutionCurve (f i) P := by
    intro P hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    have ha := (Finset.mem_filter.mp a.property).1
    exact ⟨a.val.1, (mem_properComponents.mp ha).1, hQ a⟩
  obtain ⟨d, hd, hsum⟩ := invariant_budget_2276 n f hf (fun i => ordinary_bound (f i)) C hfresh
  have hcut (P : CoefficientIdeal) (hp : P ∈ C) : P.IsPrime ∧
      (MvPolynomial.affineHilbertPolynomial P).natDegree ≤ 1 ∧
      MvPolynomial.affineDegree P ≤ (d P : ℚ) := by
    obtain ⟨i, _, h⟩ := hfresh P hp
    exact ⟨h.prime, h.dimension.le, (hd P hp).2⟩
  let F := coefficientFamily_2276 hm C d hcut
  have hFnum : F.n ≤ invariantBudget2276 top := calc
    F.n = ∑ P ∈ C, 1 := Finset.card_eq_sum_ones C
    _ ≤ ∑ P ∈ C, d P := Finset.sum_le_sum fun P hp => (hd P hp).1
    _ ≤ _ := hsum
  refine ⟨⟨isolated, emptyFamily2276 w Γ s, F, ?_, ?_, ?_, ?_⟩⟩
  · intro γ hγ
    obtain ⟨i, hi, hw⟩ := marks γ hγ
    have hdeg : (extend (s γ)).natDegree ≤ physicalDegree := by
      simpa only [Polynomial.natDegree_map] using hm.degree_le_70 hγ
    obtain ⟨P, hp, hy⟩ := exists_properComponent_2276 T hdeg hi hw
    by_cases hs : SimpleInvariant (f i) P
    · let a : stable := ⟨(i, P), Finset.mem_filter.mpr ⟨hp, hs⟩⟩
      have hQC : Q a ∈ C := Finset.mem_image.mpr ⟨a, Finset.mem_attach _ _, rfl⟩
      exact Finset.mem_union_right _ (mem_coefficientFamily_2276 hm C d hcut hγ hQC (hrec a _ hdeg hy))
    · have hγiso : γ ∈ isolated := Finset.mem_biUnion.mpr
        ⟨(i, P), Finset.mem_filter.mpr ⟨hp, hs⟩, Finset.mem_filter.mpr ⟨hγ, hy⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hγiso)
  · have hz : (emptyFamily2276 w Γ s).totalCap = 0 := by
      change (∑ i : Fin 0, (Fin.elim0 i : ℕ)) = 0
      exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
    simpa [hz] using hmixed
  · exact (coefficientFamily_2276_total hm C d hcut).trans_le hsum
  · change 0 + F.n ≤ 2 * invariantBudget2276 top; omega

section WholeCover2276
open K1_13_5_5 K1_13_5_5_1
open P0_9_5_2 (chart_trajectory)
open Height2307LeadingLeading_2 (LowSupport chart_degree)

private theorem chart_of_whole_2276 (f : Row 3) (hf : Irreducible f)
    (hd : 0 < f.degreeOf 2) (hmax : f.degreeOf 2 ≤ 30)
    (hw : TrueWeightLE f anchorCutoff2276) (hwhole : Whole f) :
    ∃ P : Ideal CoeffRing, FreshChart P (freshRow f) (freshRow (separant f)) ∧
      LowSupport P ∧ ∀ S : Polynomial Geom, S.natDegree ≤ physicalDegree → RegularAt 2 f S →
        coeffPoint S ∈ MvPolynomial.zeroLocus Geom P := by
  let _ : (chartIdeal f).IsPrime := chart_prime f hf hd
  have hs : freshRow (separant f) ∉ chartIdeal f := by
    change separant f ∉ (chartIdeal f).comap rowMap
    rw [chart_contract f hf hd]
    have : CharP Geom K1.p := charP_of_injective_ringHom embed.injective K1.p
    have : CharP (Polynomial Geom) K1.p := charP_of_injective_ringHom Polynomial.C_injective K1.p
    have hcast : (f.degreeOf 2 : Polynomial Geom) ≠ 0 := by
      intro h
      have hp := (CharP.cast_eq_zero_iff (Polynomial Geom) K1.p (f.degreeOf 2)).mp h
      exact (not_le_of_gt (hmax.trans_lt (by decide : 30 < K1.p))) (Nat.le_of_dvd hd hp)
    have hsep : separant f ≠ 0 := MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero 2 f hcast
    intro hmem
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    have hgn : g ≠ 0 := fun he => hsep (by simpa [he] using hg)
    have hdeg := MvPolynomial.degreeOf_pderiv_le_sub_one 2 f
    have h := congrArg (MvPolynomial.degreeOf (2 : Fin 3)) hg
    rw [MvPolynomial.degreeOf_mul_eq hf.ne_zero hgn] at h
    change (separant f).degreeOf 2 ≤ f.degreeOf 2 - 1 at hdeg
    omega
  have hweight (U : Polynomial (ChartField f)) (hU : U.natDegree < taylorLength) :
      (trajectory (chartConstants f) U f).natDegree < K1.p := by
    have hdeg : (trajectory (chartConstants f) U f).natDegree ≤ anchorCutoff2276 := by
      classical
      unfold trajectory
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro m hm
      have hprod : (∏ i ∈ m.support, Polynomial.hasseDeriv i.val U ^ m i).natDegree ≤
          m.sum (fun i e => (physicalDegree - i.val) * e) := by
        unfold Finsupp.sum
        apply (Polynomial.natDegree_prod_le _ _).trans
        apply Finset.sum_le_sum
        intro i _
        change ((Polynomial.hasseDeriv i.val U) ^ m i).natDegree ≤ (physicalDegree - i.val) * m i
        rw [Nat.mul_comm]
        exact Polynomial.natDegree_pow_le_of_le _ ((Polynomial.natDegree_hasseDeriv_le U i.val).trans
          (Nat.sub_le_sub_right (Nat.le_of_lt_succ hU) _))
      exact (Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_map_le hprod).trans (hw m hm)
    exact hdeg.trans_lt (by decide : anchorCutoff2276 < K1.p)
  obtain ⟨U, hsmall, hsol, hinit⟩ :=
    chart_trajectory f taylorLength (by decide) (by decide) hs hweight hwhole
  have length_le : taylorLength ≤ K1_13.taylorLength := by decide
  have hU := hsmall.trans_le length_le
  obtain ⟨m, v, hv⟩ := K1_13_5_5_1_1.proof f
  let k := chartConstants f
  let point : CoeffIndex → ChartField f := fun a => U.coeff a.val
  let P := RingHom.ker (coeffEval k point)
  have hbase := freshIdeal_eq_ker k point
  have himage := freshJetEval_ker f hf hd U hU hsol hinit
  have hD : onChart f (freshRow (separant f)) ≠ 0 := fun h => hs ((onChart_eq_zero f _).mp h)
  have hUreg : trajectory k U (separant f) ≠ 0 := by
    intro hz
    have h := eval_trajectory k U (chartCenter f) (separant f)
    rw [hz, Polynomial.eval_zero, hinit, rowAt_chart] at h
    exact hD h.symm
  refine ⟨P, ⟨RingHom.ker_isPrime _, ?_, ?_, hs, ?_⟩, ?_, ?_⟩
  · exact fun h => hf.ne_zero (rowMap_injective (h.trans (map_zero _).symm))
  · change (freshIdeal P).comap freshProjection.toRingHom = chartIdeal f
    rw [hbase, RingHom.comap_ker]; exact himage
  · intro a
    refine ⟨freshRow (v a), m, ?_⟩
    have hU' : (U.map (newConstants : ChartField f →+* NewField (ChartField f))).natDegree <
        K1_13.taylorLength := Polynomial.natDegree_map_le.trans_lt hU
    have hsol' : trajectory (newConstants.comp k) (U.map newConstants) f = 0 := by
      rw [← map_trajectory, hsol, Polynomial.map_zero]
    have hs' : rowAt (newConstants.comp k) newCenter (jetAt newCenter (U.map newConstants)) (separant f) ≠ 0 := by
      rw [newTrajectory_eval]
      exact fun h => hUreg ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have h := hv (NewField (ChartField f)) (newConstants.comp k) (U.map newConstants) newCenter hU' hsol' hs' a
    rw [newTrajectory_eval, newTrajectory_eval, Polynomial.coeff_map,
      ← freshJetEval_row k U hU, ← freshJetEval_row k U hU] at h
    exact fresh_recovered_mem k U a m _ _ h
  · intro a ha
    change coeffEval k point (MvPolynomial.X a) = 0
    rw [coeffEval, MvPolynomial.eval₂Hom_X']
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (hsmall.trans_le ha)
  · intro S hS hreg
    let e : FreshJetRing →+* ChartField f := onChart f
    let g : FreshJetRing →+* FreshField := MvPolynomial.eval (jetAt freshCenter (S.map freshConstants))
    let b : Geom →+* FreshJetRing := MvPolynomial.C.comp freshConstants
    have hg (q : Row 3) : g (freshRow q) = algebraMap (Polynomial Geom) FreshField (atJet q S) := by
      rw [← actual_eval, actual_eval_fresh]; rfl
    have hreg' : g (freshRow (separant f)) ≠ 0 := by
      rw [hg]; exact fun h => hreg.2 ((IsFractionRing.injective _ _) (h.trans (map_zero _).symm))
    have hker : RingHom.ker e ≤ RingHom.ker g := by
      rw [show RingHom.ker e = chartIdeal f by ext q; exact onChart_eq_zero f q]
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [RingHom.mem_ker, hg, hreg.1, map_zero]
    have hS' : (S.map freshConstants).natDegree < K1_13.taylorLength :=
      Polynomial.natDegree_map_le.trans_lt ((Nat.lt_succ_of_le hS).trans_le length_le)
    have hsolS : trajectory freshConstants (S.map freshConstants) f = 0 := by
      simpa only [trajectory_actual, hreg.1, Polynomial.map_zero, RingHom.comp_id] using
        (map_trajectory (RingHom.id Geom) freshConstants S f).symm
    have hrecU (a : CoeffIndex) : e (freshRow (separant f)) ^ m * point a = e (freshRow (v a)) := by
      have hc := hv (ChartField f) k U (chartCenter f) hU hsol (by rwa [hinit, rowAt_chart]) a
      rwa [hinit, rowAt_chart] at hc
    have hrecS (a : CoeffIndex) :
        g (freshRow (separant f)) ^ m * freshConstants (S.coeff a.val) = g (freshRow (v a)) := by
      have hc := hv FreshField freshConstants (S.map freshConstants) freshCenter hS' hsolS
        (by rwa [actual_eval_fresh]) a
      rwa [actual_eval_fresh, Polynomial.coeff_map] at hc
    have hle := eval_kernel_le_of_cleared b e g hker (freshRow (separant f)) m
      (fun a => freshRow (v a)) hD hreg' point (freshConstants ∘ coeffPoint S) hrecU hrecS
    intro q hq
    have hz := hle hq
    change MvPolynomial.eval₂Hom (g.comp b) (freshConstants ∘ coeffPoint S) q = 0 at hz
    have hqmap : MvPolynomial.eval₂Hom (g.comp b) (freshConstants ∘ coeffPoint S) =
        freshConstants.comp (MvPolynomial.aeval (coeffPoint S)).toRingHom :=
      MvPolynomial.ringHom_ext (fun _ => by simp [b, g]) (fun _ => by simp)
    rw [hqmap] at hz
    exact freshConstants.injective (hz.trans (map_zero _).symm)

private theorem coeffPoint_injOn_2276 {w Γ s} (h : Messages2276 w Γ s) :
    Set.InjOn (fun γ => coeffPoint (extend (s γ))) (Γ : Set K) := by
  intro γ hγ η hη heq
  apply h.distinct hγ hη
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  by_cases hj : j < K1_13.taylorLength
  · exact embed.injective (by simpa [coeffPoint] using congrFun heq ⟨j, hj⟩)
  · change ¬ j < 133672 at hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := s γ) (by
          have hdeg : (s γ).natDegree ≤ 133378 := h.degree_le_70 hγ; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (p := s η) (by
          have hdeg : (s η).natDegree ≤ 133378 := h.degree_le_70 hη; omega)]

private theorem zeroDim_count_2276 {w Γ s} (h : Messages2276 w Γ s) (P : Ideal CoeffRing)
    (hdim : (affineHilbertPolynomial P).natDegree = 0)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ affineDegree P := by
  classical
  let A := Γ.image (fun γ => coeffPoint (extend (s γ)))
  have hA : A.card = Γ.card := card_image_of_injOn (coeffPoint_injOn_2276 h)
  have hsub : (A : Set _) ⊆ zeroLocus Geom P := fun _ hy => by
    obtain ⟨γ, hγ, rfl⟩ := mem_image.mp hy; exact hpoints γ hγ
  obtain ⟨hfinite, hdegree⟩ := finite_zeroLocus_and_ncard_le_affineDegree (K := Geom) P hdim
  have hn := Set.ncard_le_ncard hsub hfinite
  rw [Set.ncard_coe_finset, hA] at hn
  exact (Nat.cast_le.mpr hn).trans hdegree

private theorem section_count_2276 {w Γ s} (h : Messages2276 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (x a : K) (hmiss : ∃ γ ∈ Γ, (s γ).eval x ≠ a) {c : ℚ} (hc : 0 ≤ c)
    (bound : ∀ (V : Finset K), V ⊆ Γ → ∀ (Q : Ideal CoeffRing), Q.IsPrime →
      (affineHilbertPolynomial Q).natDegree + 1 = (affineHilbertPolynomial P).natDegree →
      (∀ γ ∈ V, coeffPoint (extend (s γ)) ∈ zeroLocus Geom Q) → (V.card : ℚ) ≤ c * affineDegree Q) :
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
    obtain ⟨γ, hγ, hv⟩ := hmiss; intro hm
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
  have hsum : U.card ≤ ∑ Q ∈ Ps, (part Q).card := (card_le_card hcover).trans card_biUnion_le
  have hdeg : (∑ Q ∈ Ps, affineDegree Q) ≤ affineDegree P := by
    simpa only [Ps, Nat.cast_one, one_mul] using
      principalCut_sum_affineDegree_minimalPrimes_le hproper (valueCut_degree x a)
  calc
    (U.card : ℚ) ≤ ∑ Q ∈ Ps, ((part Q).card : ℚ) := by exact_mod_cast hsum
    _ ≤ ∑ Q ∈ Ps, c * affineDegree Q := sum_le_sum fun Q hQ => by
      have hmin := Ideal.mem_minimalPrimesFinset.mp hQ
      exact bound _ ((filter_subset _ _).trans (filter_subset _ _)) Q hmin.isPrime
        (principalCut_natDegree_affineHilbertPolynomial_add_one hproper hmin)
        (fun _ hγ => (mem_filter.mp hγ).2)
    _ ≤ c * affineDegree P := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hdeg hc

private theorem curve_count_2276 {w Γ s} (h : Messages2276 w Γ s) {P : Ideal CoeffRing}
    (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 1)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P) :
    (Γ.card : ℚ) ≤ 2 * affineDegree P := by
  classical
  obtain ⟨δ, hδ, hdeg⟩ := curve_degree_nat P hP hdim
  have hcap : NodeCapacity w Γ s δ := by
    apply nodeCapacity_of_sections
    intro i hi
    have hcount := section_count_2276 h hP hpoints (node i) (w i) hi (c := 1) zero_le_one
      (fun V hV Q _ hQ hp => by rw [one_mul]; exact zeroDim_count_2276 (h.mono hV) Q (by omega) hp)
    rw [one_mul, hdeg] at hcount
    exact_mod_cast hcount
  have hi : Γ.card ≤ 2 * δ := curveCount_le_twice_degree_2276 h hδ hcap
  rw [hdeg]; exact_mod_cast hi

private theorem surface_nodeCapacity_2276 {w Γ s} {d : ℕ} (h : Messages2276 w Γ s)
    {P : Ideal CoeffRing} (hP : P.IsPrime) (hdim : (affineHilbertPolynomial P).natDegree = 2)
    (hpoints : ∀ γ ∈ Γ, coeffPoint (extend (s γ)) ∈ zeroLocus Geom P)
    (hd : 2 * affineDegree P ≤ (d : ℚ)) : NodeCapacity w Γ s d := by
  classical
  apply nodeCapacity_of_sections
  intro i hi
  have hcount := section_count_2276 h hP hpoints (node i) (w i) hi (c := 2) (by norm_num)
    (fun _ hV _ hQ hdimQ hp => curve_count_2276 (h.mono hV) hQ (by omega) hp)
  exact_mod_cast hcount.trans hd

private theorem whole_cover_2276 {top : Fin 17} {w Γ s} (hm : Messages2276 w Γ s)
    (n : ℕ) (f : Fin n → Row 3) (hf : SecondFactors2276 top f)
    (hcover : ∀ γ ∈ Γ, ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)) :
    ∃ C : NodeFamily w Γ s, Γ ⊆ C.labels ∧ C.n ≤ lowerWidth2276 top ∧
      C.totalCap ≤ 133378 * lowerWidth2276 top := by
  classical
  let part (i : Fin n) := Γ.filter fun γ => RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)
  let cap (i : Fin n) := 133378 * (f i).totalDegree
  have hsub (i : Fin n) : part i ⊆ Γ := filter_subset _ _
  have hlocal (i : Fin n) : NodeCapacity w (part i) s (cap i) := by
    by_cases hi : Whole (f i)
    · have htop : (f i).degreeOf 2 ≤ 30 :=
        (single_le_sum (f := fun j => (f j).degreeOf 2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
          (hf.coordinate.trans (by fin_cases top <;> decide))
      obtain ⟨P, hp, hsupport, hall⟩ := chart_of_whole_2276 _
        (hf.irreducible i) (hf.positive i) htop (hf.weight i) hi
      obtain ⟨hdim, hdeg⟩ := chart_degree _ _ _ hp hsupport
      change 2 * affineDegree P ≤ (133378 : ℚ) * ((freshRow (f i)).totalDegree : ℚ) at hdeg
      apply surface_nodeCapacity_2276 (hm.mono (hsub i)) hp.prime hdim
      · intro γ hγ
        exact hall _ (Polynomial.natDegree_map_le.trans (hm.degree_le_70 (hsub i hγ))) (mem_filter.mp hγ).2.1
      · have hle : ((freshRow (f i)).totalDegree : ℚ) ≤ ((f i).totalDegree : ℚ) :=
          Nat.cast_le.mpr (Finset.sup_mono (support_map_subset (algebraMap (Polynomial Geom) FreshField) (f i)))
        simpa only [cap, Nat.cast_mul, Nat.cast_ofNat] using
          hdeg.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    · have hempty : part i = ∅ := by simp [part, hi]
      rw [hempty]; exact ⟨∅, by simp, by simp⟩
  let C : NodeFamily w Γ s := ⟨n, part, cap, hsub, hlocal⟩
  refine ⟨C, ?_, ?_, ?_⟩
  · intro γ hγ; obtain ⟨i, hi, hwhole⟩ := hcover γ hγ
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hγ, hi, hwhole⟩⟩
  · change n ≤ lowerWidth2276 top
    calc
      n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, (f i).totalDegree := sum_le_sum fun i _ =>
        (hf.positive i).trans_le (degreeOf_le_totalDegree _ _)
      _ ≤ lowerWidth2276 top := hf.total
  · change (∑ i, 133378 * (f i).totalDegree) ≤ 133378 * lowerWidth2276 top
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ hf.total

end WholeCover2276

/-! ### Final Unscaled Lower-Row Count Theorem for `⟨146, 61, 16⟩` and `Messages2276` -/

private theorem roots_card_le_2276 {w Γ s} (h : Messages2276 w Γ s)
    (u : Polynomial (Polynomial Geom)) (hu : u ≠ 0)
    (hr : ∀ γ ∈ Γ, u.eval (extend (s γ)) = 0) : Γ.card ≤ u.natDegree := by
  classical
  let a : K → Polynomial Geom := fun γ => extend (s γ)
  have hinj : Set.InjOn a (Γ : Set K) :=
    fun _ hx _ hy heq => h.distinct hx hy (Polynomial.map_injective embed embed.injective heq)
  have hb : (Γ.image a).card ≤ u.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro b hb
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
    exact (Polynomial.mem_roots hu).mpr (hr γ hγ)
  rwa [Finset.card_image_of_injOn hinj] at hb

private theorem first_count_2276 {top : Fin 17} {w Γ s} (h : Messages2276 w Γ s)
    (q : Row 2) (hq : FirstRow2276 top q) (hr : ∀ γ ∈ Γ, atJet q (extend (s γ)) = 0) :
    gap2276 * Γ.card ≤
      err2276 * firstMixedBudget2276 top + gap2276 * (firstWidth2276 top * firstWidth2276 top) := by
  classical
  obtain ⟨n, f, u, hf, hu, hd, hc⟩ := first_elim_2276 q hq
  let ordinary := Γ.filter fun γ => u.eval (extend (s γ)) = 0
  let regular := Γ.filter fun γ => ∃ i, RegularAt 1 (f i) (extend (s γ))
  have hr₀ : ordinary.card ≤ firstWidth2276 top * (firstWidth2276 top - 1) :=
    (roots_card_le_2276 (h.mono (Finset.filter_subset _ _)) u hu
      (fun _ hγ => (Finset.mem_filter.mp hγ).2)).trans hd
  obtain ⟨C, hC, hn, hcap⟩ := first_order_cover_2276 (top := top)
    (h.mono (Finset.filter_subset _ _)) f hf (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hr₁' : gap2276 * regular.card ≤ err2276 * C.totalCap + gap2276 * C.n :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card hC)).trans
      (nodeFamily_count_2276 C (h.mono (Finset.filter_subset _ _)))
  have covers : Γ ⊆ ordinary ∪ regular := by
    intro γ hγ
    rcases hc _ (hr γ hγ) with ho | hreg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, ho⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, hreg⟩)
  have htotal := (Finset.card_le_card covers).trans (Finset.card_union_le _ _)
  have hw : 1 ≤ firstWidth2276 top := by fin_cases top <;> decide
  have hs : firstWidth2276 top * (firstWidth2276 top - 1) + firstWidth2276 top =
      firstWidth2276 top * firstWidth2276 top := by
    calc
      _ = firstWidth2276 top * (firstWidth2276 top - 1) + firstWidth2276 top * 1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hw]
  calc
    gap2276 * Γ.card ≤ gap2276 * (ordinary.card + regular.card) := Nat.mul_le_mul_left _ htotal
    _ = gap2276 * ordinary.card + gap2276 * regular.card := Nat.mul_add ..
    _ ≤ gap2276 * (firstWidth2276 top * (firstWidth2276 top - 1)) +
        (err2276 * C.totalCap + gap2276 * C.n) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hr₀) hr₁'
    _ = err2276 * C.totalCap + gap2276 * (firstWidth2276 top * (firstWidth2276 top - 1) + C.n) := by ring
    _ ≤ err2276 * firstMixedBudget2276 top +
          gap2276 * (firstWidth2276 top * (firstWidth2276 top - 1) + firstWidth2276 top) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hcap) (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn _))
    _ = _ := by rw [hs]

private theorem proper_count_2276 {top : Fin 17} {w Γ s} (C : ProperCover2276 top w Γ s)
    (h : Messages2276 w Γ s) :
    gap2276 * Γ.card ≤
      gap2276 * mixedBudget2276 top + (err2276 + 2 * gap2276) * invariantBudget2276 top := by
  classical
  have hm := nodeFamily_count_2276 C.multiple h
  have hi := nodeFamily_count_2276 C.invariant h
  have hc := (Finset.card_le_card C.cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hmix := C.mixed; have hf := C.fresh; have hn := C.components
  dsimp only [gap2276, err2276] at hm hi ⊢
  omega

theorem lower_count_2276 {t : ℕ} (ht : t ≤ 16) {w Γ s} (h : Messages2276 w Γ s)
    (g : Row 3) (hg : LowerRow2276 t g) (hr : ∀ γ ∈ Γ, atJet g (extend (s γ)) = 0) :
    Γ.card ≤ lowerCap2276 t := by
  classical
  let top : Fin 17 := ⟨t, by omega⟩
  obtain ⟨n, f, q, hf, hq, hc⟩ := factor_cover_2276 (top := top) g hg
  let first := Γ.filter fun γ => atJet q (extend (s γ)) = 0
  let proper := Γ.filter fun γ => ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ ¬ Whole (f i)
  let whole := Γ.filter fun γ => ∃ i, RegularAt 2 (f i) (extend (s γ)) ∧ Whole (f i)
  have hfirst := first_count_2276 (top := top) (h.mono (Finset.filter_subset _ _)) q hq
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hpmsg : Messages2276 w proper s := h.mono (Finset.filter_subset _ _)
  obtain ⟨P⟩ := proper_cover_2276 (top := top) hpmsg n f hf (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hproper := proper_count_2276 P hpmsg
  have hwmsg : Messages2276 w whole s := h.mono (Finset.filter_subset _ _)
  obtain ⟨W, hW, hn, hcap⟩ := whole_cover_2276 (top := top) hwmsg n f hf
    (fun _ hγ => (Finset.mem_filter.mp hγ).2)
  have hwhole : gap2276 * whole.card ≤ err2276 * W.totalCap + gap2276 * W.n :=
    (Nat.mul_le_mul_left _ (Finset.card_le_card hW)).trans (nodeFamily_count_2276 W hwmsg)
  have hwhole' : gap2276 * whole.card ≤
      err2276 * (133378 * lowerWidth2276 top) + gap2276 * lowerWidth2276 top :=
    hwhole.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hcap) (Nat.mul_le_mul_left _ hn))
  have covers : Γ ⊆ first ∪ proper ∪ whole := by
    intro γ hγ
    rcases hc _ (hr γ hγ) with hlow | ⟨i, hreg⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hlow⟩))
    by_cases hw : Whole (f i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, i, hreg, hw⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hγ, i, hreg, hw⟩))
  have htotal := (Finset.card_le_card covers).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hnumeric_all : ∀ k : Fin 17,
      err2276 * firstMixedBudget2276 k + gap2276 * (firstWidth2276 k * firstWidth2276 k) +
        (gap2276 * mixedBudget2276 k + (err2276 + 2 * gap2276) * invariantBudget2276 k) +
        (err2276 * (133378 * lowerWidth2276 k) + gap2276 * lowerWidth2276 k) ≤
      gap2276 * lowerCap2276 k.val := by
    decide
  have hnum := hnumeric_all top
  have hcomb : gap2276 * Γ.card ≤ gap2276 * lowerCap2276 t := calc
    gap2276 * Γ.card ≤ gap2276 * (first.card + proper.card + whole.card) := Nat.mul_le_mul_left _ htotal
    _ = gap2276 * first.card + gap2276 * proper.card + gap2276 * whole.card := by ring
    _ ≤ (err2276 * firstMixedBudget2276 top + gap2276 * (firstWidth2276 top * firstWidth2276 top)) +
        (gap2276 * mixedBudget2276 top + (err2276 + 2 * gap2276) * invariantBudget2276 top) +
        (err2276 * (133378 * lowerWidth2276 top) + gap2276 * lowerWidth2276 top) :=
      Nat.add_le_add (Nat.add_le_add hfirst hproper) hwhole'
    _ ≤ gap2276 * lowerCap2276 top.val := hnum
  exact Nat.le_of_mul_le_mul_left hcomb (by decide : 0 < gap2276)

end
end Koala6974.Left2276Lower
