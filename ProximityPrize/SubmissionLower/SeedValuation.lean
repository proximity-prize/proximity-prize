-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.SliceRegularity
import ProximityPrize.SubmissionLower.SliceEmbeddings
import ProximityPrize.SubmissionLower.SliceMarkLift
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit true
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial BigOperators
set_option maxHeartbeats 800000
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
variable (R : PrimitiveRoot C₀ J g)
def width : ℕ :=
  (Finset.univ.sup fun j : Fin (g + 1) => (R.equation.coeff j).natDegree) + 1
abbrev size := (g + 1) * width R
def coeff (i : Fin (size R)) : ConstantSeedField C₀ :=
  let jk := finProdFinEquiv.symm i
  (R.equation.coeff jk.1).coeff jk.2
private theorem coeff_natDegree_lt (j : Fin (g + 1)) :
    (R.equation.coeff j).natDegree < width R :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin (g + 1) =>
    (R.equation.coeff i).natDegree) (Finset.mem_univ j))
theorem coeff_nonzero : ∃ i, coeff R i ≠ 0 := by
  have hR : R.equation ≠ 0 := by
    intro h
    exact R.irreducible.ne_zero (by simp [h])
  let j : Fin (g + 1) := ⟨R.equation.natDegree, by rw [R.degree]; omega⟩
  let k : Fin (width R) := ⟨(R.equation.coeff j).natDegree, coeff_natDegree_lt R j⟩
  refine ⟨finProdFinEquiv (j, k), ?_⟩
  simpa [coeff, j, k, Polynomial.coeff_natDegree] using
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hR)
private def tuplePolynomial {F : Type*} [Semiring F] {n : ℕ} (v : Fin n → F) : (Polynomial F) :=
  ∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)
private theorem tupleCoeff {F : Type*} [Semiring F] {n : ℕ} (v : Fin n → F) (k : ℕ) :
    (tuplePolynomial v).coeff k = if h : k < n then v ⟨k, h⟩ else 0 := by
  rw [tuplePolynomial, Polynomial.finsetSum_coeff]
  split_ifs with h
  · refine (Finset.sum_eq_single (⟨k, h⟩ : Fin n) ?_ (fun hn => (hn (Finset.mem_univ _)).elim)).trans ?_
    · intro b _ hb
      exact Polynomial.coeff_monomial_of_ne _ (fun he => hb (Fin.ext he.symm))
    · exact Polynomial.coeff_monomial_same _ _
  · exact Finset.sum_eq_zero (fun b _ =>
      Polynomial.coeff_monomial_of_ne _ (fun he => h (he.symm ▸ b.isLt)))
private theorem tupleCoeff_lt {F : Type*} [Semiring F] {n : ℕ} (v : Fin n → F)
    {k : ℕ} (h : k < n) : (tuplePolynomial v).coeff k = v ⟨k, h⟩ := by
  rw [tupleCoeff, dite_eq_left h]
private theorem tupleCoeff_ge {F : Type*} [Semiring F] {n : ℕ} (v : Fin n → F)
    {k : ℕ} (h : n ≤ k) : (tuplePolynomial v).coeff k = 0 := by
  rw [tupleCoeff, dite_eq_right (Nat.not_lt.mpr h)]
private def chartEquation : FamilyEquation (size R) :=
  tuplePolynomial (n := g + 1) fun j =>
    tuplePolynomial (n := width R) fun k => MvPolynomial.X (finProdFinEquiv (j, k))
private theorem chartEquation_degree : FamilyDegree (chartEquation R) g := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ h => tupleCoeff_ge _ h), ?_⟩
  intro j k
  unfold chartEquation
  by_cases hj : j < g + 1
  · rw [tupleCoeff_lt _ hj]
    by_cases hk : k < width R
    · simp [tupleCoeff_lt _ hk]
    · simp [tupleCoeff_ge _ (Nat.le_of_not_gt hk)]
  · simp [tupleCoeff_ge _ (Nat.le_of_not_gt hj)]
def chartDenominator (ℓ : Fin (size R) → L) : ConstantSeedField C₀ :=
  ∑ i, constToSeed C₀ (ℓ i) * coeff R i
def makeChart (ℓ : Fin (size R) → L) (h : chartDenominator R ℓ ≠ 0) :
    CoefficientChart R (size R) where
  coordinate i := coeff R i / chartDenominator R ℓ
  scale := Units.mk0 (chartDenominator R ℓ)⁻¹ (inv_ne_zero h)
  equation := chartEquation R
  degree := chartEquation_degree R
  generic_eq := by
    apply Polynomial.ext
    intro j
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_C_mul,
      Units.val_mk0]
    by_cases hj : j < g + 1
    · let j' : Fin (g + 1) := ⟨j, hj⟩
      rw [chartEquation, tupleCoeff_lt _ hj]
      by_cases hk : k < width R
      · rw [tupleCoeff_lt _ hk]
        rw [MvPolynomial.eval₂Hom_X']
        simp only [coeff, Equiv.symm_apply_apply, div_eq_mul_inv]
        exact mul_comm _ _
      · rw [tupleCoeff_ge _ (Nat.le_of_not_gt hk),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((coeff_natDegree_lt R j').trans_le (Nat.le_of_not_gt hk))]
        rw [map_zero, mul_zero]
    · have hr : R.equation.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [R.degree]; omega)
      rw [chartEquation, tupleCoeff_ge _ (Nat.le_of_not_gt hj),
        Polynomial.coeff_zero, map_zero, hr, Polynomial.coeff_zero, mul_zero]
  coordinates_are_coefficients := by
    intro i
    let jk := (finProdFinEquiv (m := g + 1) (n := width R)).symm i
    refine ⟨jk.1, jk.2, ?_⟩
    simp only [coeff, jk, div_eq_mul_inv, Polynomial.coeff_C_mul, Units.val_mk0]
    exact mul_comm _ _
  normalized := by
    refine ⟨ℓ, ?_⟩
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    exact div_self h
private theorem exists_pivot {F : Type*} [Field F] (V : ValuationSubring F)
    {n : ℕ} (a : Fin n → F) (ha : ∃ i, a i ≠ 0) :
    ∃ j, a j ≠ 0 ∧ ∀ i, a i / a j ∈ V := by
  classical
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (a i))
    ⟨i, Finset.mem_univ _⟩
  have hpos := (Valuation.pos_iff V.valuation).2 hi
  have hjpos := hpos.trans_le (hj i (Finset.mem_univ i))
  have hjn : a j ≠ 0 := (Valuation.pos_iff V.valuation).1 hjpos
  refine ⟨j, hjn, fun i => (V.valuation_le_one_iff _).1 ?_⟩
  rw [map_div₀, div_le_iff₀ hjpos, one_mul]
  exact hj i (Finset.mem_univ i)
private theorem tupleEval {F : Type*} [CommSemiring F] {n : ℕ}
    (a : Fin n → F) (x : F) :
    (tuplePolynomial a).eval x = ∑ i : Fin n, x ^ (i : ℕ) * a i := by
  rw [tuplePolynomial, Polynomial.eval_finsetSum]
  simp [Polynomial.eval_monomial, mul_comm]
private theorem tuple_ne_zero {F : Type*} [Semiring F] {n : ℕ}
    (a : Fin n → F) (ha : ∃ i, a i ≠ 0) : tuplePolynomial a ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  intro h
  have hc := congrArg (fun p : (Polynomial F) => p.coeff i) h
  exact hi (by simpa only [tupleCoeff_lt _ i.isLt, Polynomial.coeff_zero]
    using hc)
private theorem linearForm {ι : Type*} [Finite ι] {n : ℕ}
    (a : Fin n → ConstantSeedField C₀) (ha : ∃ i, a i ≠ 0)
    (b : ι → Fin n → L) (hb : ∀ j, ∃ i, b j i ≠ 0) :
    ∃ ℓ : Fin n → L, (∑ i, constToSeed C₀ (ℓ i) * a i) ≠ 0 ∧
      ∀ j, (∑ i, ℓ i * b j i) ≠ 0 := by
  have hF : ∀ᶠ x : L in Filter.cofinite,
      (tuplePolynomial a).eval (constToSeed C₀ x) ≠ 0 := by
    have hf := ((Polynomial.finite_setOfPred_isRoot (tuple_ne_zero a ha)).preimage
      (constToSeed C₀).injective.injOn).compl_mem_cofinite
    exact Filter.Eventually.mono hf (fun _ h => by
      simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot] using h)
  have hL : ∀ᶠ x : L in Filter.cofinite, ∀ j,
      (tuplePolynomial (b j)).eval x ≠ 0 :=
    Filter.eventually_all.2 fun j => Polynomial.eventually_eval_ne_zero_cofinite
      (tuple_ne_zero (b j) (hb j))
  obtain ⟨x, hx, hy⟩ := (hF.and hL).exists
  refine ⟨fun i => x ^ (i : ℕ), ?_, ?_⟩
  · rw [tupleEval] at hx
    simpa only [map_pow] using hx
  · intro j
    rw [← tupleEval]
    exact hy j
theorem commonChart {ι : Type*} [Finite ι] (z : ι → K) (S : ι → (Polynomial K))
    (M : ∀ j, MarkLift (C₀ := C₀) R (z j) (S j)) (hM : ∀ j, (M j).ConstantResidues) :
    ∃ A : CoefficientChart R (size R),
      ∀ j i, seedInRoot (C₀ := C₀) R (A.coordinate i) ∈ (M j).V := by
  classical
  let a (i : Fin (size R)) := seedInRoot (C₀ := C₀) R (coeff R i)
  have ha : ∃ i, a i ≠ 0 := by
    obtain ⟨i, hi⟩ := coeff_nonzero R
    exact ⟨i, (map_ne_zero (seedInRoot (C₀ := C₀) R)).2 hi⟩
  choose pivot hp hv using fun j => exists_pivot (M j).V a ha
  let u (j : ι) (i : Fin (size R)) : (M j).V := ⟨a i / a (pivot j), hv j i⟩
  have hu (j : ι) (i : Fin (size R)) :
      ∃ k : L, IsLocalRing.residue (M j).V (u j i) =
        IsLocalRing.residue (M j).V ((M j).constant k) := by
    have he : seedInRoot (C₀ := C₀) R (coeff R i / coeff R (pivot j)) = a i / a (pivot j) := by
      simp [a]
    obtain ⟨k, hk⟩ := hM j (coeff R i / coeff R (pivot j)) (by rw [he]; exact hv j i)
    have hsub : u j i = ⟨seedInRoot (C₀ := C₀) R (coeff R i / coeff R (pivot j)),
        by rw [he]; exact hv j i⟩ := Subtype.ext he.symm
    exact ⟨k, hsub ▸ hk⟩
  choose b hb using hu
  have hb₀ (j : ι) : ∃ i, b j i ≠ 0 := by
    refine ⟨pivot j, ?_⟩
    have hu1 : u j (pivot j) = 1 := Subtype.ext (div_self (hp j))
    intro hzero
    simpa [hzero, hu1] using hb j (pivot j)
  obtain ⟨ℓ, hℓ, hℓb⟩ := linearForm (coeff R) (coeff_nonzero R) b hb₀
  refine ⟨makeChart R ℓ hℓ, ?_⟩
  intro j i
  let d : (M j).V := ∑ k, (M j).constant (ℓ k) * u j k
  have hd : IsUnit d := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have he := (map_ne_zero ((IsLocalRing.residue (M j).V).comp (M j).constant)).2 (hℓb j)
    letI : AddMonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V) := RingHomClass.toAddMonoidHomClass
    letI : MonoidHomClass (↥(M j).V →+* IsLocalRing.ResidueField ↥(M j).V) ↥(M j).V (IsLocalRing.ResidueField ↥(M j).V) := RingHomClass.toMonoidHomClass
    simpa [d, hb j, map_sum, map_mul, RingHom.comp_apply] using he
  have hconst (k : L) : ((M j).constant k : RootField (C₀ := C₀) R) =
      seedInRoot (C₀ := C₀) R (constToSeed C₀ k) := by
    change ((M j).V.toSubring.subtype.comp (M j).ambient)
      (MvPolynomial.C (algebraMap L FX k)) = _
    rw [(M j).generic_eq]
    simp only [generic, RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_C,
      AdjoinRoot.mk_C]
    change AdjoinRoot.of (rootEquation (C₀ := C₀) R) (extendX C₀ (algebraMap L FX k)) = _
    unfold seedInRoot
    rw [RingHom.comp_apply]
    congr 1
    rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
    unfold extendX IsFractionRing.map
    rw [IsLocalization.map_eq]
    simp [insertConstant, insertX]
  have hdval : (d : RootField (C₀ := C₀) R) = seedInRoot (C₀ := C₀) R (chartDenominator R ℓ) / a (pivot j) := by
    change (M j).V.toSubring.subtype d = _
    letI : AddMonoidHomClass (↥(M j).V →+* RootField (C₀ := C₀) R) ↥(M j).V (RootField (C₀ := C₀) R) := RingHomClass.toAddMonoidHomClass
    letI : MonoidHomClass (↥(M j).V →+* RootField (C₀ := C₀) R) ↥(M j).V (RootField (C₀ := C₀) R) := RingHomClass.toMonoidHomClass
    simp only [d, chartDenominator, map_sum, map_mul, Finset.sum_div, mul_div_assoc]
    exact Finset.sum_congr rfl (fun k _ => congrArg₂ (· * ·) (hconst (ℓ k)) rfl)
  have hdv := ((M j).V.valuation_eq_one_iff d).1 hd
  rw [hdval] at hdv
  have hcancel : seedInRoot (C₀ := C₀) R ((makeChart R ℓ hℓ).coordinate i) =
      (a i / a (pivot j)) / (seedInRoot (C₀ := C₀) R (chartDenominator R ℓ) / a (pivot j)) := by
    change seedInRoot (C₀ := C₀) R (coeff R i / chartDenominator R ℓ) = _
    rw [map_div₀]
    exact (div_div_div_cancel_right₀ (hp j) _ _).symm
  apply ((M j).V.valuation_le_one_iff _).1
  rw [hcancel, map_div₀, hdv, div_one]
  exact (M j).V.valuation_le_one (u j i)
end
end K1_14_2_4_1_2
end
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
variable {R : PrimitiveRoot C₀ J g}
private def abscissa : FX := algebraMap (Polynomial L) FX Polynomial.X
private theorem extend_abscissa : extendX C₀ abscissa = insertX C₀ Polynomial.X := by
  unfold extendX abscissa IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertX]
private theorem extend_constant (a : L) :
    extendX C₀ (algebraMap L FX a) = insertConstant C₀ (constToSeed C₀ a) := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertConstant, insertX]
private def parameterMap (n : ℕ) : ParameterRing n →+* SourceRing n :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L FX))
    (fun i => MvPolynomial.X (some i))
private def equationInSource {n : ℕ} (A : CoefficientChart R n) : SourceRing n :=
  A.equation.eval₂ (Polynomial.eval₂RingHom (parameterMap n) (MvPolynomial.C abscissa))
    (MvPolynomial.X none)
private theorem equation_mem_source {n : ℕ} (A : CoefficientChart R n) :
    equationInSource A ∈ chartSource (C₀ := C₀) A := by
  let F := ConstantSeedX C₀
  let e := MvPolynomial.eval₂Hom (constToSeed C₀) A.coordinate
  have hp : (chartRootMap (C₀ := C₀) A).comp (parameterMap n) =
      (Polynomial.C : F →+* (Polynomial F)).comp ((insertConstant C₀).comp e) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [parameterMap, chartRootMap, extend_constant, e]
    · intro i
      simp [parameterMap, chartRootMap, e]
  have hx : (chartRootMap (C₀ := C₀) A).comp (Polynomial.eval₂RingHom (parameterMap n)
      (MvPolynomial.C abscissa)) =
      (Polynomial.C : F →+* (Polynomial F)).comp ((insertX C₀).comp (Polynomial.mapRingHom e)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [insertConstant] using RingHom.congr_fun hp a
    · simp [chartRootMap, extend_abscissa]
  change chartRootMap (C₀ := C₀) A (equationInSource A) ∈ Ideal.span {rootEquation (C₀ := C₀) R}
  rw [equationInSource, Polynomial.hom_eval₂, hx]
  have hy : chartRootMap (C₀ := C₀) A (MvPolynomial.X none) = Polynomial.X := by simp [chartRootMap]
  rw [hy]
  change (A.equation.map ((insertX C₀).comp (Polynomial.mapRingHom e))) ∈ _
  rw [← Polynomial.map_map, A.generic_eq, Polynomial.map_mul, Polynomial.map_C]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
private theorem equation_eval_mark {n : ℕ} (A : CoefficientChart R n)
    (t : Fin n → L) (S : (Polynomial K)) :
    MvPolynomial.eval (markedPoint t S) (equationInSource A) =
      algebraMap (Polynomial L) FX ((specialize A.equation t).eval (liftPoly S)) := by
  let e := MvPolynomial.eval t
  have hp : (MvPolynomial.eval (markedPoint t S)).comp (parameterMap n) =
      (algebraMap L FX).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [parameterMap, e]
    · intro i
      simp [parameterMap, markedPoint, e]
  have hx : (MvPolynomial.eval (markedPoint t S)).comp
      (Polynomial.eval₂RingHom (parameterMap n) (MvPolynomial.C abscissa)) =
      (algebraMap (Polynomial L) FX).comp (Polynomial.mapRingHom e) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [← RingHom.comp_apply, hp, RingHom.comp_apply, IsScalarTower.algebraMap_apply L (Polynomial L) FX]
      rfl
    · simp [abscissa]
  rw [equationInSource, Polynomial.hom_eval₂, hx, MvPolynomial.eval_X, markedPoint, atX]
  rw [specialize, Polynomial.eval_map, Polynomial.hom_eval₂]
section Lift
variable {z : K} {S : (Polynomial K)} (M : MarkLift (C₀ := C₀) R z S)
local notation "res" => IsLocalRing.residue M.V
local notation "inc" => M.V.toSubring.subtype
private def seedLift (i : Fin 2) : M.V :=
  M.ambient (MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 3) i))
private def ordinateLift : M.V := M.ambient (MvPolynomial.X 2)
private theorem generic_fx (x : FX) :
    inc (M.fx x) = AdjoinRoot.of (rootEquation (C₀ := C₀) R) (extendX C₀ x) := by
  change ((inc).comp M.ambient) (MvPolynomial.C x) = _
  rw [M.generic_eq]
  simp [generic, genericRootMap]
private theorem generic_seed (i : Fin 2) :
    inc (seedLift M i) = seedInRoot (C₀ := C₀) R (seedCoordinate C₀ i) := by
  change ((inc).comp M.ambient) (MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 3) i)) = _
  rw [M.generic_eq]
  fin_cases i <;> simp [generic, genericRootMap, seedInRoot]
private theorem generic_y : inc (ordinateLift M) = AdjoinRoot.root (rootEquation (C₀ := C₀) R) := by
  change ((inc).comp M.ambient) (MvPolynomial.X 2) = _
  rw [M.generic_eq]
  simp [generic, genericRootMap]
private theorem seedVector (a b y : FX) (i : Fin 2) :
    (![a, b, y] : Fin 3 → FX) (Fin.castLE (by decide : 2 ≤ 3) i) = ![a, b] i := by
  fin_cases i <;> rfl
private theorem marked_seed (i : Fin 2) :
    res (seedLift M i) = ((res).comp M.fx)
      (![seedEmbedding z, (seedEmbedding z) ^ p] i) := by
  change ((res).comp M.ambient) (MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 3) i)) = _
  rw [M.marked_eq]
  simp only [RingHom.comp_apply, rootMarkHom, MvPolynomial.eval_X]
  change res (M.fx (![seedEmbedding z, (seedEmbedding z) ^ p, atX S]
    (Fin.castLE (by decide : 2 ≤ 3) i))) =
    res (M.fx (![seedEmbedding z, (seedEmbedding z) ^ p] i))
  rw [seedVector]
private theorem marked_y : res (ordinateLift M) = ((res).comp M.fx) (atX S) := by
  change ((res).comp M.ambient) (MvPolynomial.X 2) = _
  rw [M.marked_eq]
  simp [rootMarkHom, MarkLift.fx]
private theorem eval_eq_zero {F E Q O σ : Type*} [Field F] [Field E]
    [CommRing Q] [CommRing O] (inj : O →+* Q) (hi : Function.Injective inj)
    (r : O →+* E) (k : F →+* E) (u : MvPolynomial σ F →+* O)
    (pt : σ → F) (he : r.comp u = k.comp (MvPolynomial.eval pt))
    (f : MvPolynomial σ F) (hf : (inj.comp u) f = 0) :
    MvPolynomial.eval pt f = 0 := by
  have hz : u f = 0 := hi (by simpa only [RingHom.comp_apply, map_zero] using hf)
  apply k.injective
  simpa only [RingHom.comp_apply, hz, map_zero] using (RingHom.congr_fun he f).symm
variable {n : ℕ} (A : CoefficientChart R n)
variable (q : Fin n → M.V) (t : Fin n → L)
private theorem baseMark_mem
    (hg : ∀ i, inc (q i) = seedInRoot (C₀ := C₀) R (A.coordinate i))
    (ht : ∀ i, res (q i) = res (M.constant (t i))) :
    baseMark z t ∈ MvPolynomial.zeroLocus FX (chartBase (C₀ := C₀) A) := by
  let ev := MvPolynomial.eval₂Hom M.fx (Sum.elim (seedLift M) q)
  have hgen : (inc).comp ev = (AdjoinRoot.of (rootEquation (C₀ := C₀) R)).comp (chartBaseMap (C₀ := C₀) A) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [ev, chartBaseMap] using generic_fx M x
    · intro i
      cases i with
      | inl j => simpa [ev, chartBaseMap, seedInRoot] using generic_seed M j
      | inr j => simpa [ev, chartBaseMap, seedInRoot] using hg j
  have hmark : (res).comp ev = ((res).comp M.fx).comp (MvPolynomial.eval (baseMark z t)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [ev]
    · intro i
      cases i with
      | inl j => simpa [ev, baseMark] using marked_seed M j
      | inr j => simpa [ev, MarkLift.constant, baseMark] using ht j
  apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
  intro f hf
  change MvPolynomial.eval (baseMark z t) f = 0
  apply eval_eq_zero inc Subtype.val_injective res _ ev _ hmark
  rw [hgen, RingHom.comp_apply, show chartBaseMap (C₀ := C₀) A f = 0 from hf, map_zero]
private theorem sourceMark_mem
    (hg : ∀ i, inc (q i) = seedInRoot (C₀ := C₀) R (A.coordinate i))
    (ht : ∀ i, res (q i) = res (M.constant (t i))) :
    markedPoint t S ∈ MvPolynomial.zeroLocus FX (chartSource (C₀ := C₀) A) := by
  let ev := MvPolynomial.eval₂Hom M.fx (fun i : Option (Fin n) => i.elim (ordinateLift M) q)
  have hgen : (inc).comp ev = (AdjoinRoot.mk (rootEquation (C₀ := C₀) R)).comp (chartRootMap (C₀ := C₀) A) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa [ev, chartRootMap] using generic_fx M x
    · intro i
      cases i with
      | none => simpa [ev, chartRootMap] using generic_y M
      | some j => simpa [ev, chartRootMap, seedInRoot] using hg j
  have hmark : (res).comp ev = ((res).comp M.fx).comp (MvPolynomial.eval (markedPoint t S)) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [ev]
    · intro i
      cases i with
      | none => simpa [ev, markedPoint] using marked_y M
      | some j => simpa [ev, MarkLift.constant, markedPoint] using ht j
  apply MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mpr
  intro f hf
  change MvPolynomial.eval (markedPoint t S) f = 0
  apply eval_eq_zero inc Subtype.val_injective res _ ev _ hmark
  rw [hgen, RingHom.comp_apply]
  exact AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hf)
end Lift
theorem specializeChart {n : ℕ} (A : CoefficientChart R n)
    {z : K} {S : (Polynomial K)} (M : MarkLift (C₀ := C₀) R z S) (hM : M.ConstantResidues)
    (hreg : ∀ i, seedInRoot (C₀ := C₀) R (A.coordinate i) ∈ M.V) :
    ∃ t : Fin n → L,
      baseMark z t ∈ MvPolynomial.zeroLocus FX (chartBase (C₀ := C₀) A) ∧
      markedPoint t S ∈ MvPolynomial.zeroLocus FX (chartSource (C₀ := C₀) A) ∧
      (specialize A.equation t).eval (liftPoly S) = 0 := by
  classical
  let q (i : Fin n) : M.V := ⟨seedInRoot (C₀ := C₀) R (A.coordinate i), hreg i⟩
  choose t ht using fun i => hM (A.coordinate i) (hreg i)
  have hbase := baseMark_mem M A q t (fun _ => rfl) ht
  have hsource := sourceMark_mem M A q t (fun _ => rfl) ht
  refine ⟨t, hbase, hsource, ?_⟩
  apply IsFractionRing.injective (Polynomial L) FX
  rw [map_zero, ← equation_eval_mark A t S]
  have he := (MvPolynomial.mem_zeroLocus_iff_le_ker_aeval.mp hsource) (equation_mem_source A)
  exact he
end
end K1_14_2_4_1_2
end
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
variable (R : PrimitiveRoot C₀ J g)
theorem ker_generic : RingHom.ker (generic (C₀ := C₀) R) = J := by
  refine Eq.trans ?_ R.contraction.symm
  ext f
  change AdjoinRoot.mk (rootEquation (C₀ := C₀) R) (genericRootMap C₀ f) = 0 ↔
    genericRootMap C₀ f ∈ Ideal.span {rootEquation (C₀ := C₀) R}
  rw [AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton]
private theorem liftEvaluation {A F E : Type*} [CommRing A] [Field F] [Field E]
    (j : A →+* F) (m : A →+* E) (s : E →+* A)
    (hm : RingHom.ker j ≤ RingHom.ker m) (hs : m.comp s = RingHom.id E) :
    ∃ (V : ValuationSubring F) (a : A →+* V),
      V.toSubring.subtype.comp a = j ∧
      (IsLocalRing.residue V).comp a = ((IsLocalRing.residue V).comp (a.comp s)).comp m := by
  let B := j.range
  let q : A →+* B := j.rangeRestrict
  let e : A ⧸ RingHom.ker j →+* E := Ideal.Quotient.lift _ m hm
  let mB : B →+* E := e.comp j.quotientKerEquivRange.symm.toRingHom
  have hq (f : A) : mB (q f) = m f := by
    change e (j.quotientKerEquivRange.symm (j.rangeRestrict f)) = _
    rw [RingHom.quotientKerEquivRange, RingEquiv.symm_trans_apply,
      RingHom.quotientKerEquivOfSurjective_symm_apply j.rangeRestrict_surjective,
      Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk]
    rfl
  obtain ⟨V, hBV, hnon⟩ := (RingHom.ker mB).image_subset_nonunits_valuationSubring
    (RingHom.ker_ne_top mB)
  let a : A →+* V := j.codRestrict V.toSubring (fun f => hBV ⟨f, rfl⟩)
  refine ⟨V, a, rfl, ?_⟩
  apply RingHom.ext
  intro f
  let b : A := f - s (m f)
  have hb : q b ∈ RingHom.ker mB := by
    change mB (q b) = 0
    rw [hq]
    simp only [b, map_sub, ← RingHom.comp_apply m s, hs, RingHom.id_apply, sub_self]
  have hv : a b ∈ IsLocalRing.maximalIdeal V :=
    V.coe_mem_nonunits_iff.mp (hnon ⟨q b, hb, rfl⟩)
  have hz := (IsLocalRing.residue_eq_zero_iff _).2 hv
  simpa only [b, map_sub, sub_eq_zero, RingHom.comp_apply] using hz
theorem exists_markLift {z : K} {S : (Polynomial K)} (hm : OnRoot J z S) :
    Nonempty (MarkLift (C₀ := C₀) R z S) := by
  have hk : RingHom.ker (generic (C₀ := C₀) R) ≤ RingHom.ker (rootMarkHom z S) :=
    (ker_generic R).symm ▸ hm
  have hc : (rootMarkHom z S).comp MvPolynomial.C = RingHom.id FX := by
    apply RingHom.ext
    intro x
    simp [rootMarkHom]
  obtain ⟨V, a, hgen, hmark⟩ :=
    liftEvaluation (generic (C₀ := C₀) R) (rootMarkHom z S) MvPolynomial.C hk hc
  exact ⟨⟨V, a, hgen, hmark⟩⟩
end
end K1_14_2_4_1_2
end
section
namespace K1_14_2_4_1_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4 K1_14_2_4_1
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
def c1 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)],
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    ∃ i : Fin 2, IsTranscendenceBasis L (fun _ : Unit => seedCoordinate C₀ i)
def c2 : Prop :=
  ∀ (C₀ : ConstantSeeds) [Fact (Irreducible C₀)] (J : Ideal RootAmbient) (g : ℕ)
    (R : PrimitiveRoot C₀ J g) (z : K) (S : (Polynomial K)) (M : MarkLift (C₀ := C₀) R z S) (i : Fin 2),
    letI : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
    IsTranscendenceBasis L (fun _ : Unit => seedCoordinate C₀ i) →
    M.ConstantResidues
theorem of_children (h1 : c1) (h2 : c2) : K1_14_2_4_1.c2 := by
  classical
  intro C₀ _ J g R T z s hmark
  obtain ⟨i, hi⟩ := h1 C₀
  let I := ↥(T : Set K)
  let M (j : I) : MarkLift (C₀ := C₀) R (z j) (s j) :=
    Classical.choice (exists_markLift R (hmark j j.property))
  have hM (j : I) : (M j).ConstantResidues := h2 C₀ J g R (z j) (s j) (M j) i hi
  obtain ⟨A, hreg⟩ := commonChart R (z ∘ (Subtype.val : I → K)) (s ∘ Subtype.val) M hM
  choose t ht using fun j : I => specializeChart A (M j) (hM j) (hreg j)
  let p (γ : K) := if hγ : γ ∈ T then t ⟨γ, hγ⟩ else fun _ => 0
  refine ⟨size R, A, p, ?_, ?_, ?_⟩
  · intro γ hγ
    simpa only [p, dite_eq_left hγ] using (ht ⟨γ, hγ⟩).1
  · intro γ hγ
    simpa only [p, dite_eq_left hγ] using (ht ⟨γ, hγ⟩).2.1
  · intro γ hγ
    simpa only [p, dite_eq_left hγ] using (ht ⟨γ, hγ⟩).2.2
end
end K1_14_2_4_1_2
end
section
namespace K1_14_2_4_1_2_2
noncomputable section
open K1 K1_14 K1_14_2 K1_14_2_4_1 K1_14_2_4_1_2
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
private theorem residue_isAlgebraic {k F E : Type} [Field k] [Field F] [Field E]
    [Algebra k F] (f : F →+* E) (V : ValuationSubring E) (c : k →+* V)
    (hc : ∀ b, (c b : E) = f (algebraMap k F b))
    {t d : F} (ht : IsTranscendenceBasis k (fun _ : Unit => t))
    (hd : d ≠ 0) (u : V) (hu : (u : E) = f d) (hu0 : IsLocalRing.residue V u = 0)
    (a : F) (x : V) (hx : (x : E) = f a) :
    letI : Algebra k (IsLocalRing.ResidueField V) :=
      ((IsLocalRing.residue V).comp c).toAlgebra
    IsAlgebraic k (IsLocalRing.residue V x) := by
  classical
  let res := IsLocalRing.residue V
  let _ : Algebra k (IsLocalRing.ResidueField V) := (res.comp c).toAlgebra
  by_contra htr
  have hres (q : (Polynomial k)) (hq : q ≠ 0) : res (q.eval₂ c x) ≠ 0 := by
    rw [Polynomial.hom_eval₂]
    exact fun h => hq ((transcendental_iff.mp htr) q h)
  have hinc : V.toSubring.subtype.comp c = f.comp (algebraMap k F) :=
    RingHom.ext hc
  have hval (q : (Polynomial k)) :
      V.toSubring.subtype (q.eval₂ c x) = f (Polynomial.aeval a q) := by
    rw [Polynomial.hom_eval₂, hinc, show V.toSubring.subtype x = f a from hx,
      Polynomial.aeval_def, Polynomial.hom_eval₂]
  have ha : Transcendental k a := transcendental_iff.mpr fun q hq => by
    by_contra hq0
    have he : q.eval₂ c x = 0 := by
      apply V.toSubring.subtype_injective
      rw [hval, hq, map_zero, map_zero]
    exact hres q hq0 (by rw [he, map_zero])
  have haBasis : IsTranscendenceBasis k (fun _ : Unit => a) :=
    ((algebraicIndependent_singleton_iff ()).mpr ha).isTranscendenceBasis_of_trdeg_le_of_finite
      ht.cardinalMk_eq_trdeg.ge
  let A := Algebra.adjoin k (Set.range (fun _ : Unit => a))
  have halg : Algebra.IsAlgebraic A F := haBasis.isAlgebraic
  have hrange : Set.range (fun _ : Unit => a) = {a} := by simp
  let v := V.valuation.comap f
  let _ : v.IsTrivialOn A := by
    constructor
    intro b hb
    have hmem : (b : F) ∈ Algebra.adjoin k ({a} : Set F) := by
      rw [← hrange]
      exact b.property
    obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval k a hmem
    have hq0 : q ≠ 0 := by
      intro h
      apply hb
      apply Subtype.ext
      simpa [h] using hq.symm
    have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit (q.eval₂ c x)).mp (hres q hq0)
    change V.valuation (f (b : F)) = 1
    rw [← hq, ← hval]
    exact (V.valuation_eq_one_iff _).mp hunit
  have hdv : v d ≠ 1 := by
    intro h
    have he : V.valuation (u : E) = 1 := by
      rw [hu]
      exact h
    exact (IsLocalRing.residue_ne_zero_iff_isUnit u).mpr
      ((V.valuation_eq_one_iff u).mpr he) hu0
  exact (v.transcendental_of_ne_one _ d hd hdv) (halg.isAlgebraic d)
private theorem residue_eq_constant {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    [Algebra k E] {x : E} (hx : IsAlgebraic k x) : ∃ b : k, x = algebraMap k E b := by
  let A := IntermediateField.adjoin k ({x} : Set E)
  let _ : Algebra.IsAlgebraic k A := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have hA : A = ⊥ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A
  have hxA : x ∈ A := IntermediateField.subset_adjoin k _ (Set.mem_singleton x)
  rw [hA] at hxA
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hxA
  exact ⟨b, hb.symm⟩
variable {C₀ : ConstantSeeds} [Fact (Irreducible C₀)] {J : Ideal RootAmbient} {g : ℕ}
variable {R : PrimitiveRoot C₀ J g} {z : K} {S : (Polynomial K)} (M : MarkLift (C₀ := C₀) R z S)
private theorem generic_constant (b : L) :
    (M.constant b : RootField (C₀ := C₀) R) = seedInRoot (C₀ := C₀) R (constToSeed C₀ b) := by
  change (M.V.toSubring.subtype.comp M.ambient) (MvPolynomial.C (algebraMap L FX b)) = _
  rw [M.generic_eq]
  simp only [K1_14_2_4_1_2.generic, RingHom.comp_apply, genericRootMap, MvPolynomial.eval₂Hom_C,
    AdjoinRoot.mk_C]
  change AdjoinRoot.of (rootEquation (C₀ := C₀) R) (extendX C₀ (algebraMap L FX b)) = _
  unfold seedInRoot
  rw [RingHom.comp_apply]
  congr 1
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  unfold extendX IsFractionRing.map
  rw [IsLocalization.map_eq]
  simp [insertConstant, insertX]
private def seedVariable (i : Fin 2) : RootAmbient :=
  MvPolynomial.X (Fin.castLE (by decide : 2 ≤ 3) i)
private theorem generic_coordinate (i : Fin 2) :
    (M.ambient (seedVariable i) : RootField (C₀ := C₀) R) = seedInRoot (C₀ := C₀) R (seedCoordinate C₀ i) := by
  change (M.V.toSubring.subtype.comp M.ambient) (seedVariable i) = _
  rw [M.generic_eq]
  fin_cases i <;> simp [seedVariable, K1_14_2_4_1_2.generic, genericRootMap, seedInRoot]
private def markedConstant (z : K) (i : Fin 2) : L :=
  ![algebraMap K L z, (algebraMap K L z) ^ p] i
private theorem seedEmbedding_eq (z : K) :
    seedEmbedding z = algebraMap L FX (algebraMap K L z) := by
  rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
  rfl
private theorem markVector (a : L) (e : ℕ) (y : FX) (i : Fin 2) :
    (![algebraMap L FX a, (algebraMap L FX a) ^ e, y] : Fin 3 → FX)
      (Fin.castLE (by decide : 2 ≤ 3) i) = algebraMap L FX (![a, a ^ e] i) := by
  fin_cases i
  · rfl
  · exact (map_pow (algebraMap L FX) a e).symm
private theorem marked_coordinate (i : Fin 2) :
    IsLocalRing.residue M.V (M.ambient (seedVariable i)) =
      IsLocalRing.residue M.V (M.constant (markedConstant z i)) := by
  change ((IsLocalRing.residue M.V).comp M.ambient) (seedVariable i) = _
  rw [M.marked_eq]
  simp only [seedVariable, RingHom.comp_apply, rootMarkHom, MvPolynomial.eval_X]
  change IsLocalRing.residue M.V (M.fx (![seedEmbedding z, (seedEmbedding z) ^ p, atX S]
    (Fin.castLE (by decide : 2 ≤ 3) i))) =
    IsLocalRing.residue M.V (M.fx (algebraMap L FX (markedConstant z i)))
  rw [seedEmbedding_eq, markVector]
  rfl
theorem proof : K1_14_2_4_1_2.c2 := by
  intro C₀ _ J g R z S M i
  let _ : Algebra L (ConstantSeedField C₀) := (constToSeed C₀).toAlgebra
  intro hi a ha
  let t := seedCoordinate C₀ i
  let b := markedConstant z i
  let d := t - algebraMap L (ConstantSeedField C₀) b
  have hd : d ≠ 0 := by
    have htr : Transcendental L t := hi.1.transcendental ()
    intro h
    refine htr ⟨Polynomial.X - Polynomial.C b, Polynomial.X_sub_C_ne_zero b, ?_⟩
    simpa using h
  let u : M.V := M.ambient (seedVariable i) - M.constant b
  have hu : (u : RootField (C₀ := C₀) R) = seedInRoot (C₀ := C₀) R d := by
    change (M.ambient (seedVariable i) : RootField (C₀ := C₀) R) - (M.constant b : RootField (C₀ := C₀) R) = _
    simp only [generic_coordinate, generic_constant, d, t, map_sub]
    rfl
  have hu0 : IsLocalRing.residue M.V u = 0 := by
    change IsLocalRing.residue M.V (M.ambient (seedVariable i) - M.constant b) = 0
    rw [RingHom.map_sub, marked_coordinate, sub_self]
  let x : M.V := ⟨seedInRoot (C₀ := C₀) R a, ha⟩
  let _ : Algebra L (IsLocalRing.ResidueField M.V) :=
    ((IsLocalRing.residue M.V).comp M.constant).toAlgebra
  have hx := residue_isAlgebraic (seedInRoot (C₀ := C₀) R) M.V M.constant (generic_constant M)
    hi hd u hu hu0 a x rfl
  exact residue_eq_constant hx
end
end K1_14_2_4_1_2_2
end
section
namespace K1_14_2_4_1_2_1
noncomputable section
open K1_14 K1_14_2_4_1
open MvPolynomial
local instance seedAlgebra (C₀ : ConstantSeeds) : Algebra L (ConstantSeedField C₀) :=
  (constToSeed C₀).toAlgebra
variable (C₀ : ConstantSeeds)
private theorem seed_aeval (f : ConstantSeeds) :
    aeval (seedCoordinate C₀) f =
      algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)
        (Ideal.Quotient.mk (constantIdeal C₀) f) := by
  let q : ConstantSeeds →ₐ[L] ConstantSeedField C₀ :=
    ⟨(algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀)).comp
      (Ideal.Quotient.mk (constantIdeal C₀)), fun _ => rfl⟩
  have hq : aeval (seedCoordinate C₀) = q :=
    MvPolynomial.algHom_ext fun i => aeval_X (seedCoordinate C₀) i
  exact DFunLike.congr_fun hq f
private theorem seed_aeval_eq_zero (f : ConstantSeeds) :
    aeval (seedCoordinate C₀) f = 0 ↔ C₀ ∣ f := by
  rw [seed_aeval]
  rw [map_eq_zero_iff _ (IsFractionRing.injective (ConstantSeedRing C₀) (ConstantSeedField C₀)),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
variable [hC : Fact (Irreducible C₀)]
private theorem independent_coordinate {i j : Fin 2} (hij : i ≠ j) (hj : j ∈ C₀.vars) :
    AlgebraicIndependent L (fun _ : Unit => seedCoordinate C₀ i) := by
  classical
  refine algebraicIndependent_iff.mpr fun f hf => ?_
  let r : Unit → Fin 2 := fun _ => i
  have hz : aeval (seedCoordinate C₀) (rename r f) = 0 := by
    rw [aeval_rename]
    exact hf
  obtain ⟨g, hg⟩ := (seed_aeval_eq_zero C₀ _).mp hz
  by_contra hf0
  have hr : rename r f ≠ 0 := by
    intro h
    apply hf0
    apply rename_injective r (Function.injective_of_subsingleton _)
    simpa only [map_zero] using h
  have hg0 : g ≠ 0 := by
    intro h
    exact hr (by simp [hg, h])
  have hd : (rename r f).degreeOf j = 0 := by
    by_contra hd
    obtain ⟨a, _, ha⟩ := mem_vars_rename r f (mem_vars_iff_degreeOf_ne_zero.mpr hd)
    exact hij ha
  rw [hg, degreeOf_mul_eq hC.out.ne_zero hg0] at hd
  exact (mem_vars_iff_degreeOf_ne_zero.mp hj) (Nat.eq_zero_of_add_eq_zero_right hd)
private theorem algebraic_of_coordinates
    (A : Subalgebra L (ConstantSeedField C₀))
    (h : ∀ i, IsAlgebraic A (seedCoordinate C₀ i)) :
    Algebra.IsAlgebraic A (ConstantSeedField C₀) := by
  have hle : Algebra.adjoin L (Set.range (seedCoordinate C₀)) ≤
      (Subalgebra.algebraicClosure A (ConstantSeedField C₀)).restrictScalars L := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact h i
  have him (a : ConstantSeedRing C₀) :
      IsAlgebraic A (algebraMap (ConstantSeedRing C₀) (ConstantSeedField C₀) a) := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := constantIdeal C₀) a
    apply hle
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, seed_aeval C₀ f⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective (ConstantSeedRing C₀) x
  rw [div_eq_mul_inv]
  exact (him r).mul (him s).inv
theorem proof : K1_14_2_4_1_2.c1 := by
  classical
  intro C₀ hC
  have hvars : C₀.vars.Nonempty := by
    by_contra h
    have hconst := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    have hcoeff : C₀.coeff 0 ≠ 0 := by
      intro he
      exact hC.out.ne_zero (by simpa only [he, map_zero] using hconst)
    exact hC.out.not_isUnit (hconst ▸ (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C)
  obtain ⟨j, hj⟩ := hvars
  let i := j.succAbove (0 : Fin 1)
  have hcover (k : Fin 2) : k = i ∨ k = j := by
    by_cases hk : k = j
    · exact Or.inr hk
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
      exact Or.inl (congrArg j.succAbove (Subsingleton.elim l 0))
  let x : Unit → ConstantSeedField C₀ := fun _ => seedCoordinate C₀ i
  have hi : AlgebraicIndependent L x := independent_coordinate C₀ (j.succAbove_ne 0) hj
  refine ⟨i, hi.isTranscendenceBasis_iff_isAlgebraic.mpr ?_⟩
  let A := Algebra.adjoin L (Set.range x)
  change Algebra.IsAlgebraic A (ConstantSeedField C₀)
  have hjalg : IsAlgebraic A (seedCoordinate C₀ j) := by
    by_contra h
    have hind := (hi.option_iff_transcendental (seedCoordinate C₀ j)).mpr h
    let e : Fin 2 ≃ Option Unit :=
      (finSuccEquiv' j).trans (Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit))
    have hindices : (fun o : Option Unit => o.elim (seedCoordinate C₀ j) x) ∘ e =
        seedCoordinate C₀ := by
      funext k
      rcases hcover k with rfl | rfl
      · simp [e, i, x, finSuccEquiv'_succAbove]
      · simp [e, finSuccEquiv'_at]
    have hpair : AlgebraicIndependent L (seedCoordinate C₀) :=
      hindices ▸ hind.comp e e.injective
    exact hC.out.ne_zero (hpair.eq_zero_of_aeval_eq_zero C₀
      ((seed_aeval_eq_zero C₀ C₀).mpr (dvd_refl C₀)))
  apply algebraic_of_coordinates C₀ A
  intro k
  rcases hcover k with rfl | rfl
  · exact isAlgebraic_algebraMap (⟨seedCoordinate C₀ i, Algebra.subset_adjoin ⟨(), rfl⟩⟩ : A)
  · exact hjalg
end
end K1_14_2_4_1_2_1
end
end
