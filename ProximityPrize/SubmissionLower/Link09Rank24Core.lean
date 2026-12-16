import ProximityPrize.SubmissionLower.Link09Taper

-- Jet4_PrimaryRow4_24000_Rank
set_option Elab.async false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
namespace Koala6978.Jet4.Row4Bank24000
section TaperAndPivot
noncomputable section
open K1_13 K1_13_2 K1_13_2_2
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2_2 (rank_zero_of_order_nonpos lower_le_kernel)
open P0_9_2 (high_monomial_vanishes)
open K1_13_2 (finrank_finset_sup_le)
open scoped BigOperators
def fineExponents (F : Flag) : Set JetExp :=
  { e | (e.weight gradeWeight : ℤ) = F.degree ∧
    F.lower ≤ (e.weight oldWeight : ℤ) ∧
    (e.weight oldWeight : ℤ) ≤ F.upper ∧ (e 3 : ℤ) ≤ F.cap ∧
    e 2 + e 3 ≤ 6049 ∧ e 2 + 2 * e 3 ≤ 7679 }
theorem fineExponents_finite (F : Flag) : (fineExponents F).Finite :=
  finite_of_grade fun _ h => h.1
def fineColumns (F : Flag) : Finset JetExp := (fineExponents_finite F).toFinset
@[simp] theorem mem_fineColumns {F : Flag} {e : JetExp} :
    e ∈ fineColumns F ↔ e ∈ fineExponents F :=
  (fineExponents_finite F).mem_toFinset
def fineSpace (F : Flag) : Submodule Geom JetPoly := restrictSupport Geom (fineExponents F)
instance (F : Flag) : Module.Finite Geom (fineSpace F) :=
  restrictSupport_finite (fineExponents_finite F)
theorem finrank_fineSpace (F : Flag) :
    Module.finrank Geom (fineSpace F) = (fineColumns F).card := by
  conv_lhs => rw [fineSpace, ← (fineExponents_finite F).coe_toFinset]
  exact finrank_restrictSupport_finset (fineColumns F)
def fineContact (F : Flag) : fineSpace F →ₗ[Geom] JetPoly :=
  (weightedTruncation contactWeight F.order.toNat).comp
    (coordinateChange.toLinearMap.comp (fineSpace F).subtype)
def cap24000 (q : ℕ) : ℕ := if q < 27600 then 13920 else (1041100 - 26 * q) / 25
theorem cap24000_antitone : Antitone cap24000 := by
  intro a b hab
  unfold cap24000
  split <;> split <;> omega
def SourceEligible24000 (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 32160 ∧
  e.weight jetDerivativeWeight ≤ 13920 ∧
  e.weight topWeight ≤ 3839 ∧
  e.weight (differentialWeight 133416) ≤ 23992 * 179643 - 1 ∧
  e (some 2) + e (some 3) ≤ 6049 ∧ e (some 2) + 2 * e (some 3) ≤ 7679
def sourceExponents24000 : Set SourceExponent := { e | SourceEligible24000 e }
theorem sourceExponents24000_finite : sourceExponents24000.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133416)
    ?_ (23992 * 179643 - 1)).subset (fun e he => he.2.2.2.1)
  intro v
  cases v with
  | none => decide
  | some j =>
    exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133416) j).ne'
abbrev BlockIndex24000 := Fin 32161 × Fin 37912
def offset24000 (i : BlockIndex24000) : ℤ := (i.2.val : ℤ) - 13920
def sourceBlock24000 (i : BlockIndex24000) : Set SourceExponent :=
  { e | SourceEligible24000 e ∧ e none < 23992 ∧
    e.weight jetDegreeWeight = i.1.val ∧ (e none : ℤ) - e.weight jetDerivativeWeight = offset24000 i }
def rawFlag24000 (i : BlockIndex24000) : Flag :=
  ⟨min i.1.val 13920, -offset24000 i, 13920, 3839, 23992 - (i.1.val : ℤ) - offset24000 i⟩
def blockExponents24000 (k : ℕ) (i : BlockIndex24000) : Set SourceExponent :=
  { e | e ∈ sourceBlock24000 i ∧ e (some 1) + e (some 2) + e (some 3) ≤ k }
def BlockSpace24000 (k : ℕ) (i : BlockIndex24000) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents24000 k i)
instance (k : ℕ) (i : BlockIndex24000) : Module.Finite Geom (BlockSpace24000 k i) :=
  restrictSupport_finite (sourceExponents24000_finite.subset (fun _ h => h.1.1))
def originBlock24000 (k : ℕ) (i : BlockIndex24000) : BlockSpace24000 k i →ₗ[Geom] Local :=
  (localConstraintAt 23992 0 0).domRestrict (BlockSpace24000 k i)
def residualDegree24000 (k : ℕ) (i : BlockIndex24000) : ℕ := min i.1.val k
def activeFlag24000 (k : ℕ) (i : BlockIndex24000) : Flag :=
  { rawFlag24000 i with
    upper := min (rawFlag24000 i).upper (23991 - offset24000 i)
    degree := (residualDegree24000 k i : ℤ) }
def initialFlag24000 (k : ℕ) (i : BlockIndex24000) : Flag :=
  { rawFlag24000 i with degree := (residualDegree24000 k i : ℤ) }
private theorem active_degree24000 (k : ℕ) (i : BlockIndex24000) :
    (activeFlag24000 k i).degree = (residualDegree24000 k i : ℤ) := rfl
private def removed24000 (k : ℕ) (i : BlockIndex24000) : ℕ := i.1.val - residualDegree24000 k i
private def stripped24000 (k : ℕ) (i : BlockIndex24000) (e : SourceExponent) : JetExp :=
  Finsupp.equivFunOnFinite.symm
    ![e (some 0) - removed24000 k i, e (some 1), e (some 2), e (some 3)]
private theorem source_grade24000 (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
private theorem source_index24000 (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
private theorem removed_le24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    removed24000 k i ≤ e.val (some 0) := by
  have hd := e.property.1.2.2.1
  have hcap := e.property.2
  rw [source_grade24000] at hd
  simp only [removed24000, residualDegree24000]
  omega
private theorem stripped_mem24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    stripped24000 k i e ∈ fineExponents (activeFlag24000 k i) := by
  have hd := e.property.1.2.2.1
  have hj := e.property.1.1.2.1
  have hc := e.property.1.1.2.2.1
  have hu := e.property.1.1.2.2.2.2.1
  have hv := e.property.1.1.2.2.2.2.2
  have hx := e.property.1.2.1
  have hg := e.property.1.2.2.2
  have ha := removed_le24000 k i e
  rw [source_grade24000] at hd
  rw [source_index24000] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply,
    smul_eq_mul] at hc
  change ((stripped24000 k i e).weight gradeWeight : ℤ) = (activeFlag24000 k i).degree ∧
    -offset24000 i ≤ ((stripped24000 k i e).weight oldWeight : ℤ) ∧
    ((stripped24000 k i e).weight oldWeight : ℤ) ≤ min 13920 (23991 - offset24000 i) ∧
    ((stripped24000 k i e) 3 : ℤ) ≤ 3839 ∧
    stripped24000 k i e 2 + stripped24000 k i e 3 ≤ 6049 ∧
    stripped24000 k i e 2 + 2 * stripped24000 k i e 3 ≤ 7679
  rw [active_degree24000]
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, stripped24000,
    smul_eq_mul, Nat.mul_comm]
  simp only [removed24000, residualDegree24000] at *
  omega
private def encodeColumn24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    fineSpace (activeFlag24000 k i) :=
  ⟨monomial (stripped24000 k i e) 1,
    (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped_mem24000 k i e))⟩
private def encode24000 (k : ℕ) (i : BlockIndex24000) :
    BlockSpace24000 k i →ₗ[Geom] fineSpace (activeFlag24000 k i) :=
  (basisRestrictSupport Geom (blockExponents24000 k i)).constr Geom (encodeColumn24000 k i)
private theorem encode_basis24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    ((encode24000 k i (basisRestrictSupport Geom (blockExponents24000 k i) e)) : JetPoly) =
      monomial (stripped24000 k i e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport Geom (blockExponents24000 k i)).constr_basis Geom (encodeColumn24000 k i) e)
private def jetVar24000 (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage24000 : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage24000 : Fin 4 → Local :=
  ![(MvPolynomial.X (localT 3) : Local) * (MvPolynomial.X (localE 3) : Local), (MvPolynomial.X (localT 3) : Local) * jetVar24000 0, (MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar24000 1, (MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar24000 2]
private def originSubst24000 : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0
private theorem scaled_shear_zero24000 : bind₁ scaledImage24000 (shearImage 0) = valueImage24000 := by
  simp [shearImage, scaledImage24000, valueImage24000, unscaledLocalImage, localCorrection,
    Fin.sum_univ_three, jetVar24000]
  ring
private theorem scaled_shear_succ24000 (j : Fin 3) :
    bind₁ scaledImage24000 (shearImage j.succ) = (MvPolynomial.X (localT 3) : Local) ^ j.succ.val * jetVar24000 j := by
  fin_cases j <;> simp [shearImage, scaledImage24000]
private theorem bind_monomial_one24000 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)
private theorem origin_monomial24000 (e : SourceExponent) :
    originSubst24000 (monomial e 1) = (MvPolynomial.X (localT 3) : Local) ^ e none *
      (valueImage24000 ^ e (some 0) * (jetVar24000 0) ^ e (some 1) *
        (jetVar24000 1) ^ e (some 2) * (jetVar24000 2) ^ e (some 3)) := by
  rw [originSubst24000, unscaledLocalSubstitution, bind_monomial_one24000, Fintype.prod_option,
    Fin.prod_univ_four]
  change (C (0 : Geom) + (MvPolynomial.X (localT 3) : Local)) ^ e none *
    (valueImage24000 ^ e (some 0) * (jetVar24000 0) ^ e (some 1) *
      (jetVar24000 1) ^ e (some 2) * (jetVar24000 2) ^ e (some 3)) = _
  simp
private theorem stripped_monomial24000 (k : ℕ) (i : BlockIndex24000) (e : SourceExponent) :
    bind₁ scaledImage24000 (coordinateChange (monomial (stripped24000 k i e) 1)) =
    valueImage24000 ^ (e (some 0) - removed24000 k i) *
      ((MvPolynomial.X (localT 3) : Local) * jetVar24000 0) ^ e (some 1) * ((MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar24000 1) ^ e (some 2) *
      ((MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar24000 2) ^ e (some 3) := by
  rw [coordinateChange, bind₁_bind₁, bind_monomial_one24000, Fin.prod_univ_four]
  have h1 := scaled_shear_succ24000 (0 : Fin 3)
  have h2 := scaled_shear_succ24000 (1 : Fin 3)
  have h3 := scaled_shear_succ24000 (2 : Fin 3)
  change bind₁ scaledImage24000 (shearImage 1) = (MvPolynomial.X (localT 3) : Local) ^ 1 * jetVar24000 0 at h1
  change bind₁ scaledImage24000 (shearImage 2) = (MvPolynomial.X (localT 3) : Local) ^ 2 * jetVar24000 1 at h2
  change bind₁ scaledImage24000 (shearImage 3) = (MvPolynomial.X (localT 3) : Local) ^ 3 * jetVar24000 2 at h3
  simp [scaled_shear_zero24000, h1, h2, h3, stripped24000]
private theorem shifted_origin_monomial24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    (MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat * originSubst24000 (monomial e.val 1) =
    (MvPolynomial.X (localT 3) : Local) ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
      bind₁ scaledImage24000 (coordinateChange (monomial (stripped24000 k i e) 1)) := by
  have hx := e.property.1.2.2.2
  rw [source_index24000] at hx
  have ht : (-offset24000 i).toNat + e.val none =
      (offset24000 i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
  have ha : removed24000 k i + (e.val (some 0) - removed24000 k i) = e.val (some 0) := by
    have := removed_le24000 k i e; omega
  have hT : (MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val none =
      (MvPolynomial.X (localT 3) : Local) ^ (offset24000 i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val (some 1) * (MvPolynomial.X (localT 3) : Local) ^ (2 * e.val (some 2)) *
        (MvPolynomial.X (localT 3) : Local) ^ (3 * e.val (some 3)) := by
    simpa only [pow_add] using congrArg ((MvPolynomial.X (localT 3) : Local) ^ ·) ht
  have hA : valueImage24000 ^ e.val (some 0) =
      valueImage24000 ^ removed24000 k i * valueImage24000 ^ (e.val (some 0) - removed24000 k i) := by
    rw [← pow_add, ha]
  rw [origin_monomial24000, stripped_monomial24000]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = ((MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat * (MvPolynomial.X (localT 3) : Local) ^ e.val none) *
        (valueImage24000 ^ e.val (some 0) * (jetVar24000 0) ^ e.val (some 1) *
          (jetVar24000 1) ^ e.val (some 2) * (jetVar24000 2) ^ e.val (some 3)) := by ring
    _ = _ := by rw [hT, hA]; ring
private theorem shifted_origin24000 (k : ℕ) (i : BlockIndex24000) (p : BlockSpace24000 k i) :
    (MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat * originSubst24000 (p : SourcePolynomial) =
    (MvPolynomial.X (localT 3) : Local) ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
      bind₁ scaledImage24000 (coordinateChange ((encode24000 k i p : fineSpace (activeFlag24000 k i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom ((MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat)).comp
    (originSubst24000.toLinearMap.comp (BlockSpace24000 k i).subtype)
  let r := (LinearMap.mulLeft Geom ((MvPolynomial.X (localT 3) : Local) ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i)).comp
    ((bind₁ scaledImage24000).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((fineSpace (activeFlag24000 k i)).subtype.comp (encode24000 k i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents24000 k i)).ext
    intro e
    change (MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat *
      originSubst24000 (↑(basisRestrictSupport Geom (blockExponents24000 k i) e) : SourcePolynomial) =
      (MvPolynomial.X (localT 3) : Local) ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
        bind₁ scaledImage24000 (coordinateChange
          (↑(encode24000 k i (basisRestrictSupport Geom (blockExponents24000 k i) e)) : JetPoly))
    rw [encode_basis24000, coe_basisRestrictSupport_apply]
    exact shifted_origin_monomial24000 k i e
  exact LinearMap.congr_fun h p
private def scaledWeight24000 (j : Fin 4) : ℕ := contactWeight j + gradeWeight j
private theorem weight_scaled24000 (e : JetExp) :
    e.weight scaledWeight24000 = e.weight contactWeight + e.weight gradeWeight := by
  simp [Finsupp.weight_eq_sum, scaledWeight24000, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
private theorem t_power_order24000 (n : ℕ) :
    (MvPolynomial.X (localT 3) : Local) ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
  simpa using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
private theorem scaled_image_order24000 (j : Fin 4) :
    scaledImage24000 j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight24000 j) := by
  have hY (k : Fin 3) : jetVar24000 k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
  have hE : (MvPolynomial.X (localE 3) : Local) ∈ restrictWeightedOrder (localContactWeight 3) 3 :=
    X_mem_restrictWeightedOrder _ _ le_rfl
  fin_cases j
  · simpa [scaledImage24000, scaledWeight24000, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order24000 1) hE
  · simpa [scaledImage24000, scaledWeight24000, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order24000 1) (hY 0)
  · simpa [scaledImage24000, scaledWeight24000, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order24000 2) (hY 1)
  · simpa [scaledImage24000, scaledWeight24000, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order24000 3) (hY 2)
private theorem value_order24000 :
    valueImage24000 ∈ restrictWeightedOrder (localContactWeight 3) 1 := by
  have h (j : Fin 4) : scaledImage24000 j ∈ restrictWeightedOrder (localContactWeight 3) 1 :=
    restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (scaled_image_order24000 j)
  rw [← scaled_shear_zero24000]
  simp only [shearImage, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)
private theorem order_of_t_power_mul24000 {n m : ℕ} {p : Local}
    (h : (MvPolynomial.X (localT 3) : Local) ^ n * p ∈ restrictWeightedOrder (localContactWeight 3) (m + n)) :
    p ∈ restrictWeightedOrder (localContactWeight 3) m := by
  rw [MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single (localT 3) n + e) (by
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight (localContactWeight 3)
  simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
  omega
private theorem kernel_le24000 (k : ℕ) (i : BlockIndex24000) :
    LinearMap.ker ((fineContact (activeFlag24000 k i)).comp (encode24000 k i)) ≤
      LinearMap.ker (originBlock24000 k i) := by
  intro p hp
  let q : fineSpace (activeFlag24000 k i) := encode24000 k i p
  let shear : JetPoly := coordinateChange (q : JetPoly)
  let cut := (activeFlag24000 k i).order.toNat
  have hz : weightedTruncation contactWeight cut shear = 0 := LinearMap.mem_ker.mp hp
  have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hgrade : (q : JetPoly).IsWeightedHomogeneous gradeWeight (residualDegree24000 k i) := by
    intro e he
    have hd := (q.property (mem_support_iff.mpr he)).1
    change (e.weight gradeWeight : ℤ) = (activeFlag24000 k i).degree at hd
    rw [active_degree24000] at hd
    omega
  have hshear : shear.IsWeightedHomogeneous gradeWeight (residualDegree24000 k i) :=
    hgrade.bind₁ shearImage_grade
  have hscaled : shear ∈ restrictWeightedOrder scaledWeight24000 (cut + residualDegree24000 k i) := by
    intro e he
    have hg := hshear (mem_support_iff.mp he)
    have hc := mem_restrictWeightedOrder.mp hcontact e he
    change cut + residualDegree24000 k i ≤ e.weight scaledWeight24000
    rw [weight_scaled24000, hg]
    exact Nat.add_le_add_right hc _
  have hprod := mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (t_power_order24000 (offset24000 i).toNat)
      (by simpa using pow_mem_restrictWeightedOrder value_order24000 (removed24000 k i)))
    (bind₁_mem_restrictWeightedOrder scaled_image_order24000 hscaled)
  have hbound : 23992 + (-offset24000 i).toNat ≤
      (offset24000 i).toNat + removed24000 k i + (cut + residualDegree24000 k i) := by
    change 23992 + (-offset24000 i).toNat ≤ (offset24000 i).toNat + removed24000 k i +
      ((23992 - (i.1.val : ℤ) - offset24000 i).toNat + residualDegree24000 k i)
    simp only [removed24000, residualDegree24000]
    omega
  have hshift : (MvPolynomial.X (localT 3) : Local) ^ (-offset24000 i).toNat * originSubst24000 (p : SourcePolynomial) ∈
      restrictWeightedOrder (localContactWeight 3) (23992 + (-offset24000 i).toNat) := by
    rw [shifted_origin24000]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  change weightedTruncation (localContactWeight 3) 23992 (originSubst24000 (p : SourcePolynomial)) = 0
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul24000 hshift)
theorem origin_block_rank24000 (k : ℕ) (i : BlockIndex24000) :
    Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
      Module.finrank Geom (LinearMap.range (fineContact (activeFlag24000 k i))) := by
  let f := (fineContact (activeFlag24000 k i)).comp (encode24000 k i)
  have hker := Submodule.finrank_mono (kernel_le24000 k i)
  change Module.finrank Geom (LinearMap.ker f) ≤
    Module.finrank Geom (LinearMap.ker (originBlock24000 k i)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock24000 k i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
theorem taper_active_range_le24000 (k : ℕ) (i : BlockIndex24000) :
    LinearMap.range (fineContact (activeFlag24000 k i)) ≤
      LinearMap.range (fineContact (initialFlag24000 k i)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p.1, ?_⟩, rfl⟩
  intro e he
  obtain ⟨hgrade, hlow, hupp, hcap⟩ := p.2 he
  exact ⟨hgrade, hlow, hupp.trans (min_le_left _ _), hcap⟩
def differentiated24000 : JetVariable 3 → ℕ := fun v => v.elim 0 (fun j => if j = 0 then 0 else 1)
def Eligible24000 (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 32160 ∧ e.weight jetDerivativeWeight ≤ 13920 ∧
    e.weight topWeight ≤ 3839 ∧ e.weight differentiated24000 ≤ cap (e.weight jetDegreeWeight) ∧
    e (some 2) + e (some 3) ≤ 6049 ∧ e (some 2) + 2 * e (some 3) ≤ 7679
def space24000 (cap : ℕ → ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom { e | Eligible24000 cap e }
private theorem differentiated24000_eq (e : SourceExponent) :
    e.weight differentiated24000 = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
private theorem translate_monomial24000 {cap : ℕ → ℕ} (hc : Antitone cap)
    (x y : Geom) (e : SourceExponent) (c : Geom) (he : Eligible24000 cap e) :
    globalPointTranslation x y (monomial e c) ∈ space24000 cap := by
  have preserve {w : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w ≤ n) :
      ∀ a ∈ (globalPointTranslation x y (monomial e c)).support, a.weight w ≤ n :=
    mem_restrictWeightAtMost.mp
      (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
        x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
  intro a ha
  have hgrade := preserve (w := jetDegreeWeight) (le_refl _) a ha
  have hle (k : Fin 4) : a (some k) ≤ e (some k) := by
    have hw := preserve (w := Pi.single (some k) 1) (le_refl _) a ha
    simpa [Finsupp.weight_eq_sum, Pi.single_apply, smul_eq_mul] using hw
  have h2 := hle 2
  have h3 := hle 3
  have hu := he.2.2.2.2.1
  have hv := he.2.2.2.2.2
  exact ⟨hgrade.trans he.1, preserve he.2.1 a ha, preserve he.2.2.1 a ha,
    (preserve he.2.2.2.1 a ha).trans (hc hgrade), by omega, by omega⟩
theorem translate24000 {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom) (Q : space24000 cap) :
    globalPointTranslation x y Q.1 ∈ space24000 cap := by
  rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
  exact Submodule.sum_mem _ fun e he => translate_monomial24000 hc x y e (Q.1.coeff e) (Q.2 he)
private theorem finrank_of_column_cover24000 {ι : Type*} [Fintype ι]
    (source : Set SourceExponent) (f f' : SourcePolynomial →ₗ[Geom] Local)
    (shift : SourcePolynomial → SourcePolynomial)
    (hshift : ∀ Q ∈ restrictSupport Geom source, shift Q ∈ restrictSupport Geom source)
    (heval : ∀ Q, f' Q = f (shift Q)) (p : ι → Submodule Geom Local)
    [∀ i, Module.Finite Geom (p i)] (bound : ι → ℕ)
    (hcol : ∀ e ∈ source, ∀ c, f (MvPolynomial.monomial e c) = 0 ∨
      ∃ i, f (MvPolynomial.monomial e c) ∈ p i)
    (hbound : ∀ i, Module.finrank Geom (p i) ≤ bound i) :
    Module.finrank Geom (LinearMap.range (f'.domRestrict (restrictSupport Geom source))) ≤
      ∑ i, bound i := by
  classical
  have cover : LinearMap.range (f'.domRestrict (restrictSupport Geom source)) ≤ Finset.univ.sup p := by
    intro L hL
    obtain ⟨Q, hQ⟩ := LinearMap.mem_range.mp hL
    rw [← hQ]
    change f' Q.1 ∈ Finset.univ.sup p
    rw [heval]
    let R := shift Q.1
    have hR : R ∈ restrictSupport Geom source := hshift _ Q.2
    have expand := congrArg f R.as_sum
    rw [map_sum] at expand
    rw [expand]
    refine Submodule.sum_mem _ fun e he => ?_
    rcases hcol e (hR he) (R.coeff e) with hzero | ⟨i, hi⟩
    · rw [hzero]; exact Submodule.zero_mem _
    · exact (Finset.le_sup (f := p) (Finset.mem_univ i)) hi
  exact (Submodule.finrank_mono cover).trans
    ((finrank_finset_sup_le p _).trans (Finset.sum_le_sum fun i _ => hbound i))
theorem rank_le_of_blocks24000 {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom)
    (budget : BlockIndex24000 → ℕ)
    (hbudget : ∀ i, Module.finrank Geom (LinearMap.range (originBlock24000 (cap i.1.val) i)) ≤ budget i) :
    Module.finrank Geom (LinearMap.range ((localConstraintAt 23992 x y).domRestrict (space24000 cap))) ≤
      ∑ i : BlockIndex24000, budget i := by
  let ranges : BlockIndex24000 → Submodule Geom Local :=
    fun i => LinearMap.range (originBlock24000 (cap i.1.val) i)
  have (i : BlockIndex24000) : Module.Finite Geom (ranges i) := by dsimp only [ranges]; infer_instance
  refine finrank_of_column_cover24000 { e | Eligible24000 cap e }
    (localConstraintAt 23992 0 0) (localConstraintAt 23992 x y) (globalPointTranslation x y)
    (fun Q hQ => translate24000 hc x y ⟨Q, hQ⟩)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget ?_ hbudget
  intro e he c
  by_cases hx : e none < 23992
  · have he' : Eligible24000 cap e := he
    let grade := e.weight jetDegreeWeight
    let idx := e.weight jetDerivativeWeight
    have hb : grade ≤ 32160 := he'.1
    have hj : idx ≤ 13920 := he'.2.1
    let i : BlockIndex24000 := (⟨grade, by omega⟩, ⟨e none + (13920 - idx), by omega⟩)
    have hw := weight_le_add_mul_totalJetDegree 133416 e
    change e.weight (differentialWeight 133416) ≤ e none + 133416 * grade at hw
    have hold : SourceEligible24000 e := ⟨hb, hj, he'.2.2.1, by omega, he'.2.2.2.2⟩
    have hi : e ∈ blockExponents24000 (cap i.1.val) i := by
      refine ⟨⟨hold, hx, rfl, ?_⟩, ?_⟩
      · change (e none : ℤ) - idx = ((e none + (13920 - idx) : ℕ) : ℤ) - 13920
        omega
      · simpa only [← differentiated24000_eq] using he'.2.2.2.1
    have hm : monomial e c ∈ BlockSpace24000 (cap i.1.val) i :=
      (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)
    exact Or.inr ⟨i, ⟨⟨_, hm⟩, rfl⟩⟩
  · refine Or.inl ?_
    have hge : 23992 ≤ e none := Nat.le_of_not_gt hx
    change weightedTruncation (localContactWeight 3) 23992 (originSubst24000 (monomial e c)) = 0
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    have hmon : monomial e c = C c * monomial e 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, origin_monomial24000]
    have hT : (MvPolynomial.X (localT 3) : Local) ^ e none ∈ restrictWeightedOrder (localContactWeight 3) 23992 :=
      restrictWeightedOrder_anti _ hge (t_power_order24000 (e none))
    have hrest :
        (originSubst24000 (C c)) *
          (valueImage24000 ^ e (some 0) * (jetVar24000 0) ^ e (some 1) *
            (jetVar24000 1) ^ e (some 2) * (jetVar24000 2) ^ e (some 3)) ∈
          restrictWeightedOrder (localContactWeight 3) 0 := by simp
    have hmul := mul_mem_restrictWeightedOrder hT hrest
    rw [Nat.add_zero] at hmul
    convert hmul using 1
    ring
end
end TaperAndPivot
section AmbientAndMoments
noncomputable section
open K1_13 (Geom)
open K1_13_2 (SourceExponent SourcePolynomial topWeight cumulative cappedCount)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators
def gradeCap24000 (q : ℕ) : ℕ := min q (cap24000 q)
def SourceEligibleAD (A D : ℕ) (e : SourceExponent) : Prop :=
  Eligible24000 cap24000 e ∧ e.weight (differentialWeight D) ≤ 23992 * A - 1
def exponents24000 (A D : ℕ) : Set SourceExponent := { e | SourceEligibleAD A D e }
theorem finite_exponents24000 (A D : ℕ) (hD : 3 < D) : (exponents24000 A D).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) D) ?_
    (23992 * A - 1)).subset (fun e he => he.2)
  intro v
  cases v with
  | none => change 1 ≠ (0 : ℕ); decide
  | some j => exact (differentialWeight_some_pos_of_order_lt_degree hD j).ne'
def columns24000 (A D : ℕ) (hD : 3 < D) : Finset SourceExponent :=
  (finite_exponents24000 A D hD).toFinset
def Source24000 (A D : ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (exponents24000 A D)
instance (A D : ℕ) [Fact (3 < D)] : Module.Finite Geom (Source24000 A D) :=
  restrictSupport_finite (finite_exponents24000 A D Fact.out)
theorem finrank_source24000 (A D : ℕ) (hD : 3 < D) :
    Module.finrank Geom (Source24000 A D) = (columns24000 A D hD).card := by
  have h : (↑(columns24000 A D hD) : Set SourceExponent) = exponents24000 A D :=
    Set.Finite.coe_toFinset (finite_exponents24000 A D hD)
  rw [Source24000, ← h]
  exact MvPolynomial.finrank_restrictSupport_finset (K := Geom) (columns24000 A D hD)
def jetExponents24000 : Set JetExp :=
  { m | m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
    m 3 ≤ 3839 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight) ∧
    m 2 + m 3 ≤ 6049 ∧ m 2 + 2 * m 3 ≤ 7679 }
theorem jetExponents24000_finite : jetExponents24000.Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) 32160).subset
    (fun _ h => h.1)
def jetColumns24000 : Finset JetExp := jetExponents24000_finite.toFinset
end
end AmbientAndMoments
end Koala6978.Jet4.Row4Bank24000
end
