import ProximityPrize.SubmissionLower.Origin78
import ProximityPrize.SubmissionLower.Wgt78
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.Fast063
import ProximityPrize.SubmissionLower.Low50Euler2367JetDegree
import ProximityPrize.SubmissionLower.Fast068
set_option Elab.async false

-- merged module R6960Low6960AnchorColumns
section Merged_R6960Low6960AnchorColumns

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open K1 K1_13 K1_13_1_1 PolynomialDifferential ReedSolomon.HiddenDerivative
open MvPolynomial
open scoped BigOperators Polynomial

namespace Low6960AnchorColumns
noncomputable section





















































































































































































































































































































































end
end Low6960AnchorColumns

end Merged_R6960Low6960AnchorColumns

-- merged module PrimaryTaperBudget
section Merged_PrimaryTaperBudget

set_option Elab.async false

-- merged module Primary82170
section Merged_Primary82170

set_option Elab.async false

namespace Primary82170

open K1_13 K1_13_2 K1_13_2_3
open scoped BigOperators
open K1_13_2_3 (combine baseline_budget_on savings_parts sum_add_pointwise_eq bound_le_baseline)




end Primary82170

end Merged_Primary82170

-- merged module PrimaryTaperRank
section Merged_PrimaryTaperRank

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace TaperNormalize

noncomputable section

open K1_13 K1_13_2 K1_13_2_2
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators

def blockExponents (k : ℕ) (i : BlockIndex) : Set SourceExponent :=
  {e | e ∈ K1_13_2.blockExponents i ∧ e (some 1) + e (some 2) + e (some 3) ≤ k}

def BlockSpace (k : ℕ) (i : BlockIndex) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents k i)

instance (k : ℕ) (i : BlockIndex) : Module.Finite Geom (BlockSpace k i) :=
  restrictSupport_finite (sourceExponents_finite.subset (fun _ h => h.1.1))

def originBlock (k : ℕ) (i : BlockIndex) : BlockSpace k i →ₗ[Geom] Local :=
  (localConstraintAt 3000 0 0).domRestrict (BlockSpace k i)

variable (k : ℕ)
def residualDegree (k : ℕ) (i : BlockIndex) : ℕ := min i.1.val k

def activeFlag (i : BlockIndex) : Flag :=
  {K1_13_2_2.activeFlag i with degree := (residualDegree k i : ℤ)}

private theorem active_degree (i : BlockIndex) :
    (activeFlag k i).degree = (residualDegree k i : ℤ) := by
  rfl
private def removed (i : BlockIndex) : ℕ := i.1.val - residualDegree k i
private def stripped (i : BlockIndex) (e : SourceExponent) : JetExp :=
  Finsupp.equivFunOnFinite.symm
    ![e (some 0) - removed k i, e (some 1), e (some 2), e (some 3)]
private theorem source_grade (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
private theorem source_index (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
private theorem removed_le (i : BlockIndex) (e : blockExponents k i) :
    removed k i ≤ e.val (some 0) := by
  have hd := e.property.1.2.2.1
  have hcap := e.property.2
  rw [source_grade] at hd
  simp only [removed, residualDegree]
  omega
private theorem stripped_mem (i : BlockIndex) (e : blockExponents k i) :
    stripped k i e ∈ oldExponents (activeFlag k i) := by
  have hd := e.property.1.2.2.1
  have hj := e.property.1.1.2.1
  have hc := e.property.1.1.2.2.1
  have hx := e.property.1.2.1
  have hg := e.property.1.2.2.2
  have ha := removed_le k i e
  rw [source_grade] at hd
  rw [source_index] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply,
    smul_eq_mul] at hc
  change ((stripped k i e).weight gradeWeight : ℤ) = (activeFlag k i).degree ∧
    -offset i ≤ ((stripped k i e).weight oldWeight : ℤ) ∧
    ((stripped k i e).weight oldWeight : ℤ) ≤ min 1650 (2999 - offset i) ∧
    ((stripped k i e) 3 : ℤ) ≤ 550
  rw [active_degree]
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, stripped,
    smul_eq_mul, Nat.mul_comm]
  simp only [removed, residualDegree] at *
  omega
private def encodeColumn (i : BlockIndex) (e : blockExponents k i) : oldSpace (activeFlag k i) := by
  refine ⟨monomial (stripped k i e) 1, ?_⟩
  change monomial (stripped k i e) 1 ∈ restrictSupport Geom (oldExponents (activeFlag k i))
  exact (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped_mem k i e))
private def encode (i : BlockIndex) : BlockSpace k i →ₗ[Geom] oldSpace (activeFlag k i) :=
  (basisRestrictSupport Geom (blockExponents k i)).constr Geom (encodeColumn k i)
private theorem encode_basis (i : BlockIndex) (e : blockExponents k i) :
    ((encode k i (basisRestrictSupport Geom (blockExponents k i) e)) : JetPoly) =
      monomial (stripped k i e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport Geom (blockExponents k i)).constr_basis Geom (encodeColumn k i) e)
local notation "T" => (MvPolynomial.X (localT 3) : Local)
local notation "E" => (MvPolynomial.X (localE 3) : Local)
private def jetVar (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage : Fin 4 → Local :=
  ![T * E, T * jetVar 0, T ^ 2 * jetVar 1, T ^ 3 * jetVar 2]
private def originSubst : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0
private theorem scaled_shear_zero : bind₁ scaledImage (shearImage 0) = valueImage := by
  simp [shearImage, scaledImage, valueImage, unscaledLocalImage, localCorrection, Fin.sum_univ_three, jetVar]
  ring
private theorem scaled_shear_succ (j : Fin 3) :
    bind₁ scaledImage (shearImage j.succ) = T ^ j.succ.val * jetVar j := by
  fin_cases j <;> simp [shearImage, scaledImage]
private theorem bind_monomial_one {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)
private theorem origin_monomial (e : SourceExponent) :
    originSubst (monomial e 1) = T ^ e none *
      (valueImage ^ e (some 0) * (jetVar 0) ^ e (some 1) * (jetVar 1) ^ e (some 2) * (jetVar 2) ^ e (some 3)) := by
  rw [originSubst, unscaledLocalSubstitution, bind_monomial_one, Fintype.prod_option, Fin.prod_univ_four]
  change (C (0 : Geom) + T) ^ e none *
    (valueImage ^ e (some 0) * (jetVar 0) ^ e (some 1) * (jetVar 1) ^ e (some 2) * (jetVar 2) ^ e (some 3)) = _
  simp
private theorem stripped_monomial (i : BlockIndex) (e : SourceExponent) :
    bind₁ scaledImage (coordinateChange (monomial (stripped k i e) 1)) =
    valueImage ^ (e (some 0) - removed k i) *
      (T * jetVar 0) ^ e (some 1) * (T ^ 2 * jetVar 1) ^ e (some 2) * (T ^ 3 * jetVar 2) ^ e (some 3) := by
  rw [coordinateChange, bind₁_bind₁, bind_monomial_one, Fin.prod_univ_four]
  have h1 := scaled_shear_succ (0 : Fin 3)
  have h2 := scaled_shear_succ (1 : Fin 3)
  have h3 := scaled_shear_succ (2 : Fin 3)
  change bind₁ scaledImage (shearImage 1) = T ^ 1 * jetVar 0 at h1
  change bind₁ scaledImage (shearImage 2) = T ^ 2 * jetVar 1 at h2
  change bind₁ scaledImage (shearImage 3) = T ^ 3 * jetVar 2 at h3
  simp [scaled_shear_zero, h1, h2, h3, stripped]
private theorem shifted_origin_monomial (i : BlockIndex) (e : blockExponents k i) :
    T ^ (-offset i).toNat * originSubst (monomial e.val 1) =
    T ^ (offset i).toNat * valueImage ^ removed k i *
      bind₁ scaledImage (coordinateChange (monomial (stripped k i e) 1)) := by
  have hx := e.property.1.2.2.2
  rw [source_index] at hx
  have ht : (-offset i).toNat + e.val none =
      (offset i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
  have ha : removed k i + (e.val (some 0) - removed k i) = e.val (some 0) := by
    have := removed_le k i e
    omega
  have hT : T ^ (-offset i).toNat * T ^ e.val none =
      T ^ (offset i).toNat * T ^ e.val (some 1) * T ^ (2 * e.val (some 2)) *
        T ^ (3 * e.val (some 3)) := by
    simpa only [pow_add] using congrArg (T ^ ·) ht
  have hA : valueImage ^ e.val (some 0) =
      valueImage ^ removed k i * valueImage ^ (e.val (some 0) - removed k i) := by
    rw [← pow_add, ha]
  rw [origin_monomial, stripped_monomial]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (T ^ (-offset i).toNat * T ^ e.val none) *
        (valueImage ^ e.val (some 0) * (jetVar 0) ^ e.val (some 1) *
          (jetVar 1) ^ e.val (some 2) * (jetVar 2) ^ e.val (some 3)) := by ring
    _ = _ := by rw [hT, hA]; ring
private theorem shifted_origin (i : BlockIndex) (p : BlockSpace k i) :
    T ^ (-offset i).toNat * originSubst (p : SourcePolynomial) =
    T ^ (offset i).toNat * valueImage ^ removed k i *
      bind₁ scaledImage (coordinateChange ((encode k i p : oldSpace (activeFlag k i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom (T ^ (-offset i).toNat)).comp
    (originSubst.toLinearMap.comp (BlockSpace k i).subtype)
  let r := (LinearMap.mulLeft Geom (T ^ (offset i).toNat * valueImage ^ removed k i)).comp
    ((bind₁ scaledImage).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((oldSpace (activeFlag k i)).subtype.comp (encode k i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents k i)).ext
    intro e
    change T ^ (-offset i).toNat *
      originSubst (↑(basisRestrictSupport Geom (blockExponents k i) e) : SourcePolynomial) =
      T ^ (offset i).toNat * valueImage ^ removed k i *
        bind₁ scaledImage (coordinateChange
          (↑(encode k i (basisRestrictSupport Geom (blockExponents k i) e)) : JetPoly))
    rw [encode_basis, coe_basisRestrictSupport_apply]
    exact shifted_origin_monomial k i e
  exact LinearMap.congr_fun h p
private def scaledWeight (j : Fin 4) : ℕ := contactWeight j + gradeWeight j
private theorem weight_scaled (e : JetExp) :
    e.weight scaledWeight = e.weight contactWeight + e.weight gradeWeight := by
  simp [Finsupp.weight_eq_sum, scaledWeight, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
private theorem t_power_order (n : ℕ) :
    T ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
  simpa using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
private theorem scaled_image_order (j : Fin 4) :
    scaledImage j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight j) := by
  have hY (k : Fin 3) : jetVar k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
  have hE : E ∈ restrictWeightedOrder (localContactWeight 3) 3 :=
    X_mem_restrictWeightedOrder _ _ le_rfl
  fin_cases j
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 1) hE
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 1) (hY 0)
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 2) (hY 1)
  · simpa [scaledImage, scaledWeight, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order 3) (hY 2)
private theorem value_order :
    valueImage ∈ restrictWeightedOrder (localContactWeight 3) 1 := by
  have h (j : Fin 4) : scaledImage j ∈ restrictWeightedOrder (localContactWeight 3) 1 :=
    restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (scaled_image_order j)
  rw [← scaled_shear_zero]
  simp only [shearImage, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)
private theorem order_of_t_power_mul {n m : ℕ} {p : Local}
    (h : T ^ n * p ∈ restrictWeightedOrder (localContactWeight 3) (m + n)) :
    p ∈ restrictWeightedOrder (localContactWeight 3) m := by
  rw [MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single (localT 3) n + e) (by
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight (localContactWeight 3)
  simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
  omega
private theorem kernel_le (i : BlockIndex) :
    LinearMap.ker ((flagContact (activeFlag k i)).comp (encode k i)) ≤ LinearMap.ker (originBlock k i) := by
  intro p hp
  let q : oldSpace (activeFlag k i) := encode k i p
  let shear : JetPoly := coordinateChange (q : JetPoly)
  let cut := (activeFlag k i).order.toNat
  have hz : weightedTruncation contactWeight cut shear = 0 := LinearMap.mem_ker.mp hp
  have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hgrade : (q : JetPoly).IsWeightedHomogeneous gradeWeight (residualDegree k i) := by
    intro e he
    have hd := (q.property (mem_support_iff.mpr he)).1
    change (e.weight gradeWeight : ℤ) = (activeFlag k i).degree at hd
    rw [active_degree] at hd
    omega
  have hshear : shear.IsWeightedHomogeneous gradeWeight (residualDegree k i) :=
    hgrade.bind₁ shearImage_grade
  have hscaled : shear ∈ restrictWeightedOrder scaledWeight (cut + residualDegree k i) := by
    intro e he
    have hg := hshear (mem_support_iff.mp he)
    have hc := mem_restrictWeightedOrder.mp hcontact e he
    change cut + residualDegree k i ≤ e.weight scaledWeight
    rw [weight_scaled, hg]
    exact Nat.add_le_add_right hc _
  have hprod := mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (t_power_order (offset i).toNat)
      (by simpa using pow_mem_restrictWeightedOrder value_order (removed k i)))
    (bind₁_mem_restrictWeightedOrder scaled_image_order hscaled)
  have hbound : 3000 + (-offset i).toNat ≤
      (offset i).toNat + removed k i + (cut + residualDegree k i) := by
    change 3000 + (-offset i).toNat ≤ (offset i).toNat + removed k i +
      ((3000 - (i.1.val : ℤ) - offset i).toNat + residualDegree k i)
    simp only [removed, residualDegree]
    omega
  have hshift : T ^ (-offset i).toNat * originSubst (p : SourcePolynomial) ∈
      restrictWeightedOrder (localContactWeight 3) (3000 + (-offset i).toNat) := by
    rw [shifted_origin]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  change weightedTruncation (localContactWeight 3) 3000 (originSubst (p : SourcePolynomial)) = 0
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul hshift)
theorem origin_block_rank (i : BlockIndex) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
      Module.finrank Geom (LinearMap.range (flagContact (activeFlag k i))) := by
  let f := (flagContact (activeFlag k i)).comp (encode k i)
  have hker := Submodule.finrank_mono (kernel_le k i)
  change Module.finrank Geom (LinearMap.ker f) ≤
    Module.finrank Geom (LinearMap.ker (originBlock k i)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock k i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

open K1_13_2_2 (rank_zero_of_order_nonpos lower_le_kernel)

def initialFlag (i : BlockIndex) : Flag :=
  {K1_13_2.initialFlag i with degree := (residualDegree k i : ℤ)}

private theorem taper_active_range_le (i : BlockIndex) :
    LinearMap.range (flagContact (activeFlag k i)) ≤
      LinearMap.range (flagContact (initialFlag k i)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p.1, ?_⟩, rfl⟩
  intro e he
  obtain ⟨hgrade, hlow, hupp, hcap⟩ := p.2 he
  exact ⟨hgrade, hlow, hupp.trans (min_le_left _ _), hcap⟩

def bound (i : BlockIndex) (power : Fin 11 → ℕ) : ℕ :=
  let F := initialFlag k i
  if F.order ≤ 0 then 0 else
    let active := oldCount (activeFlag k i)
    let lower := max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))
    (min active (oldCount F - lower)).toNat

theorem origin_block_rank_bound (h2 : K1_13_2_2.c2) (h3 : K1_13_2_2.c3) (h4 : K1_13_2_2.c4) (h5 : K1_13_2_2.c5)
    (i : BlockIndex) (power : Fin 11 → ℕ) :
    Module.finrank Geom (LinearMap.range (originBlock k i)) ≤ bound k i power := by
  let F := initialFlag k i
  let A := activeFlag k i
  have hOrigin := origin_block_rank k i
  change Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
    Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  by_cases ho : F.order ≤ 0
  · have hz := rank_zero_of_order_nonpos A (show A.order ≤ 0 from ho)
    have h := hOrigin.trans (le_of_eq hz)
    have horder : (initialFlag k i).order ≤ 0 := ho
    simpa [bound, horder] using h
  have hActive := (flagContact A).finrank_range_le
  rw [finrank_oldSpace] at hActive
  have hCols := h3 h2
  have hRows := h4 h2
  have hKernel0 := lower_le_kernel F (hCols F) (hRows F)
  have hKernel1 := lower_le_kernel (residualFlag F power)
    (hCols (residualFlag F power)) (hRows (residualFlag F power))
  obtain ⟨f, hf⟩ := h5 F power
  have hInj := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hRank := Submodule.finrank_mono (taper_active_range_le k i)
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  have hActiveCols := hCols A
  have hbound :
      (Module.finrank Geom (LinearMap.range (originBlock k i)) : ℤ) ≤
      min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))) := by
    apply le_min
    · omega
    · have hMax :
          max 0 (max (kernelLower F) (kernelLower (residualFlag F power))) ≤
            (Module.finrank Geom (LinearMap.ker (flagContact F)) : ℤ) := by
        exact max_le (Int.natCast_nonneg _) (max_le hKernel0 (by omega))
      omega
  unfold bound
  change Module.finrank Geom (LinearMap.range (originBlock k i)) ≤
    (if F.order ≤ 0 then 0 else
      (min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power))))).toNat)
  rw [ite_eq_right ho]
  omega

open P0_9_2 (high_monomial_vanishes)
open K1_13_2 (finrank_finset_sup_le)

def differentiated : JetVariable 3 → ℕ := fun v => v.elim 0 (fun j => if j = 0 then 0 else 1)

def Eligible (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 4012 ∧ e.weight jetDerivativeWeight ≤ 1650 ∧
    e.weight topWeight ≤ 550 ∧ e.weight differentiated ≤ cap (e.weight jetDegreeWeight)

def space (cap : ℕ → ℕ) : Submodule Geom SourcePolynomial := restrictSupport Geom {e | Eligible cap e}

private theorem differentiated_eq (e : SourceExponent) :
    e.weight differentiated = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated]

private theorem translate_monomial {cap : ℕ → ℕ} (hc : Antitone cap)
    (x y : Geom) (e : SourceExponent) (c : Geom) (he : Eligible cap e) :
    globalPointTranslation x y (monomial e c) ∈ space cap := by
  have preserve {w : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w ≤ n) :
      ∀ a ∈ (globalPointTranslation x y (monomial e c)).support, a.weight w ≤ n :=
    mem_restrictWeightAtMost.mp
      (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
        x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
  intro a ha
  have hgrade := preserve (w := jetDegreeWeight) (le_refl _) a ha
  exact ⟨hgrade.trans he.1, preserve he.2.1 a ha, preserve he.2.2.1 a ha,
    (preserve he.2.2.2 a ha).trans (hc hgrade)⟩

theorem translate {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom) (Q : space cap) :
    globalPointTranslation x y Q.1 ∈ space cap := by
  rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
  exact Submodule.sum_mem _ fun e he => translate_monomial hc x y e (Q.1.coeff e) (Q.2 he)

private theorem finrank_of_column_cover {ι : Type*} [Fintype ι]
    (source : Set SourceExponent) (f f' : SourcePolynomial →ₗ[Geom] Local)
    (shift : SourcePolynomial → SourcePolynomial)
    (hshift : ∀ Q ∈ restrictSupport Geom source, shift Q ∈ restrictSupport Geom source)
    (heval : ∀ Q, f' Q = f (shift Q)) (p : ι → Submodule Geom Local)
    [∀ i, Module.Finite Geom (p i)] (bound : ι → ℕ)
    (hcol : ∀ e ∈ source, ∀ c, f (MvPolynomial.monomial e c) = 0 ∨
      ∃ i, f (MvPolynomial.monomial e c) ∈ p i)
    (hbound : ∀ i, Module.finrank Geom (p i) ≤ bound i) :
    Module.finrank Geom (LinearMap.range (f'.domRestrict (restrictSupport Geom source))) ≤ ∑ i, bound i := by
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
    · rw [hzero]
      exact Submodule.zero_mem _
    · exact (Finset.le_sup (f := p) (Finset.mem_univ i)) hi
  exact (Submodule.finrank_mono cover).trans
    ((finrank_finset_sup_le p _).trans (Finset.sum_le_sum fun i _ => hbound i))
theorem rank_le_of_blocks {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom)
    (budget : BlockIndex → ℕ)
    (hbudget : ∀ i, Module.finrank Geom (LinearMap.range (originBlock (cap i.1.val) i)) ≤ budget i) :
    Module.finrank Geom (LinearMap.range ((localConstraintAt 3000 x y).domRestrict (space cap))) ≤
      ∑ i : BlockIndex, budget i := by
  let ranges : BlockIndex → Submodule Geom Local :=
    fun i => LinearMap.range (originBlock (cap i.1.val) i)
  have (i : BlockIndex) : Module.Finite Geom (ranges i) := by dsimp only [ranges]; infer_instance
  refine finrank_of_column_cover {e | Eligible cap e}
    (localConstraintAt 3000 0 0) (localConstraintAt 3000 x y) (globalPointTranslation x y)
    (fun Q hQ => translate hc x y ⟨Q, hQ⟩)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget ?_ hbudget
  intro e he c
  by_cases hx : e none < 3000
  · have he' : Eligible cap e := he
    let grade := e.weight jetDegreeWeight
    let idx := e.weight jetDerivativeWeight
    have hb : grade ≤ 4012 := he'.1
    have hj : idx ≤ 1650 := he'.2.1
    let i : BlockIndex := (⟨grade, by omega⟩, ⟨e none + (1650 - idx), by omega⟩)
    have hw := weight_le_add_mul_totalJetDegree 133671 e
    change e.weight (differentialWeight 133671) ≤ e none + 133671 * grade at hw
    have hold : SourceEligible e := ⟨hb, hj, he'.2.2.1, by omega⟩
    have hi : e ∈ blockExponents (cap i.1.val) i := by
      refine ⟨⟨hold, hx, rfl, ?_⟩, ?_⟩
      · change (e none : ℤ) - idx = ((e none + (1650 - idx) : ℕ) : ℤ) - 1650
        omega
      · simpa only [← differentiated_eq] using he'.2.2.2
    have hm : monomial e c ∈ BlockSpace (cap i.1.val) i :=
      (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)
    exact Or.inr ⟨i, ⟨⟨_, hm⟩, rfl⟩⟩
  · exact Or.inl (high_monomial_vanishes _ _ (Nat.le_of_not_gt hx))


theorem range_le_old (i : BlockIndex) :
    LinearMap.range (originBlock k i) ≤ LinearMap.range (K1_13_2.originBlock i) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨p.1, fun e he => (p.2 he).1⟩, rfl⟩

end
end TaperNormalize

end Merged_PrimaryTaperRank

-- merged module PrimaryTaperBudget
section Merged_PrimaryTaperBudget

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace TaperBudget

open K1_13 (Geom)
open K1_13_2 K1_13_2_3
open PolynomialDifferential ReedSolomon.HiddenDerivative
open scoped BigOperators

def cap (q : ℕ) : ℕ :=
  if q < 3514 then 1650 else (131312 - 26 * q) / 25

theorem cap_antitone : Antitone cap := by
  intro a b hab
  unfold cap
  split <;> split <;> omega

def valuePower (capAtGrade q j : ℕ) : ℕ :=
  min capAtGrade (3000 + capAtGrade - q - 4 * j)

def power (i : BlockIndex) : Fin 11 → ℕ :=
  (⟨valuePower (cap i.1.val) i.1.val i.2.val, 0, 0⟩ : Powers).expand

def tailSaving (i : BlockIndex) : ℕ :=
  if 3514 ≤ i.1.val then baseline i - TaperNormalize.bound (cap i.1.val) i (power i)
  else 0

def valueRowCell (s j : ℕ) : ℕ :=
  if hs : s < 499 then if hj : j < 1136 then
    tailSaving (⟨3514 + s, by omega⟩, ⟨j, by omega⟩)
  else 0 else 0

def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n



open K1_13_2_3_7 (fastCum signedKernel)
open K1_13_2_3_7 (chart oldCount_eq kernel_eq residual_eq)
open TaperNormalize (residualDegree)

def fastRank (d j : ℕ) (h : ℤ) (p : ℕ) : ℕ :=
  if h < 0 then 0 else
    (fastCum d 1650 - fastCum d (1649 - (j : ℤ)) -
      max 0 (max (signedKernel d j h) (signedKernel ((d : ℤ) - p) j h))).toNat

theorem tapered_rank_eq_fast (k p : ℕ) (i : BlockIndex) (hq : 3514 ≤ i.1.val) (hk : k ≤ i.1.val) (hp : p ≤ k) :
    TaperNormalize.bound k i (Powers.expand ⟨p, 0, 0⟩) =
      fastRank k i.2.val (4649 - (i.1.val : ℤ) - i.2.val) p := by
  let h : ℤ := 4649 - (i.1.val : ℤ) - i.2.val
  let f := chart k i.2.val h
  have hf : TaperNormalize.initialFlag k i = f := by
    simp [TaperNormalize.initialFlag, initialFlag, residualDegree, f, chart, h, offset, min_eq_right hk]
    omega
  have hA : TaperNormalize.activeFlag k i =
      { f with upper := min 1650 (2999 - offset i) } := by
    simp [TaperNormalize.activeFlag, K1_13_2_2.activeFlag, initialFlag, residualDegree, f, chart, h,
      offset, min_eq_right hk]
    omega
  have hOrder : f.order = h+1 := rfl
  have hj : (0 : ℤ) ≤ i.2.val := Int.natCast_nonneg _
  unfold TaperNormalize.bound fastRank
  rw [hf, hA]
  simp only
  rw [hOrder]
  by_cases hh : h < 0
  · rw [ite_eq_left (show h+1 ≤ 0 by omega), ite_eq_left hh]
  · rw [ite_eq_right (show ¬h+1 ≤ 0 by omega), ite_eq_right hh]
    have hU : min (1650 : ℤ) (2999 - offset i) = 1650 := by
      rw [min_eq_left]
      unfold offset h at *
      omega
    rw [hU]
    change (min (oldCount f) _).toNat = _
    have hn := le_max_left (0 : ℤ)
      (max (kernelLower f) (kernelLower (residualFlag f (Powers.expand ⟨p, 0, 0⟩))))
    rw [min_eq_right (by omega)]
    rw [show residualFlag f (Powers.expand ⟨p, 0, 0⟩) =
      chart ((k : ℤ)-p) i.2.val h from residual_eq _ _ _ _]
    rw [oldCount_eq _ _ _ hj, kernel_eq _ _ _ (Int.natCast_nonneg _) hj,
      kernel_eq _ _ _ (by omega) hj]

def fastCell (t j : ℕ) : ℕ :=
  let q := 3514 + t
  let h : ℤ := 1135 - (t : ℤ) - j
  let d := cap q
  fastRank 1650 j h 0 - fastRank d j h (valuePower d q j)

theorem old_flag_eq (i : BlockIndex) :
    TaperNormalize.initialFlag 1650 i = initialFlag i := by
  have hmin : ((min i.1.val 1650 : ℕ) : ℤ) = min (i.1.val : ℤ) 1650 := by omega
  simp [TaperNormalize.initialFlag, residualDegree, initialFlag, hmin]

theorem old_bound_eq (i : BlockIndex) (p : Fin 11 → ℕ) :
    TaperNormalize.bound 1650 i p = blockBound i p := by
  have hA : TaperNormalize.activeFlag 1650 i = K1_13_2_2.activeFlag i := by
    have hmin : ((min i.1.val 1650 : ℕ) : ℤ) = min (i.1.val : ℤ) 1650 := by omega
    simp [TaperNormalize.activeFlag, K1_13_2_2.activeFlag, residualDegree, initialFlag, hmin]
  simp only [TaperNormalize.bound, old_flag_eq, hA, blockBound]
  rfl

private theorem power_zero : (Powers.expand ⟨0, 0, 0⟩) = (fun _ => 0) := by
  funext x
  fin_cases x <;> rfl

theorem fastCell_eq {t j : ℕ} (ht : t < 499) (hj : j < 1136) :
    fastCell t j = valueRowCell t j := by
  let i : BlockIndex := (⟨3514 + t, by omega⟩, ⟨j, by omega⟩)
  have hq : i.1.val = 3514 + t := rfl
  have hji : i.2.val = j := rfl
  have hgrade : 3514 ≤ i.1.val := by omega
  have hd : cap i.1.val ≤ i.1.val := by simp [cap, show ¬ i.1.val < 3514 by omega]; omega
  let p := valuePower (cap i.1.val) i.1.val i.2.val
  have hp : p ≤ cap i.1.val := min_le_left _ _
  have ho := tapered_rank_eq_fast 1650 0 i hgrade (by omega) (by omega)
  rw [power_zero, old_bound_eq] at ho
  have hn := tapered_rank_eq_fast (cap i.1.val) p i hgrade hd hp
  unfold valueRowCell
  rw [dite_eq_left ht, dite_eq_left hj]
  change fastCell t j = tailSaving i
  rw [tailSaving, ite_eq_left hgrade]
  change fastCell t j = blockBound i (fun _ => 0) - TaperNormalize.bound (cap i.1.val) i (Powers.expand ⟨p,0,0⟩)
  rw [ho, hn]
  have hh : (4649 - (i.1.val : ℤ) - i.2.val) = 1135 - (t : ℤ) - j := by
    rw [hq, hji]
    push_cast
    ring
  rw [hh]
  rfl

def fastSavings (J : ℕ) : ℕ :=
  sumRange (fun t => sumRange (fastCell t) J) 499

theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]

theorem sumRange_fin (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k : Fin n, f k.val := by
  rw [sumRange_eq, Fin.sum_univ_eq_sum_range]

private def windowEmbed {J : ℕ} (hJ : J ≤ 1136) : Fin 499 × Fin J ↪ BlockIndex where
  toFun i := (⟨3514 + i.1.val, by have := i.1.isLt; omega⟩, i.2.castLE (by omega))
  inj' := by
    intro x y h
    apply Prod.ext <;> apply Fin.ext
    · have e := congrArg (fun i : BlockIndex => i.1.val) h
      change 3514 + x.1.val = 3514 + y.1.val at e
      omega
    · exact congrArg (fun i : BlockIndex => i.2.val) h

open K1_13_2_3_7 (sum_embed_le)

theorem fastSavings_le {J : ℕ} (hJ : J ≤ 1136) :
    fastSavings J ≤ ∑ i : BlockIndex, tailSaving i := by
  unfold fastSavings
  simp only [sumRange_fin]
  rw [← Finset.sum_product Finset.univ Finset.univ (fun x : Fin 499 × Fin J => fastCell x.1.val x.2.val),
    Finset.univ_product_univ]
  calc
    _ = ∑ x : Fin 499 × Fin J, tailSaving (windowEmbed hJ x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [fastCell_eq x.1.isLt (LT.lt.trans_le x.2.isLt hJ)]
      simp only [valueRowCell, dite_eq_left x.1.isLt, dite_eq_left (LT.lt.trans_le x.2.isLt hJ)]
      rfl
    _ ≤ _ := sum_embed_le (windowEmbed hJ) tailSaving


open K1_13_2_3_7 (countParts natKernel)
open K1_13_2_3_7 (countParts_eq partValue natKernel_signed)

def natOld (d j : ℕ) : ℕ :=
  let hi := countParts d 1651
  let lo := countParts d (1650 - j)
  hi.1 + lo.2 - (hi.2 + lo.1)

private theorem old_eq (d j : ℕ) :
    natOld d j = (fastCum d 1650 - fastCum d (1649 - (j : ℤ))).toNat := by
  have hi := countParts_eq d 1650
  have lo := countParts_eq d (1649 - (j : ℤ))
  change partValue (countParts d 1651) = _ at hi
  rw [show (1649 - (j : ℤ) + 1).toNat = 1650 - j by omega] at lo
  unfold partValue at hi lo
  simp only [natOld]
  omega

def removed (d q : ℕ) : ℕ := (3003 + d - q) / 4

private theorem natKernel_eq_for (d q j : ℕ) (hq : 3514 ≤ q) (hj : q + j < 4650)
    (hD : d ≤ 1650) :
    natKernel d j (4650 - q - j) (removed d q) =
      (signedKernel d j (4649 - (q : ℤ) - j)).toNat := by
  let h := 4650 - q - j
  have hh : (h : ℤ) - 1 = 4649 - (q : ℤ) - j := by dsimp [h]; omega
  rw [← hh]
  have hb : (h : ℤ) - 1 - (1650 - j) + d = 2999 + (d : ℤ) - q := by omega
  apply natKernel_signed
  · unfold removed; omega
  · rw [hb]; unfold removed; omega
  · intro hr
    rw [hb, min_eq_right (by omega)]
    unfold removed at *
    omega

def rankNat (d q j p : ℕ) : ℕ :=
  if q + j < 4650 then
    let h := 4650 - q - j
    natOld d j - max (natKernel d j h (removed d q))
      (natKernel (d - p) j h (removed (d - p) q))
  else 0

theorem rankNat_eq (d q j p : ℕ) (hq : 3514 ≤ q) (hD : d ≤ 1650) (hp : p ≤ d) :
    rankNat d q j p = fastRank d j (4649 - (q : ℤ) - j) p := by
  unfold rankNat fastRank
  by_cases hj : q + j < 4650
  · rw [ite_eq_left hj, ite_eq_right (by omega)]
    simp only
    rw [old_eq, natKernel_eq_for d q j hq hj hD,
      natKernel_eq_for (d-p) q j hq hj (by omega), Nat.cast_sub hp]
    omega
  · rw [ite_eq_right hj, ite_eq_left (by omega)]

def natCell (t j : ℕ) : ℕ :=
  let q := 3514 + t
  let d := cap q
  rankNat 1650 q j 0 - rankNat d q j (valuePower d q j)

theorem natCell_eq (t j : ℕ) : natCell t j = fastCell t j := by
  have hd : cap (3514 + t) ≤ 1650 := by unfold cap; split <;> omega
  have hp : valuePower (cap (3514+t)) (3514+t) j ≤ cap (3514+t) := min_le_left _ _
  unfold natCell fastCell
  simp only
  rw [rankNat_eq 1650 (3514+t) j 0 (by omega) (by decide) (by decide),
    rankNat_eq (cap (3514+t)) (3514+t) j _ (by omega) hd hp]
  push_cast
  rw [show (4649 : ℤ) - (3514 + t) - j = 1135 - t - j by omega]



def sumChunk (f : ℕ → ℕ) (lo n : ℕ) : ℕ :=
  sumRange (fun i => f (lo + i)) n

theorem sumChunk_add (f : ℕ → ℕ) (lo n m : ℕ) :
    sumChunk f lo (n + m) = sumChunk f lo n + sumChunk f (lo+n) m := by
  induction m with
  | zero => simp [sumChunk,sumRange]
  | succ m ih =>
      rw [Nat.add_succ]
      change sumChunk f lo (n+m) + f (lo+(n+m)) =
        sumChunk f lo n + (sumChunk f (lo+n) m + f ((lo+n)+m))
      rw [ih]
      simp only [Nat.add_assoc]

def rowSum (J t : ℕ) : ℕ := sumRange (natCell t) J

theorem sumChunk_eq_fastSavings (J : ℕ) : sumChunk (rowSum J) 0 499 = fastSavings J := by
  unfold sumChunk fastSavings rowSum
  simp only [sumRange_eq, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact natCell_eq _ _

open K1_13_2_3 (combine baseline_budget_on sum_add_pointwise_eq bound_le_baseline savings_parts)

def fees (p₁ p₂ p₃ : BlockIndex → Powers) (i : BlockIndex) : ℕ :=
  if i.1.val < 3514 then blockBound i (combine p₁ p₂ p₃ (fun _ => ⟨0,0,0⟩) i).expand
  else min (baseline i) (TaperNormalize.bound (cap i.1.val) i (power i))

theorem fees_le_baseline (p₁ p₂ p₃ : BlockIndex → Powers) (i : BlockIndex) :
    fees p₁ p₂ p₃ i ≤ baseline i := by
  unfold fees
  split
  · exact bound_le_baseline _ _
  · exact min_le_left _ _



private abbrev zeroPowers : BlockIndex → Powers := fun _ => ⟨0,0,0⟩

private theorem saved_pointwise (p₁ p₂ p₃ : BlockIndex → Powers) (i : BlockIndex) :
    savings i (combine p₁ p₂ p₃ zeroPowers i) + tailSaving i ≤ baseline i - fees p₁ p₂ p₃ i := by
  by_cases hi : i.1.val < 3514
  · simp [fees, tailSaving, hi, show ¬3514 ≤ i.1.val by omega, savings]
  · have h₁ : ¬i.1.val < 2008 := by omega
    have h₂ : ¬i.1.val < 3012 := by omega
    simp only [combine, h₁, h₂, hi, ite_false, zeroPowers, savings, power_zero, show blockBound i (fun _ => 0) = baseline i by rfl,
      Nat.sub_self, Nat.zero_add, fees, tailSaving, show 3514 ≤ i.1.val by omega, ite_true]
    exact Nat.sub_le_sub_left (min_le_right _ _) _

private theorem saved_on (S : Finset BlockIndex) (p₁ p₂ p₃ : BlockIndex → Powers) :
    (∑ i ∈ S, savings i (combine p₁ p₂ p₃ zeroPowers i)) + (∑ i ∈ S, tailSaving i) ≤
      ∑ i ∈ S, (baseline i - fees p₁ p₂ p₃ i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum (s := S)
  intro i _
  exact saved_pointwise p₁ p₂ p₃ i

theorem saved_by_fees (p₁ p₂ p₃ : BlockIndex → Powers) :
    savingsSum w1 p₁ + savingsSum w2 p₂ + savingsSum w3 p₃ + (∑ i : BlockIndex, tailSaving i) ≤
      ∑ i : BlockIndex, (baseline i - fees p₁ p₂ p₃ i) := by
  have h₀ : savingsSum w4 zeroPowers = 0 := by
    unfold savingsSum
    apply Finset.sum_eq_zero
    intro i _
    simp [zeroPowers, savings, power_zero, baseline]
  have h := savings_parts p₁ p₂ p₃ zeroPowers
  rw [h₀, Nat.add_zero] at h
  exact (Nat.add_le_add_right h _).trans (saved_on Finset.univ p₁ p₂ p₃)


end TaperBudget

end Merged_PrimaryTaperBudget

end Merged_PrimaryTaperBudget

-- merged module Low48PrimaryPivotRect
section Merged_Low48PrimaryPivotRect

set_option Elab.async false

-- merged module Low48PrimaryPivotRows
section Merged_Low48PrimaryPivotRows

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Low48PrimaryPivot
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open AnchorPivot82180 (E mon poly Term sound_monomial)
open AnchorPivot82180 (src0 src3 src6 src7 spec0 spec3 spec6 spec7)
open K1_13_2 K1_13_2_2 MvPolynomial
open scoped BigOperators
open AnchorPivot82180 (independent)
open K1_13_2_2 (active_range_le)

def key (e : E) : ℕ :=
  8177403*e.a + 5451602*e.b + 2725802*e.c + 1651*e.f

noncomputable def encode : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom)^(![8177403,5451602,2725802,1651] i : ℕ))

private theorem encode_mon (e : E) : encode (mon e) = Polynomial.X ^ key e := by
  simp [mon, encode, key, ← pow_mul, ← pow_add]

private theorem degree_le (xs : List Term) (v : ℕ)
    (h : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly xs)).degree ≤ (v : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp,hr⟩ := h
    rw [poly, map_add, map_zsmul, encode_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))

private theorem leading {e : E} {v : ℕ} (xs : List Term) (h : v < key e)
    (ht : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly ((1,e)::xs))).degree = (key e : ℕ) := by
  rw [poly, one_zsmul, map_add, encode_mon, Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree_le xs _ ht).trans_lt (WithBot.coe_lt_coe.mpr h)

private theorem leading0 : (encode (poly src0)).degree = (key ⟨1,0,0,0⟩ : ℕ) := by
  unfold src0
  exact leading _ (v := key ⟨0,1,0,0⟩) (by decide) (by decide)
private theorem leading3 : (encode (poly src3)).degree = (key ⟨1,1,0,0⟩ : ℕ) := by
  unfold src3
  exact leading _ (v := key ⟨1,0,1,0⟩) (by decide) (by decide)
private theorem leading6 : (encode (poly src6)).degree = (key ⟨2,0,1,0⟩ : ℕ) := by
  unfold src6
  exact leading _ (v := key ⟨1,2,0,0⟩) (by decide) (by decide)
private theorem leading7 : (encode (poly src7)).degree = (key ⟨1,3,0,0⟩ : ℕ) := by
  unfold src7
  exact leading _ (v := key ⟨2,1,0,1⟩) (by decide) (by decide)
structure Triple where
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq

def Triple.index (p : Triple) := p.b+2*p.c+3*p.f
def Triple.exponent (p : Triple) : E := ⟨1650-p.b-p.c-p.f,p.b,p.c,p.f⟩
def Triple.room (p : Triple) := 1650-p.index
structure Groups where
  fourth : ℕ
  first : ℕ
  second : ℕ

def Groups.width (g : Groups) : ℕ := g.fourth+g.first+g.second
def Groups.gain (g : Groups) : ℕ := 2*g.fourth+g.first+g.second

def Triple.packet (p : Triple) : Groups :=
  let q := min (p.b/3) (min p.room ((p.b+p.c-p.room)/2))
  let singles := min (p.room-q) (p.b+p.c-3*q)
  let first := min (p.b-3*q) singles
  ⟨q,first,singles-first⟩

def Triple.contact (p : Triple) : ℕ := p.c+2*p.f+p.room+p.packet.gain

private theorem packet_valid (p : Triple) :
    p.packet.width ≤ p.room ∧ 3*p.packet.fourth+p.packet.first ≤ p.b ∧
      p.packet.second ≤ p.c := by
  simp only [Triple.packet, Groups.width]
  omega

theorem contact_eq (p : Triple) :
    p.contact = p.c+2*p.f+p.room+
      min (p.b+p.c) (p.room + min (p.b/3) (min p.room ((p.b+p.c-p.room)/2))) := by
  simp only [Triple.contact, Triple.packet, Groups.gain]
  omega

private def linear (p : Triple) := p.room-p.packet.width
private def remainder (p : Triple) : E :=
  let g := p.packet
  ⟨p.exponent.a-(linear p+g.fourth+g.first+2*g.second),
    p.b-(3*g.fourth+g.first),p.c-g.second,p.f⟩

noncomputable def polynomial (p : Triple) : Form :=
  mon (remainder p) * poly src0 ^ linear p *
    poly src3 ^ p.packet.first * poly src6 ^ p.packet.second *
    poly src7 ^ p.packet.fourth

private theorem bot_nsmul (n k : ℕ) :
    k • (n : WithBot ℕ) = ((k*n : ℕ) : WithBot ℕ) := by
  have hn : k • n = k*n := rfl
  exact (WithBot.coe_nsmul n k).symm.trans (congrArg WithBot.some hn)

private theorem bot_add (n k : ℕ) :
    (n : WithBot ℕ) + (k : WithBot ℕ) = ((n+k : ℕ) : WithBot ℕ) := rfl

private theorem row_bounds (p : Triple) (h : p.index ≤ 1650) :
    polynomial p ∈ bandSpace 1650 (p.index : ℤ) 1650 550 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact := by
  obtain ⟨hu,hb,hc⟩ := packet_valid p
  have hs := ((((sound_monomial (remainder p)).mul (spec0.pow (linear p))).mul
    (spec3.pow p.packet.first)).mul (spec6.pow p.packet.second)).mul
    (spec7.pow p.packet.fourth)
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have hTotal : p.exponent.a + p.b + p.c + p.f = 1650 := by
    simp only [Triple.exponent, Triple.index] at *
    omega
  have ha : linear p+p.packet.fourth+p.packet.first+
      2*p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *
    omega
  have helpDegree : (remainder p).deg + linear p + p.packet.first*2 + p.packet.second*3 +
      p.packet.fourth*4 = 1650 := by
    simp only [remainder, E.deg]
    omega
  have helpIndex : (remainder p).index + p.packet.first + 2*p.packet.second +
      3*p.packet.fourth = p.index := by
    simp only [remainder, E.index, Triple.index]
    omega
  have helpTop : p.f + p.packet.second+p.packet.fourth ≤ 550 := by
    simp only [Groups.width, Triple.room, Triple.index] at *
    omega
  have helpUpper : (remainder p).index + linear p + 2*p.packet.first +3*p.packet.second +
      4*p.packet.fourth = 1650 := by
    simp only [Groups.width, Triple.room] at hp
    omega
  have helpOrder : (remainder p).c+2*(remainder p).f + linear p +
      p.packet.first*2+p.packet.second*3+p.packet.fourth*3 = p.contact := by
    simp only [remainder, Triple.contact, Groups.gain]
    unfold Groups.width at hp
    omega
  have hd := hs.band
  simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
    AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
    AnchorPivot82180.data6, AnchorPivot82180.data7] at hd
  have he (f : Fin 4 →₀ ℕ) (hf : f ∈ (polynomial p).support) :=
    (mem_restrictSupport_iff Geom).mp hd hf
  refine ⟨(mem_restrictSupport_iff Geom).mpr ?_, ?_⟩
  · intro e helem
    obtain ⟨h0,h1,h2,h3⟩ := he e helem
    refine ⟨?_,?_,?_,?_⟩
    · simpa [Nat.mul_comm] using (h0.trans (by omega))
    · omega
    · have := helpUpper
      omega
    · exact h3.trans (by simpa [remainder,Nat.mul_comm] using helpTop)
  · have hContact := hs.contact
    simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
      AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
      AnchorPivot82180.data6, AnchorPivot82180.data7] at hContact
    exact restrictWeightedOrder_anti _ (by omega) hContact
private theorem degree_products (A B C D E : Polynomial Geom) (k l m n a b c d e : ℕ)
    (hA : A.degree = (a : WithBot ℕ)) (hB : B.degree = (b : WithBot ℕ))
    (hC : C.degree = (c : WithBot ℕ)) (hD : D.degree = (d : WithBot ℕ))
    (hE : E.degree = (e : WithBot ℕ)) :
    (A*B^k*C^l*D^m*E^n).degree = ((a+k*b+l*c+m*d+n*e : ℕ) : WithBot ℕ) := by
  simp only [Polynomial.degree_mul, Polynomial.degree_pow, hA, hB, hC, hD, hE,
    bot_nsmul, bot_add]

private theorem row_key (p : Triple) (h : p.index ≤ 1650) :
    key (remainder p) + linear p * key ⟨1,0,0,0⟩ +
      p.packet.first * key ⟨1,1,0,0⟩ + p.packet.second * key ⟨2,0,1,0⟩ +
      p.packet.fourth * key ⟨1,3,0,0⟩ = key p.exponent := by
  obtain ⟨hu,hb,hc⟩ := packet_valid p
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have ha : linear p+p.packet.fourth+p.packet.first+2*p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *
    omega
  have hA : (remainder p).a + (linear p+p.packet.fourth+p.packet.first+2*p.packet.second) =
      p.exponent.a := Nat.sub_add_cancel ha
  have hB : (remainder p).b + (3*p.packet.fourth+p.packet.first) =
      p.exponent.b := Nat.sub_add_cancel hb
  have hC : (remainder p).c + p.packet.second = p.exponent.c := Nat.sub_add_cancel hc
  have hF : p.exponent.f = (remainder p).f := rfl
  unfold key
  rw [← hA, ← hB, ← hC, hF]
  ring

private theorem deg_remainder (p : Triple) :
    (encode (mon (remainder p))).degree = (key (remainder p) : WithBot ℕ) := by
  rw [encode_mon, Polynomial.degree_X_pow]

private theorem row_degree (p : Triple) (h : p.index ≤ 1650) :
    (encode (polynomial p)).degree = (key p.exponent : ℕ) := by
  rw [polynomial, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  exact (degree_products _ _ _ _ _ (linear p) p.packet.first p.packet.second p.packet.fourth
    _ _ _ _ _ (deg_remainder p) leading0 leading3 leading6 leading7).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (row_key p h))

theorem row_sound (p : Triple) (h : p.index ≤ 1650) :
    polynomial p ∈ bandSpace 1650 (p.index : ℤ) 1650 550 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact ∧
      (encode (polynomial p)).degree = (key p.exponent : ℕ) :=
  ⟨(row_bounds p h).1, (row_bounds p h).2, row_degree p h⟩

theorem key_injective (p q : Triple) (hp : p.index ≤ 1650) (hq : q.index ≤ 1650)
    (h : key p.exponent = key q.exponent) : p = q := by
  have hform (r : Triple) (hr : r.index ≤ 1650) :
      key r.exponent = 2725801*(4950-r.index) + 1651*r.f + r.c := by
    simp only [key, Triple.exponent, Triple.index] at *
    omega
  rw [hform p hp,hform q hq] at h
  have hi : p.index=q.index := by unfold Triple.index at *; omega
  rw [hi] at h
  have hcf : p.c=q.c ∧ p.f=q.f := by unfold Triple.index at *; omega
  rcases p with ⟨pb,pc,pf⟩
  rcases q with ⟨qb,qc,qf⟩
  simp only [Triple.index] at hi
  simp only at hcf
  obtain ⟨rfl,rfl⟩ := hcf
  congr
  omega


end Low48PrimaryPivot

end Merged_Low48PrimaryPivotRows

-- merged module Low48PrimaryPivotCore
section Merged_Low48PrimaryPivotCore

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Low48PrimaryPivot
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open AnchorPivot82180 (E mon poly Term sound_monomial)
open AnchorPivot82180 (src0 src3 src6 src7 spec0 spec3 spec6 spec7)
open K1_13_2 K1_13_2_2 MvPolynomial
open scoped BigOperators
open AnchorPivot82180 (independent)
open K1_13_2_2 (active_range_le)

private def ofExp (e : JetExp) : Triple := ⟨e 1,e 2,e 3⟩

private theorem old_jet_index (e : JetExp) :
    e.weight oldWeight = (ofExp e).index := by
  simp [oldWeight, ofExp, Triple.index, Finsupp.weight_eq_sum, Fin.sum_univ_four, smul_eq_mul, mul_comm]

private theorem old_jet_degree (e : JetExp) :
    e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := by
  simp [gradeWeight, Finsupp.weight_eq_sum, Fin.sum_univ_four]

private theorem source_data {i : BlockIndex} (hs : 1650 ≤ i.1.val)
    {e : JetExp} (he : e ∈ oldColumns (initialFlag i)) :
    (ofExp e).index ≤ 1650 ∧ -(offset i) ≤ ((ofExp e).index : ℤ) ∧
      e 0 + e 1 + e 2 + e 3 = 1650 := by
  obtain ⟨hgrade,hlo,hhi,_⟩ := mem_oldColumns.mp he
  rw [old_jet_index] at hlo hhi
  rw [old_jet_degree] at hgrade
  have hg : (initialFlag i).degree = 1650 := by
    change min (i.1.val : ℤ) 1650 = 1650
    omega
  change ((ofExp e).index : ℤ) ≤ 1650 at hhi
  rw [hg] at hgrade
  push_cast at hgrade
  exact ⟨by omega,hlo,by omega⟩

private theorem triple_injOn {i : BlockIndex} (hs : 1650 ≤ i.1.val) :
    Set.InjOn ofExp (↑(oldColumns (initialFlag i)) : Set JetExp) := by
  intro e he f hf h
  have h1 := congrArg Triple.b h
  have h2 := congrArg Triple.c h
  have h3 := congrArg Triple.f h
  simp only [ofExp] at h1 h2 h3
  have hd : e 0 + e 1 + e 2 + e 3 = 1650 := (source_data hs he).2.2
  have hdf : f 0 + f 1 + f 2 + f 3 = 1650 := (source_data hs hf).2.2
  ext j
  fin_cases j
  · change e 0 = f 0
    omega
  · exact h1
  · exact h2
  · exact h3

private def good (i : BlockIndex) (e : JetExp) : Prop :=
  (initialFlag i).order.toNat ≤ (ofExp e).contact

private instance (i : BlockIndex) (e : JetExp) : Decidable (good i e) := by
  unfold good
  infer_instance

private theorem good_kernel {i : BlockIndex} (hs : 1650 ≤ i.1.val)
    (e : ↑((oldColumns (initialFlag i)).filter (good i))) :
    ∃ w : LinearMap.ker (flagContact (initialFlag i)),
      (encode (w.val : Form)).degree = (key (ofExp e).exponent : ℕ) := by
  obtain ⟨he,hg⟩ := Finset.mem_filter.mp e.property
  let p := ofExp e
  obtain ⟨hi,hl,_⟩ := source_data hs he
  obtain ⟨hBand,hContact,hKey⟩ := row_sound p hi
  have hOld : polynomial p ∈ oldSpace (initialFlag i) := by
    intro e he
    have h := (mem_restrictSupport_iff Geom).mp hBand he
    change K1_13_1_1.BandExponent 1650 p.index 1650 550 e at h
    obtain ⟨hd,hlow,hupp,ht⟩ := h
    refine ⟨?_,hl.trans hlow,hupp,?_⟩
    · have hweight : gradeWeight = (fun _ : Fin 4 => (1 : ℕ)) := rfl
      have hg : (initialFlag i).degree = 1650 := by
        change min (i.1.val : ℤ) 1650 = 1650
        omega
      rw [hweight, ← Finsupp.degree_eq_weight_one, hg]
      exact_mod_cast hd
    · change (e 3 : ℤ) ≤ 550
      exact_mod_cast ht
  let q : oldSpace (initialFlag i) := ⟨polynomial p,hOld⟩
  have hz : q ∈ LinearMap.ker (flagContact (initialFlag i)) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ hg hContact
  exact ⟨⟨q,hz⟩,hKey⟩

private theorem rank_le_bad (i : BlockIndex) (hs : 1650 ≤ i.1.val) :
    Module.finrank Geom (LinearMap.range (originBlock i)) ≤
      ((oldColumns (initialFlag i)).filter (fun e => ¬ good i e)).card := by
  classical
  let S := (oldColumns (initialFlag i)).filter (good i)
  let w : S → LinearMap.ker (flagContact (initialFlag i)) :=
    fun e => Classical.choose (good_kernel hs e)
  let L : LinearMap.ker (flagContact (initialFlag i)) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((oldSpace (initialFlag i)).subtype.comp (LinearMap.ker _).subtype)
  have keyInj : Function.Injective (fun e : S => key (ofExp e).exponent) := by
    intro p q hkey
    have hp := (Finset.mem_filter.mp p.property).1
    have hq := (Finset.mem_filter.mp q.property).1
    exact Subtype.ext (triple_injOn hs hp hq
      (key_injective _ _ (source_data hs hp).1 (source_data hs hq).1 hkey))
  have hind := independent L w (fun e => key (ofExp e).exponent) keyInj
    (fun e => Classical.choose_spec (good_kernel hs e))
  have hdim := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  have hnull := (flagContact (initialFlag i)).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hnull
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := oldColumns (initialFlag i)) (good i)
  have hbound := (K1_13_2_2_1.proof i).trans (Submodule.finrank_mono (active_range_le i))
  change S.card ≤ _ at hdim
  change S.card + _ = _ at hpartition
  omega

abbrev Column := Fin 551 × Fin 826 × Fin 1651

def columnPoint (q : Column) : Triple := ⟨q.2.2.val,q.2.1.val,q.1.val⟩

private def slot (p : Triple) (h : p.index ≤ 1650) : Column :=
  ⟨⟨p.f,by unfold Triple.index at h; omega⟩,
    ⟨p.c,by unfold Triple.index at h; omega⟩,
    ⟨p.b,by unfold Triple.index at h; omega⟩⟩

private theorem slot_inv (p : Triple) (h : p.index ≤ 1650) : columnPoint (slot p h) = p := by
  cases p
  rfl

def pays (i : BlockIndex) (q : Column) : Prop :=
  let p := columnPoint q
  p.index ≤ 1650 ∧ -offset i ≤ (p.index : ℤ) ∧ p.contact < (initialFlag i).order.toNat

instance (i : BlockIndex) (q : Column) : Decidable (pays i q) := by
  unfold pays
  infer_instance

def charge (i : BlockIndex) (q : Column) : ℕ := if pays i q then 1 else 0

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 26000 in
theorem block_le_charge (i : BlockIndex) (hs : 1650 ≤ i.1.val) :
    Module.finrank Geom (LinearMap.range (originBlock i)) ≤ ∑ q, charge i q := by
  classical
  let f : JetExp → Column := fun e =>
    if hp : (ofExp e).index ≤ 1650 then slot (ofExp e) hp else default
  let S : Finset JetExp := (oldColumns (initialFlag i)).filter (fun e => ¬ good i e)
  let T : Finset (Column) := Finset.univ.filter (pays i)
  have hT : (∑ q, charge i q) = T.card := by
    unfold charge T
    rw [Finset.sum_boole]
    rfl
  rw [hT]
  refine (rank_le_bad i hs).trans (Finset.card_le_card_of_injOn (s := S) (t := T) f ?_ ?_)
  · intro e he
    have helem : e ∈ (oldColumns (initialFlag i)).filter (fun e => ¬ good i e) := he
    obtain ⟨hm,hbad⟩ := Finset.mem_filter.mp helem
    obtain ⟨hi,hl,_⟩ := source_data hs hm
    unfold f
    rw [dite_eq_left hi]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold pays
    rw [slot_inv]
    exact ⟨hi,hl,lt_of_not_ge hbad⟩
  · intro e he q hq h
    have hem := (Finset.mem_filter.mp
      (show e ∈ (oldColumns (initialFlag i)).filter (fun e => ¬ good i e) from he)).1
    have hqm := (Finset.mem_filter.mp
      (show q ∈ (oldColumns (initialFlag i)).filter (fun e => ¬ good i e) from hq)).1
    have hei := (source_data hs hem).1
    have hqi := (source_data hs hqm).1
    simp only [f, dite_eq_left hei, dite_eq_left hqi] at h
    have heq := congrArg columnPoint h
    rw [slot_inv,slot_inv] at heq
    exact triple_injOn hs hem hqm heq


end Low48PrimaryPivot

end Merged_Low48PrimaryPivotCore

-- merged module Low48PrimaryPivotRect
section Merged_Low48PrimaryPivotRect

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

namespace Low48PrimaryPivot
open K1_13 (Geom)
open K1_13_2 K1_13_2_3 Finset
open scoped BigOperators

/-- Twice the triangular number of the positive part of an integer. -/
def twiceTri (x : ℤ) : ℤ := max 0 x * (max 0 x + 1)

private theorem tri_step (x : ℤ) : twiceTri (x+1) - twiceTri x = 2 * max 0 (x+1) := by
  by_cases hx : 0 ≤ x
  · simp only [twiceTri, max_eq_right hx, max_eq_right (show 0 ≤ x+1 by omega)]
    ring
  · have h1 : x+1 ≤ 0 := by omega
    simp [twiceTri, max_eq_left h1, max_eq_left (le_of_not_ge hx)]

private theorem sum_ramp (a b k : ℤ) (h : a ≤ b) :
    (∑ l ∈ Ico a b, 2 * max 0 (l-k+1)) = twiceTri (b-k) - twiceTri (a-k) := by
  rw [Int.Ico_eq_finset_map, sum_map]
  let n := (b-a).toNat
  have hn : a+(n : ℤ) = b := by dsimp [n]; omega
  have eq (l : ℕ) :
      2 * max 0 (a+(l : ℤ)-k+1) =
        twiceTri (a+((l+1 : ℕ) : ℤ)-k) - twiceTri (a+(l : ℤ)-k) := by
    push_cast
    rw [show a+((l : ℤ)+1)-k = a+(l : ℤ)-k+1 by ring, tri_step]
  change (∑ l ∈ range n, 2 * max 0 (a+(l : ℤ)-k+1)) = _
  simp_rw [eq]
  rw [sum_range_sub (fun l : ℕ => twiceTri (a+(l : ℤ)-k)) n, hn]
  simp

private theorem cut_card (q0 q1 l k : ℤ) (hq : q0 ≤ q1) :
    (((Ico q0 q1).filter (fun q => k ≤ l-q)).card : ℤ) =
      max 0 (l-k+1-q0) - max 0 (l-k+1-q1) := by
  have eq : (Ico q0 q1).filter (fun q => k ≤ l-q) = Ico q0 (min q1 (l-k+1)) := by
    ext q
    simp only [mem_filter, mem_Ico, lt_min_iff]
    omega
  rw [eq, Int.card_Ico]
  omega

def cutFee (l0 l1 q0 q1 k : ℤ) : ℤ :=
  twiceTri (l1-k-q0) - twiceTri (l0-k-q0) -
    (twiceTri (l1-k-q1) - twiceTri (l0-k-q1))

private theorem sum_cut (l0 l1 q0 q1 k : ℤ) (hl : l0 ≤ l1) (hq : q0 ≤ q1) :
    2 * ↑(((Ico l0 l1).product (Ico q0 q1)).filter (fun x => k ≤ x.1-x.2)).card =
      cutFee l0 l1 q0 q1 k := by
  rw [natCast_card_filter (fun x : ℤ × ℤ => k ≤ x.1-x.2)]
  have hprod :
      (∑ x ∈ (Ico l0 l1).product (Ico q0 q1), if k ≤ x.1-x.2 then (1 : ℤ) else 0) =
        ∑ l ∈ Ico l0 l1, ∑ q ∈ Ico q0 q1, if k ≤ l-q then (1 : ℤ) else 0 :=
    sum_product (Ico l0 l1) (Ico q0 q1) (fun x : ℤ × ℤ => if k ≤ x.1-x.2 then (1 : ℤ) else 0)
  rw [hprod]
  unfold cutFee
  have eq (l : ℤ) :
      (∑ q ∈ Ico q0 q1, (if k ≤ l-q then (1 : ℤ) else 0)) =
        max 0 (l-k+1-q0) - max 0 (l-k+1-q1) := by
    rw [← cut_card q0 q1 l k hq, natCast_card_filter]
  simp_rw [eq, mul_sum, mul_sub]
  rw [sum_sub_distrib]
  have ramp (q : ℤ) : (∑ l ∈ Ico l0 l1, 2 * max 0 (l-k+1-q)) =
      twiceTri (l1-k-q) - twiceTri (l0-k-q) := by
    have h (l : ℤ) : l-k+1-q = l-(k+q)+1 := by ring
    simp_rw [h]
    simpa only [sub_add_eq_sub_sub] using sum_ramp l0 l1 (k+q) hl
  rw [ramp, ramp]

def fee2 (l0 l1 q0 q1 a b : ℤ) : ℤ :=
  cutFee l0 l1 q0 q1 a - cutFee l0 l1 q0 q1 b

theorem band_card (l0 l1 q0 q1 a b : ℤ)
    (hl : l0 ≤ l1) (hq : q0 ≤ q1) (hab : a ≤ b) :
    2 * ↑(((Ico l0 l1).product (Ico q0 q1)).filter
      (fun x => a ≤ x.1-x.2 ∧ x.1-x.2 < b)).card = fee2 l0 l1 q0 q1 a b := by
  let S := (Ico l0 l1).product (Ico q0 q1)
  let A := S.filter (fun x => a ≤ x.1-x.2 ∧ x.1-x.2 < b)
  let B := S.filter (fun x => b ≤ x.1-x.2)
  have disjoint : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    have ha := (mem_filter.mp hx).2.2
    have hb := (mem_filter.mp hy).2
    omega
  have union : A ∪ B = S.filter (fun x => a ≤ x.1-x.2) := by
    ext x
    by_cases h : x ∈ S
    · simp only [A, B, mem_union, mem_filter, h, true_and]
      omega
    · simp [A, B, h]
  have hcard : (A.card : ℤ) + B.card = ((S.filter (fun x => a ≤ x.1-x.2)).card : ℤ) := by
    exact_mod_cast ((card_union_of_disjoint disjoint).symm.trans (congrArg card union))
  have hA := sum_cut l0 l1 q0 q1 a hl hq
  have hB := sum_cut l0 l1 q0 q1 b hl hq
  change 2 * (A.card : ℤ) = _
  change 2 * ((S.filter (fun x => a ≤ x.1-x.2)).card : ℤ) = _ at hA
  change 2 * (B.card : ℤ) = _ at hB
  unfold fee2
  omega

def indexLo (w : Window) : ℤ := 1650-w.offsetHi
def indexHi (w : Window) (p : Triple) : ℤ :=
  max (indexLo w) (min (1651-(w.offsetLo : ℤ)) (p.index+1 : ℤ))
def orderHi (w : Window) : ℤ := 4651-w.diagonalLo
def orderLo (w : Window) (p : Triple) : ℤ :=
  min (orderHi w) (max (4650-(w.diagonalHi : ℤ)) (p.contact+1 : ℤ))

def columnFee2 (w : Window) (p : Triple) : ℤ :=
  if p.index ≤ 1650 then
    fee2 (indexLo w) (indexHi w p) (orderLo w p) (orderHi w)
      ((w.gradeLo : ℤ)-3000) ((w.gradeHi : ℤ)-3000)
  else 0

def debit (w : Window) : ℕ :=
  ∑ i : BlockIndex, if w.Contains i then ∑ q : Column, charge i q else 0

private theorem column_le_fee_on (w : Window) (hgrade : w.gradeLo ≤ w.gradeHi)
    (q : Column) (rows : Finset BlockIndex) :
    2 * ↑(∑ i ∈ rows, if w.Contains i then charge i q else 0) ≤
      columnFee2 w (columnPoint q) := by
  let p := columnPoint q
  by_cases hp : p.index ≤ 1650
  · rw [columnFee2, ite_eq_left hp]
    let S := rows.filter (fun i => w.Contains i ∧ pays i q)
    let R := ((Ico (indexLo w) (indexHi w p)).product (Ico (orderLo w p) (orderHi w))).filter
      (fun x => (w.gradeLo : ℤ)-3000 ≤ x.1-x.2 ∧ x.1-x.2 < (w.gradeHi : ℤ)-3000)
    have hsum : (∑ i ∈ rows, if w.Contains i then charge i q else 0) = S.card := by
      calc
        _ = ∑ i ∈ rows, if w.Contains i ∧ pays i q then 1 else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hw : w.Contains i <;> simp [charge,hw]
        _ = _ := sum_boole _ _
    have hc : S.card ≤ R.card := by
      let f (i : BlockIndex) : ℤ × ℤ := (1650-i.2.val,4650-(i.1.val : ℤ)-i.2.val)
      refine card_le_card_of_injOn f ?_ ?_
      · intro i hi
        change i ∈ rows.filter (fun i => w.Contains i ∧ pays i q) at hi
        have hm : w.Contains i ∧ pays i q :=
          ((Finset.mem_filter (s := rows)
            (p := fun i => w.Contains i ∧ pays i q)).mp hi).2
        obtain ⟨hw,hpays⟩ := hm
        obtain ⟨hgl,hgh,hol,hoh,hdl,hdh⟩ := hw
        have hpos : 0 ≤ (initialFlag i).order := by
          dsimp [pays,p] at hpays
          have h := hpays.2.2
          omega
        obtain ⟨_, hidx, hcontact⟩ := hpays
        change -offset i ≤ (p.index : ℤ) at hidx
        change p.contact < (initialFlag i).order.toNat at hcontact
        change f i ∈ R
        simp only [initialFlag, offset] at hidx hcontact hpos
        apply Finset.mem_filter.mpr
        refine ⟨?_, ?_⟩
        · change f i ∈ (Ico (indexLo w) (indexHi w p)) ×ˢ (Ico (orderLo w p) (orderHi w))
          rw [Finset.mem_product]
          simp only [mem_Ico, f, indexLo, indexHi, orderLo, orderHi]
          omega
        · dsimp [f]
          omega
      · intro i _ j _ he
        have h1 := congrArg Prod.fst he
        have h2 := congrArg Prod.snd he
        simp only [f] at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hf := band_card (indexLo w) (indexHi w p) (orderLo w p) (orderHi w)
      ((w.gradeLo : ℤ)-3000) ((w.gradeHi : ℤ)-3000)
      (le_max_left _ _) (min_le_left _ _) (by omega)
    change 2 * (R.card : ℤ) = _ at hf
    rw [hsum, ← hf]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by decide)
  · rw [columnFee2, ite_eq_right hp]
    have hz (i : BlockIndex) : charge i q = 0 := by
      unfold charge pays
      simp [p,hp]
    simp [hz]

private theorem debit_le_fee_on (w : Window) (hgrade : w.gradeLo ≤ w.gradeHi)
    (rows : Finset BlockIndex) (columns : Finset Column) :
    2 * ↑(∑ i ∈ rows, if w.Contains i then ∑ q ∈ columns, charge i q else 0) ≤
      ∑ q ∈ columns, columnFee2 w (columnPoint q) := by
  have h (i : BlockIndex) :
      (if w.Contains i then ∑ q ∈ columns, charge i q else 0) =
        ∑ q ∈ columns, if w.Contains i then charge i q else 0 := by
    split <;> simp [*]
  simp_rw [h]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  have hq := column_le_fee_on w hgrade q rows
  push_cast at hq
  exact hq

theorem debit_le_fee (w : Window) (hgrade : w.gradeLo ≤ w.gradeHi) :
    2 * (debit w : ℤ) ≤ ∑ q : Column, columnFee2 w (columnPoint q) :=
  debit_le_fee_on w hgrade univ univ

end Low48PrimaryPivot

end Merged_Low48PrimaryPivotRect

end Merged_Low48PrimaryPivotRect
