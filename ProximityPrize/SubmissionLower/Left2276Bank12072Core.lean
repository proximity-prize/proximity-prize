import ProximityPrize.SubmissionLower.Z6970PlateauFastPath
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

namespace Left2276Bank12072

open K1_13 (Geom Row Shape shape InBox embed)
open K1_13_2 (SourceExponent SourcePolynomial Local topWeight toRow Flag residualFlag factorFlag
  cumulative cappedCount targetCount oldCount kernelLower)
open K1_13_2_2 (JetExp JetPoly gradeWeight oldWeight oldSpace oldExponents oldColumns
  mem_oldColumns finrank_oldSpace flagContact shearImage shearImage_grade coordinateChange
  contactWeight rank_zero_of_order_nonpos lower_le_kernel)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open K1_13_2_3 (Powers)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open AnchorPivot82180 (E mon poly Term sound_monomial src0 src3 src6 src7 spec0 spec3 spec6 spec7 independent)
open P3 (I K node)
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open Low48PrimaryPivot (twiceTri band_card fee2 cutFee)
open ExpandedTaper6970 (differentiated)
open ExpandedPrimary6970 (TrueWeightLE)
open ExpandedTaper6970.RemFast (SP spv spAdd spSub spScale cpN cnN cumPrefixPN
  spv_add spv_sub spv_scale cumP_eq cumPrefixPN_eq)
open scoped BigOperators

section TaperNormalize12

noncomputable section

def cap12 (q : ℕ) : ℕ := if q < 10542 then 5179 else (401808 - 27 * q) / 25

theorem cap12_antitone : Antitone cap12 := by
  intro a b hab
  unfold cap12
  split <;> split <;> omega

theorem high_monomial_vanishes_8994 (e : SourceExponent) (c : Geom) (he : 8994 ≤ e none) :
    localConstraintAt 8994 0 0 (MvPolynomial.monomial e c) = 0 := by
  change MvPolynomial.weightedTruncation (localContactWeight 3) 8994
    (MvPolynomial.bind₁ (unscaledLocalImage 3 0 0) (MvPolynomial.monomial e c)) = 0
  apply (MvPolynomial.weightedTruncation_eq_zero_iff _ _ _).mpr
  refine MvPolynomial.bind₁_mem_restrictWeightedOrder
    (w := fun v : JetVariable 3 => v.elim 1 (fun _ => 0)) ?_ ?_
  · intro v
    cases v with
    | none =>
      simpa only [unscaledLocalImage, map_zero, zero_add, Option.elim_none] using
        (MvPolynomial.X_mem_restrictWeightedOrder (R := Geom)
          (localContactWeight 3) (localT 3) (m := 1) (by rfl))
    | some j => simp
  · exact (MvPolynomial.monomial_mem_restrictWeightedOrder _ _ _ _).mpr
      (Or.inl (by simpa only [Finsupp.weight_elim_one_zero] using he))

def SourceEligible12 (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 12072 ∧
  e.weight jetDerivativeWeight ≤ 5179 ∧
  e.weight topWeight ≤ 1726 ∧
  e.weight (differentialWeight 133671) ≤ 8994 * 180265 - 1

def sourceExponents12 : Set SourceExponent := { e | SourceEligible12 e }

theorem sourceExponents12_finite : sourceExponents12.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133671)
    ?_ (8994 * 180265 - 1)).subset (fun e he => he.2.2.2)
  intro v
  cases v with
  | none => decide
  | some j =>
    exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133671) j).ne'

def SourceSpace12 : Submodule Geom SourcePolynomial :=
  MvPolynomial.restrictSupport Geom sourceExponents12

instance : Module.Finite Geom SourceSpace12 :=
  MvPolynomial.restrictSupport_finite sourceExponents12_finite

abbrev BlockIndex12 := Fin 12073 × Fin 14173

def offset12 (i : BlockIndex12) : ℤ := (i.2.val : ℤ) - 5179

def sourceBlock12 (i : BlockIndex12) : Set SourceExponent :=
  { e | SourceEligible12 e ∧ e none < 8994 ∧
    e.weight jetDegreeWeight = i.1.val ∧ (e none : ℤ) - e.weight jetDerivativeWeight = offset12 i }

def rawFlag12 (i : BlockIndex12) : Flag :=
  ⟨min i.1.val 5179, -offset12 i, 5179, 1726, 8994 - (i.1.val : ℤ) - offset12 i⟩

def blockExponents12 (k : ℕ) (i : BlockIndex12) : Set SourceExponent :=
  { e | e ∈ sourceBlock12 i ∧ e (some 1) + e (some 2) + e (some 3) ≤ k }

def BlockSpace12 (k : ℕ) (i : BlockIndex12) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents12 k i)

instance (k : ℕ) (i : BlockIndex12) : Module.Finite Geom (BlockSpace12 k i) :=
  restrictSupport_finite (sourceExponents12_finite.subset (fun _ h => h.1.1))

def originBlock12 (k : ℕ) (i : BlockIndex12) : BlockSpace12 k i →ₗ[Geom] Local :=
  (localConstraintAt 8994 0 0).domRestrict (BlockSpace12 k i)

def residualDegree12 (k : ℕ) (i : BlockIndex12) : ℕ := min i.1.val k

def activeFlag12 (k : ℕ) (i : BlockIndex12) : Flag :=
  { rawFlag12 i with
    upper := min (rawFlag12 i).upper (8993 - offset12 i)
    degree := (residualDegree12 k i : ℤ) }

def initialFlag12 (k : ℕ) (i : BlockIndex12) : Flag :=
  { rawFlag12 i with degree := (residualDegree12 k i : ℤ) }

private theorem active_degree12 (k : ℕ) (i : BlockIndex12) :
    (activeFlag12 k i).degree = (residualDegree12 k i : ℤ) := rfl

private def removed12 (k : ℕ) (i : BlockIndex12) : ℕ := i.1.val - residualDegree12 k i

private def stripped12 (k : ℕ) (i : BlockIndex12) (e : SourceExponent) : JetExp :=
  Finsupp.equivFunOnFinite.symm
    ![e (some 0) - removed12 k i, e (some 1), e (some 2), e (some 3)]

private theorem source_grade12 (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]

private theorem source_index12 (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]

private theorem removed12_le (k : ℕ) (i : BlockIndex12) (e : blockExponents12 k i) :
    removed12 k i ≤ e.val (some 0) := by
  have hd := e.property.1.2.2.1
  have hcap := e.property.2
  rw [source_grade12] at hd
  simp only [removed12, residualDegree12]
  omega

private theorem stripped12_mem (k : ℕ) (i : BlockIndex12) (e : blockExponents12 k i) :
    stripped12 k i e ∈ oldExponents (activeFlag12 k i) := by
  have hd := e.property.1.2.2.1
  have hj := e.property.1.1.2.1
  have hc := e.property.1.1.2.2.1
  have hx := e.property.1.2.1
  have hg := e.property.1.2.2.2
  have ha := removed12_le k i e
  rw [source_grade12] at hd
  rw [source_index12] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul] at hc
  change ((stripped12 k i e).weight gradeWeight : ℤ) = (activeFlag12 k i).degree ∧
    -offset12 i ≤ ((stripped12 k i e).weight oldWeight : ℤ) ∧
    ((stripped12 k i e).weight oldWeight : ℤ) ≤ min 5179 (8993 - offset12 i) ∧
    ((stripped12 k i e) 3 : ℤ) ≤ 1726
  rw [active_degree12]
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, stripped12,
    smul_eq_mul, Nat.mul_comm]
  simp only [removed12, residualDegree12] at *
  omega

private def encodeColumn12 (k : ℕ) (i : BlockIndex12) (e : blockExponents12 k i) :
    oldSpace (activeFlag12 k i) := by
  refine ⟨monomial (stripped12 k i e) 1, ?_⟩
  change monomial (stripped12 k i e) 1 ∈ restrictSupport Geom (oldExponents (activeFlag12 k i))
  exact (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped12_mem k i e))

private def encodeBlock12 (k : ℕ) (i : BlockIndex12) :
    BlockSpace12 k i →ₗ[Geom] oldSpace (activeFlag12 k i) :=
  (basisRestrictSupport Geom (blockExponents12 k i)).constr Geom (encodeColumn12 k i)

private theorem encodeBlock12_basis (k : ℕ) (i : BlockIndex12) (e : blockExponents12 k i) :
    ((encodeBlock12 k i (basisRestrictSupport Geom (blockExponents12 k i) e)) : JetPoly) =
      monomial (stripped12 k i e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport Geom (blockExponents12 k i)).constr_basis Geom (encodeColumn12 k i) e)

local notation "LT" => (MvPolynomial.X (localT 3) : Local)
local notation "LE" => (MvPolynomial.X (localE 3) : Local)
private def jetVar12 (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage12 : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage12 : Fin 4 → Local :=
  ![LT * LE, LT * jetVar12 0, LT ^ 2 * jetVar12 1, LT ^ 3 * jetVar12 2]
private def originSubst12 : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0

private theorem scaled_shear_zero12 : bind₁ scaledImage12 (shearImage 0) = valueImage12 := by
  simp [shearImage, scaledImage12, valueImage12, unscaledLocalImage, localCorrection,
    Fin.sum_univ_three, jetVar12]
  ring

private theorem scaled_shear_succ12 (j : Fin 3) :
    bind₁ scaledImage12 (shearImage j.succ) = LT ^ j.succ.val * jetVar12 j := by
  fin_cases j <;> simp [shearImage, scaledImage12]

private theorem bind_monomial_one12 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)

private theorem origin_monomial12 (e : SourceExponent) :
    originSubst12 (monomial e 1) = LT ^ e none *
      (valueImage12 ^ e (some 0) * (jetVar12 0) ^ e (some 1) *
        (jetVar12 1) ^ e (some 2) * (jetVar12 2) ^ e (some 3)) := by
  rw [originSubst12, unscaledLocalSubstitution, bind_monomial_one12, Fintype.prod_option,
    Fin.prod_univ_four]
  change (C (0 : Geom) + LT) ^ e none *
    (valueImage12 ^ e (some 0) * (jetVar12 0) ^ e (some 1) *
      (jetVar12 1) ^ e (some 2) * (jetVar12 2) ^ e (some 3)) = _
  simp

private theorem stripped_monomial12 (k : ℕ) (i : BlockIndex12) (e : SourceExponent) :
    bind₁ scaledImage12 (coordinateChange (monomial (stripped12 k i e) 1)) =
    valueImage12 ^ (e (some 0) - removed12 k i) *
      (LT * jetVar12 0) ^ e (some 1) * (LT ^ 2 * jetVar12 1) ^ e (some 2) *
        (LT ^ 3 * jetVar12 2) ^ e (some 3) := by
  rw [coordinateChange, bind₁_bind₁, bind_monomial_one12, Fin.prod_univ_four]
  have h1 := scaled_shear_succ12 (0 : Fin 3)
  have h2 := scaled_shear_succ12 (1 : Fin 3)
  have h3 := scaled_shear_succ12 (2 : Fin 3)
  change bind₁ scaledImage12 (shearImage 1) = LT ^ 1 * jetVar12 0 at h1
  change bind₁ scaledImage12 (shearImage 2) = LT ^ 2 * jetVar12 1 at h2
  change bind₁ scaledImage12 (shearImage 3) = LT ^ 3 * jetVar12 2 at h3
  simp [scaled_shear_zero12, h1, h2, h3, stripped12]

private theorem shifted_origin_monomial12 (k : ℕ) (i : BlockIndex12) (e : blockExponents12 k i) :
    LT ^ (-offset12 i).toNat * originSubst12 (monomial e.val 1) =
    LT ^ (offset12 i).toNat * valueImage12 ^ removed12 k i *
      bind₁ scaledImage12 (coordinateChange (monomial (stripped12 k i e) 1)) := by
  have hx := e.property.1.2.2.2
  rw [source_index12] at hx
  have ht : (-offset12 i).toNat + e.val none =
      (offset12 i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
  have ha : removed12 k i + (e.val (some 0) - removed12 k i) = e.val (some 0) := by
    have := removed12_le k i e; omega
  have hT : LT ^ (-offset12 i).toNat * LT ^ e.val none =
      LT ^ (offset12 i).toNat * LT ^ e.val (some 1) * LT ^ (2 * e.val (some 2)) *
        LT ^ (3 * e.val (some 3)) := by
    simpa only [pow_add] using congrArg (LT ^ ·) ht
  have hA : valueImage12 ^ e.val (some 0) =
      valueImage12 ^ removed12 k i * valueImage12 ^ (e.val (some 0) - removed12 k i) := by
    rw [← pow_add, ha]
  rw [origin_monomial12, stripped_monomial12]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (LT ^ (-offset12 i).toNat * LT ^ e.val none) *
        (valueImage12 ^ e.val (some 0) * (jetVar12 0) ^ e.val (some 1) *
          (jetVar12 1) ^ e.val (some 2) * (jetVar12 2) ^ e.val (some 3)) := by ring
    _ = _ := by rw [hT, hA]; ring

private theorem shifted_origin12 (k : ℕ) (i : BlockIndex12) (p : BlockSpace12 k i) :
    LT ^ (-offset12 i).toNat * originSubst12 (p : SourcePolynomial) =
    LT ^ (offset12 i).toNat * valueImage12 ^ removed12 k i *
      bind₁ scaledImage12 (coordinateChange ((encodeBlock12 k i p : oldSpace (activeFlag12 k i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom (LT ^ (-offset12 i).toNat)).comp
    (originSubst12.toLinearMap.comp (BlockSpace12 k i).subtype)
  let r := (LinearMap.mulLeft Geom (LT ^ (offset12 i).toNat * valueImage12 ^ removed12 k i)).comp
    ((bind₁ scaledImage12).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((oldSpace (activeFlag12 k i)).subtype.comp (encodeBlock12 k i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents12 k i)).ext
    intro e
    change LT ^ (-offset12 i).toNat *
      originSubst12 (↑(basisRestrictSupport Geom (blockExponents12 k i) e) : SourcePolynomial) =
      LT ^ (offset12 i).toNat * valueImage12 ^ removed12 k i *
        bind₁ scaledImage12 (coordinateChange
          (↑(encodeBlock12 k i (basisRestrictSupport Geom (blockExponents12 k i) e)) : JetPoly))
    rw [encodeBlock12_basis, coe_basisRestrictSupport_apply]
    exact shifted_origin_monomial12 k i e
  exact LinearMap.congr_fun h p

private def scaledWeight12 (j : Fin 4) : ℕ := contactWeight j + gradeWeight j
private theorem weight_scaled12 (e : JetExp) :
    e.weight scaledWeight12 = e.weight contactWeight + e.weight gradeWeight := by
  simp [Finsupp.weight_eq_sum, scaledWeight12, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
private theorem t_power_order12 (n : ℕ) :
    LT ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
  simpa using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
private theorem scaled_image_order12 (j : Fin 4) :
    scaledImage12 j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight12 j) := by
  have hY (k : Fin 3) : jetVar12 k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
  have hE : LE ∈ restrictWeightedOrder (localContactWeight 3) 3 :=
    X_mem_restrictWeightedOrder _ _ le_rfl
  fin_cases j
  · simpa [scaledImage12, scaledWeight12, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order12 1) hE
  · simpa [scaledImage12, scaledWeight12, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order12 1) (hY 0)
  · simpa [scaledImage12, scaledWeight12, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order12 2) (hY 1)
  · simpa [scaledImage12, scaledWeight12, contactWeight, gradeWeight] using
      mul_mem_restrictWeightedOrder (t_power_order12 3) (hY 2)
private theorem value_order12 :
    valueImage12 ∈ restrictWeightedOrder (localContactWeight 3) 1 := by
  have h (j : Fin 4) : scaledImage12 j ∈ restrictWeightedOrder (localContactWeight 3) 1 :=
    restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (scaled_image_order12 j)
  rw [← scaled_shear_zero12]
  simp only [shearImage, ite_true, map_add, map_sub, bind₁_X_right]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)
private theorem order_of_t_power_mul12 {n m : ℕ} {p : Local}
    (h : LT ^ n * p ∈ restrictWeightedOrder (localContactWeight 3) (m + n)) :
    p ∈ restrictWeightedOrder (localContactWeight 3) m := by
  rw [MvPolynomial.X_pow_eq_monomial] at h
  intro e he
  have hh := mem_restrictWeightedOrder.mp h (Finsupp.single (localT 3) n + e) (by
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]
    exact MvPolynomial.mem_support_iff.mp he)
  change m ≤ e.weight (localContactWeight 3)
  simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
  omega

private theorem kernel_le12 (k : ℕ) (i : BlockIndex12) :
    LinearMap.ker ((flagContact (activeFlag12 k i)).comp (encodeBlock12 k i)) ≤
      LinearMap.ker (originBlock12 k i) := by
  intro p hp
  let q : oldSpace (activeFlag12 k i) := encodeBlock12 k i p
  let shear : JetPoly := coordinateChange (q : JetPoly)
  let cut := (activeFlag12 k i).order.toNat
  have hz : weightedTruncation contactWeight cut shear = 0 := LinearMap.mem_ker.mp hp
  have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp hz
  have hgrade : (q : JetPoly).IsWeightedHomogeneous gradeWeight (residualDegree12 k i) := by
    intro e he
    have hd := (q.property (mem_support_iff.mpr he)).1
    change (e.weight gradeWeight : ℤ) = (activeFlag12 k i).degree at hd
    rw [active_degree12] at hd
    omega
  have hshear : shear.IsWeightedHomogeneous gradeWeight (residualDegree12 k i) :=
    hgrade.bind₁ shearImage_grade
  have hscaled : shear ∈ restrictWeightedOrder scaledWeight12 (cut + residualDegree12 k i) := by
    intro e he
    have hg := hshear (mem_support_iff.mp he)
    have hc := mem_restrictWeightedOrder.mp hcontact e he
    change cut + residualDegree12 k i ≤ e.weight scaledWeight12
    rw [weight_scaled12, hg]
    exact Nat.add_le_add_right hc _
  have hprod := mul_mem_restrictWeightedOrder
    (mul_mem_restrictWeightedOrder (t_power_order12 (offset12 i).toNat)
      (by simpa using pow_mem_restrictWeightedOrder value_order12 (removed12 k i)))
    (bind₁_mem_restrictWeightedOrder scaled_image_order12 hscaled)
  have hbound : 8994 + (-offset12 i).toNat ≤
      (offset12 i).toNat + removed12 k i + (cut + residualDegree12 k i) := by
    change 8994 + (-offset12 i).toNat ≤ (offset12 i).toNat + removed12 k i +
      ((8994 - (i.1.val : ℤ) - offset12 i).toNat + residualDegree12 k i)
    simp only [removed12, residualDegree12]
    omega
  have hshift : LT ^ (-offset12 i).toNat * originSubst12 (p : SourcePolynomial) ∈
      restrictWeightedOrder (localContactWeight 3) (8994 + (-offset12 i).toNat) := by
    rw [shifted_origin12]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  change weightedTruncation (localContactWeight 3) 8994 (originSubst12 (p : SourcePolynomial)) = 0
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul12 hshift)

theorem origin_block_rank12 (k : ℕ) (i : BlockIndex12) :
    Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤
      Module.finrank Geom (LinearMap.range (flagContact (activeFlag12 k i))) := by
  let f := (flagContact (activeFlag12 k i)).comp (encodeBlock12 k i)
  have hker := Submodule.finrank_mono (kernel_le12 k i)
  change Module.finrank Geom (LinearMap.ker f) ≤
    Module.finrank Geom (LinearMap.ker (originBlock12 k i)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock12 k i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem taper_active_range_le12 (k : ℕ) (i : BlockIndex12) :
    LinearMap.range (flagContact (activeFlag12 k i)) ≤
      LinearMap.range (flagContact (initialFlag12 k i)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p.1, ?_⟩, rfl⟩
  intro e he
  obtain ⟨hgrade, hlow, hupp, hcap⟩ := p.2 he
  exact ⟨hgrade, hlow, hupp.trans (min_le_left _ _), hcap⟩

def bound12 (k : ℕ) (i : BlockIndex12) (power : Fin 11 → ℕ) : ℕ :=
  let F := initialFlag12 k i
  if F.order ≤ 0 then 0 else
    let active := oldCount (activeFlag12 k i)
    let lower := max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))
    (min active (oldCount F - lower)).toNat

theorem origin_block_rank_bound12 (k : ℕ)
    (h2 : K1_13_2_2.c2) (h3 : K1_13_2_2.c3) (h4 : K1_13_2_2.c4) (h5 : K1_13_2_2.c5)
    (i : BlockIndex12) (power : Fin 11 → ℕ) :
    Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤ bound12 k i power := by
  let F := initialFlag12 k i
  let A := activeFlag12 k i
  have hOrigin := origin_block_rank12 k i
  change Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤
    Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  by_cases ho : F.order ≤ 0
  · have hz := rank_zero_of_order_nonpos A (show A.order ≤ 0 from ho)
    have h := hOrigin.trans (le_of_eq hz)
    have horder : (initialFlag12 k i).order ≤ 0 := ho
    simpa [bound12, horder] using h
  have hActive := (flagContact A).finrank_range_le
  rw [finrank_oldSpace] at hActive
  have hCols := h3 h2
  have hRows := h4 h2
  have hKernel0 := lower_le_kernel F (hCols F) (hRows F)
  have hKernel1 := lower_le_kernel (residualFlag F power)
    (hCols (residualFlag F power)) (hRows (residualFlag F power))
  obtain ⟨f, hf⟩ := h5 F power
  have hInj := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hRank := Submodule.finrank_mono (taper_active_range_le12 k i)
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  have hActiveCols := hCols A
  have hbound :
      (Module.finrank Geom (LinearMap.range (originBlock12 k i)) : ℤ) ≤
      min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))) := by
    apply le_min
    · omega
    · have hMax :
          max 0 (max (kernelLower F) (kernelLower (residualFlag F power))) ≤
            (Module.finrank Geom (LinearMap.ker (flagContact F)) : ℤ) :=
        max_le (Int.natCast_nonneg _) (max_le hKernel0 (by omega))
      omega
  unfold bound12
  change Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤
    (if F.order ≤ 0 then 0 else
      (min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power))))).toNat)
  rw [ite_eq_right ho]
  omega

def Eligible12 (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 12072 ∧ e.weight jetDerivativeWeight ≤ 5179 ∧
    e.weight topWeight ≤ 1726 ∧ e.weight differentiated ≤ cap (e.weight jetDegreeWeight)

def space12 (cap : ℕ → ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom { e | Eligible12 cap e }

private theorem differentiated_eq12 (e : SourceExponent) :
    e.weight differentiated = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated]

private theorem translate_monomial12 {cap : ℕ → ℕ} (hc : Antitone cap)
    (x y : Geom) (e : SourceExponent) (c : Geom) (he : Eligible12 cap e) :
    globalPointTranslation x y (monomial e c) ∈ space12 cap := by
  have preserve {w : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w ≤ n) :
      ∀ a ∈ (globalPointTranslation x y (monomial e c)).support, a.weight w ≤ n :=
    mem_restrictWeightAtMost.mp
      (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
        x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
  intro a ha
  have hgrade := preserve (w := jetDegreeWeight) (le_refl _) a ha
  exact ⟨hgrade.trans he.1, preserve he.2.1 a ha, preserve he.2.2.1 a ha,
    (preserve he.2.2.2 a ha).trans (hc hgrade)⟩

theorem translate12 {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom) (Q : space12 cap) :
    globalPointTranslation x y Q.1 ∈ space12 cap := by
  rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
  exact Submodule.sum_mem _ fun e he => translate_monomial12 hc x y e (Q.1.coeff e) (Q.2 he)

private theorem finrank_of_column_cover12 {ι : Type*} [Fintype ι]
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
    · rw [hzero]; exact Submodule.zero_mem _
    · exact (Finset.le_sup (f := p) (Finset.mem_univ i)) hi
  exact (Submodule.finrank_mono cover).trans
    ((K1_13_2.finrank_finset_sup_le p _).trans (Finset.sum_le_sum fun i _ => hbound i))

theorem rank_le_of_blocks12 {cap : ℕ → ℕ} (hc : Antitone cap) (x y : Geom)
    (budget : BlockIndex12 → ℕ)
    (hbudget : ∀ i, Module.finrank Geom (LinearMap.range (originBlock12 (cap i.1.val) i)) ≤ budget i) :
    Module.finrank Geom (LinearMap.range ((localConstraintAt 8994 x y).domRestrict (space12 cap))) ≤
      ∑ i : BlockIndex12, budget i := by
  let ranges : BlockIndex12 → Submodule Geom Local :=
    fun i => LinearMap.range (originBlock12 (cap i.1.val) i)
  have (i : BlockIndex12) : Module.Finite Geom (ranges i) := by dsimp only [ranges]; infer_instance
  refine finrank_of_column_cover12 { e | Eligible12 cap e }
    (localConstraintAt 8994 0 0) (localConstraintAt 8994 x y) (globalPointTranslation x y)
    (fun Q hQ => translate12 hc x y ⟨Q, hQ⟩)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget ?_ hbudget
  intro e he c
  by_cases hx : e none < 8994
  · have he' : Eligible12 cap e := he
    let grade := e.weight jetDegreeWeight
    let idx := e.weight jetDerivativeWeight
    have hb : grade ≤ 12072 := he'.1
    have hj : idx ≤ 5179 := he'.2.1
    let i : BlockIndex12 := (⟨grade, by omega⟩, ⟨e none + (5179 - idx), by omega⟩)
    have hw := weight_le_add_mul_totalJetDegree 133671 e
    change e.weight (differentialWeight 133671) ≤ e none + 133671 * grade at hw
    have hold : SourceEligible12 e := ⟨hb, hj, he'.2.2.1, by omega⟩
    have hi : e ∈ blockExponents12 (cap i.1.val) i := by
      refine ⟨⟨hold, hx, rfl, ?_⟩, ?_⟩
      · change (e none : ℤ) - idx = ((e none + (5179 - idx) : ℕ) : ℤ) - 5179; omega
      · simpa only [← differentiated_eq12] using he'.2.2.2
    have hm : monomial e c ∈ BlockSpace12 (cap i.1.val) i :=
      (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)
    exact Or.inr ⟨i, ⟨⟨_, hm⟩, rfl⟩⟩
  · exact Or.inl (high_monomial_vanishes_8994 _ _ (Nat.le_of_not_gt hx))

end
end TaperNormalize12

section Pivot12

def key12 (e : E) : ℕ :=
  80497200 * e.a + 53664800 * e.b + 26832401 * e.c + 5180 * e.f

noncomputable def encode12 : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom) ^ (![80497200, 53664800, 26832401, 5180] i : ℕ))

private theorem encode12_mon (e : E) : encode12 (mon e) = Polynomial.X ^ key12 e := by
  simp [mon, encode12, key12, ← pow_mul, ← pow_add]

private theorem degree12_le (xs : List Term) (v : ℕ)
    (h : xs.all (fun t => decide (key12 t.2 ≤ v)) = true) :
    (encode12 (poly xs)).degree ≤ (v : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    rw [poly, map_add, map_zsmul, encode12_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))

private theorem leading12 {e : E} {v : ℕ} (xs : List Term) (h : v < key12 e)
    (ht : xs.all (fun t => decide (key12 t.2 ≤ v)) = true) :
    (encode12 (poly ((1, e) :: xs))).degree = (key12 e : ℕ) := by
  rw [poly, one_zsmul, map_add, encode12_mon, Polynomial.degree_add_eq_left_of_degree_lt,
    Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree12_le xs _ ht).trans_lt (WithBot.coe_lt_coe.mpr h)

private theorem leading12_0 : (encode12 (poly src0)).degree = (key12 ⟨1, 0, 0, 0⟩ : ℕ) := by
  unfold src0; exact leading12 _ (v := key12 ⟨0, 1, 0, 0⟩) (by decide) (by decide)
private theorem leading12_3 : (encode12 (poly src3)).degree = (key12 ⟨1, 1, 0, 0⟩ : ℕ) := by
  unfold src3; exact leading12 _ (v := key12 ⟨1, 0, 1, 0⟩) (by decide) (by decide)
private theorem leading12_6 : (encode12 (poly src6)).degree = (key12 ⟨2, 0, 1, 0⟩ : ℕ) := by
  unfold src6; exact leading12 _ (v := key12 ⟨1, 2, 0, 0⟩) (by decide) (by decide)
private theorem leading12_7 : (encode12 (poly src7)).degree = (key12 ⟨1, 3, 0, 0⟩ : ℕ) := by
  unfold src7; exact leading12 _ (v := key12 ⟨2, 1, 0, 1⟩) (by decide) (by decide)

structure Triple12 where
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq

def Triple12.index (p : Triple12) : ℕ := p.b + 2 * p.c + 3 * p.f
def Triple12.exponent (p : Triple12) : E := ⟨5179 - p.b - p.c - p.f, p.b, p.c, p.f⟩
def Triple12.room (p : Triple12) : ℕ := 5179 - p.index

structure Groups12 where
  fourth : ℕ
  first : ℕ
  second : ℕ

def Groups12.width (g : Groups12) : ℕ := g.fourth + g.first + g.second
def Groups12.gain (g : Groups12) : ℕ := 2 * g.fourth + g.first + g.second

def Triple12.gainAt (p : Triple12) (q : ℕ) : ℕ :=
  min (p.room + q) (min (p.b + p.c - q) (p.b + (1726 - p.f) - 2 * q))

def Triple12.fourthCap (p : Triple12) : ℕ := min (min (p.b / 3) p.room) (1726 - p.f)

def Triple12.floorChoice (p : Triple12) : ℕ :=
  min p.fourthCap (min ((p.b + p.c - p.room) / 2) ((p.b + (1726 - p.f) - p.room) / 3))

def Triple12.fourth (p : Triple12) : ℕ :=
  let u := p.floorChoice
  if u < p.fourthCap ∧ p.gainAt u < p.gainAt (u + 1) then u + 1 else u

theorem fourth12_eq_floor (p : Triple12) : p.fourth = p.floorChoice := by
  unfold Triple12.fourth Triple12.floorChoice
  dsimp
  split
  · rename_i h
    obtain ⟨_, hGain⟩ := h
    simp only [Triple12.gainAt] at hGain
    omega
  · rfl

private theorem fourth12_le (p : Triple12) : p.fourth ≤ p.fourthCap := by
  rw [fourth12_eq_floor]; exact min_le_left _ _

def Triple12.packet (p : Triple12) : Groups12 :=
  let q := p.fourth
  let first := min (p.room - q) (p.b - 3 * q)
  ⟨q, first, min (min p.c (p.room - q - first)) (1726 - p.f - q)⟩

def Triple12.contact (p : Triple12) : ℕ := p.c + 2 * p.f + p.room + p.packet.gain

theorem contact12_eq_gain (p : Triple12) :
    p.contact = p.c + 2 * p.f + p.room + p.gainAt p.floorChoice := by
  have h : p.floorChoice ≤ p.fourthCap := min_le_left _ _
  rw [Triple12.fourthCap] at h
  simp only [Triple12.contact, Triple12.packet, Groups12.gain, fourth12_eq_floor, Triple12.gainAt]
  omega

private theorem packet12_valid (p : Triple12) :
    p.packet.width ≤ p.room ∧ 3 * p.packet.fourth + p.packet.first ≤ p.b ∧
      p.packet.second ≤ p.c ∧ p.packet.second + p.packet.fourth ≤ 1726 - p.f := by
  have h := fourth12_le p
  simp only [Triple12.fourthCap] at h
  simp only [Triple12.packet, Groups12.width]
  omega

private def linear12 (p : Triple12) : ℕ := p.room - p.packet.width
private def remainder12 (p : Triple12) : E :=
  let g := p.packet
  ⟨p.exponent.a - (linear12 p + g.fourth + g.first + 2 * g.second),
    p.b - (3 * g.fourth + g.first), p.c - g.second, p.f⟩

noncomputable def polynomial12 (p : Triple12) : Form :=
  mon (remainder12 p) * poly src0 ^ linear12 p *
    poly src3 ^ p.packet.first * poly src6 ^ p.packet.second *
    poly src7 ^ p.packet.fourth

private theorem bot_nsmul12 (n k : ℕ) :
    k • (n : WithBot ℕ) = ((k * n : ℕ) : WithBot ℕ) := by
  have hn : k • n = k * n := rfl
  exact (WithBot.coe_nsmul n k).symm.trans (congrArg WithBot.some hn)

private theorem bot_add12 (n k : ℕ) :
    (n : WithBot ℕ) + (k : WithBot ℕ) = ((n + k : ℕ) : WithBot ℕ) := rfl

private theorem row_bounds12 (p : Triple12) (h : p.index ≤ 5179) (hf : p.f ≤ 1726) :
    polynomial12 p ∈ bandSpace 5179 (p.index : ℤ) 5179 1726 ∧
      backShift (polynomial12 p) ∈ restrictWeightedOrder targetOrder p.contact := by
  obtain ⟨hu, hb, hc, ht⟩ := packet12_valid p
  have hs := ((((sound_monomial (remainder12 p)).mul (spec0.pow (linear12 p))).mul
    (spec3.pow p.packet.first)).mul (spec6.pow p.packet.second)).mul
    (spec7.pow p.packet.fourth)
  have hp : linear12 p + p.packet.width = p.room := by unfold linear12; omega
  have hTotal : p.exponent.a + p.b + p.c + p.f = 5179 := by
    simp only [Triple12.exponent, Triple12.index] at *; omega
  have ha : linear12 p + p.packet.fourth + p.packet.first + 2 * p.packet.second ≤ p.exponent.a := by
    simp only [Groups12.width, Triple12.exponent, Triple12.room, Triple12.index] at *; omega
  have helpDegree : (remainder12 p).deg + linear12 p + p.packet.first * 2 + p.packet.second * 3 +
      p.packet.fourth * 4 = 5179 := by simp only [remainder12, E.deg]; omega
  have helpIndex : (remainder12 p).index + p.packet.first + 2 * p.packet.second +
      3 * p.packet.fourth = p.index := by simp only [remainder12, E.index, Triple12.index]; omega
  have helpTop : p.f + p.packet.second + p.packet.fourth ≤ 1726 := by
    simp only [Groups12.width, Triple12.room, Triple12.index] at *; omega
  have helpUpper : (remainder12 p).index + linear12 p + 2 * p.packet.first + 3 * p.packet.second +
      4 * p.packet.fourth = 5179 := by simp only [Groups12.width, Triple12.room] at hp; omega
  have helpOrder : (remainder12 p).c + 2 * (remainder12 p).f + linear12 p +
      p.packet.first * 2 + p.packet.second * 3 + p.packet.fourth * 3 = p.contact := by
    simp only [remainder12, Triple12.contact, Groups12.gain]
    unfold Groups12.width at hp; omega
  have hd := hs.band
  simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
    AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
    AnchorPivot82180.data6, AnchorPivot82180.data7] at hd
  have he (f : Fin 4 →₀ ℕ) (hf : f ∈ (polynomial12 p).support) :=
    (mem_restrictSupport_iff Geom).mp hd hf
  refine ⟨(mem_restrictSupport_iff Geom).mpr ?_, ?_⟩
  · intro e helem
    obtain ⟨h0, h1, h2, h3⟩ := he e helem
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Nat.mul_comm] using (h0.trans (by omega))
    · omega
    · have := helpUpper; omega
    · exact h3.trans (by simpa [remainder12, Nat.mul_comm] using helpTop)
  · have hContact := hs.contact
    simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
      AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
      AnchorPivot82180.data6, AnchorPivot82180.data7] at hContact
    exact restrictWeightedOrder_anti _ (by omega) hContact

private theorem degree_products12 (A B C D E : Polynomial Geom) (k l m n a b c d e : ℕ)
    (hA : A.degree = (a : WithBot ℕ)) (hB : B.degree = (b : WithBot ℕ))
    (hC : C.degree = (c : WithBot ℕ)) (hD : D.degree = (d : WithBot ℕ))
    (hE : E.degree = (e : WithBot ℕ)) :
    (A * B ^ k * C ^ l * D ^ m * E ^ n).degree =
      ((a + k * b + l * c + m * d + n * e : ℕ) : WithBot ℕ) := by
  simp only [Polynomial.degree_mul, Polynomial.degree_pow, hA, hB, hC, hD, hE,
    bot_nsmul12, bot_add12]

private theorem row_key12 (p : Triple12) (h : p.index ≤ 5179) :
    key12 (remainder12 p) + linear12 p * key12 ⟨1, 0, 0, 0⟩ +
      p.packet.first * key12 ⟨1, 1, 0, 0⟩ + p.packet.second * key12 ⟨2, 0, 1, 0⟩ +
      p.packet.fourth * key12 ⟨1, 3, 0, 0⟩ = key12 p.exponent := by
  obtain ⟨hu, hb, hc, _⟩ := packet12_valid p
  have hp : linear12 p + p.packet.width = p.room := by unfold linear12; omega
  have ha : linear12 p + p.packet.fourth + p.packet.first + 2 * p.packet.second ≤ p.exponent.a := by
    simp only [Groups12.width, Triple12.exponent, Triple12.room, Triple12.index] at *; omega
  have hA : (remainder12 p).a + (linear12 p + p.packet.fourth + p.packet.first + 2 * p.packet.second) =
      p.exponent.a := Nat.sub_add_cancel ha
  have hB : (remainder12 p).b + (3 * p.packet.fourth + p.packet.first) =
      p.exponent.b := Nat.sub_add_cancel hb
  have hC : (remainder12 p).c + p.packet.second = p.exponent.c := Nat.sub_add_cancel hc
  have hF : p.exponent.f = (remainder12 p).f := rfl
  unfold key12
  rw [← hA, ← hB, ← hC, hF]
  ring

private theorem deg_remainder12 (p : Triple12) :
    (encode12 (mon (remainder12 p))).degree = (key12 (remainder12 p) : WithBot ℕ) := by
  rw [encode12_mon, Polynomial.degree_X_pow]

private theorem row_degree12 (p : Triple12) (h : p.index ≤ 5179) :
    (encode12 (polynomial12 p)).degree = (key12 p.exponent : ℕ) := by
  rw [polynomial12, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  exact (degree_products12 _ _ _ _ _ (linear12 p) p.packet.first p.packet.second p.packet.fourth
    _ _ _ _ _ (deg_remainder12 p) leading12_0 leading12_3 leading12_6 leading12_7).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (row_key12 p h))

theorem row_sound12 (p : Triple12) (h : p.index ≤ 5179) (hf : p.f ≤ 1726) :
    polynomial12 p ∈ bandSpace 5179 (p.index : ℤ) 5179 1726 ∧
      backShift (polynomial12 p) ∈ restrictWeightedOrder targetOrder p.contact ∧
      (encode12 (polynomial12 p)).degree = (key12 p.exponent : ℕ) :=
  ⟨(row_bounds12 p h hf).1, (row_bounds12 p h hf).2, row_degree12 p h⟩

theorem key12_injective (p q : Triple12) (hp : p.index ≤ 5179) (hq : q.index ≤ 5179)
    (h : key12 p.exponent = key12 q.exponent) : p = q := by
  have hform (r : Triple12) (hr : r.index ≤ 5179) :
      key12 r.exponent = 26832400 * (15537 - r.index) + 5180 * r.f + r.c := by
    simp only [key12, Triple12.exponent, Triple12.index] at *; omega
  rw [hform p hp, hform q hq] at h
  have hi : p.index = q.index := by unfold Triple12.index at *; omega
  rw [hi] at h
  have hcf : p.c = q.c ∧ p.f = q.f := by unfold Triple12.index at *; omega
  rcases p with ⟨pb, pc, pf⟩
  rcases q with ⟨qb, qc, qf⟩
  simp only [Triple12.index] at hi
  simp only at hcf
  obtain ⟨rfl, rfl⟩ := hcf
  congr; omega

private def ofExp12 (e : JetExp) : Triple12 := ⟨e 1, e 2, e 3⟩

private theorem old_jet_index12 (e : JetExp) :
    e.weight oldWeight = (ofExp12 e).index := by
  simp [oldWeight, ofExp12, Triple12.index, Finsupp.weight_eq_sum, Fin.sum_univ_four,
    smul_eq_mul, mul_comm]

private theorem old_jet_degree12 (e : JetExp) :
    e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := by
  simp [gradeWeight, Finsupp.weight_eq_sum, Fin.sum_univ_four]

private theorem source_data12 {k : ℕ} {i : BlockIndex12} (hs : residualDegree12 k i = 5179)
    {e : JetExp} (he : e ∈ oldColumns (initialFlag12 k i)) :
    (ofExp12 e).index ≤ 5179 ∧ -(offset12 i) ≤ ((ofExp12 e).index : ℤ) ∧
      (e 0 + e 1 + e 2 + e 3 = 5179) ∧ (ofExp12 e).f ≤ 1726 := by
  obtain ⟨hgrade, hlo, hhi, hcap⟩ := mem_oldColumns.mp he
  rw [old_jet_index12] at hlo hhi
  rw [old_jet_degree12] at hgrade
  have hg : (initialFlag12 k i).degree = 5179 := by
    change (residualDegree12 k i : ℤ) = 5179; exact_mod_cast hs
  change ((ofExp12 e).index : ℤ) ≤ 5179 at hhi
  rw [hg] at hgrade
  push_cast at hgrade
  exact ⟨by omega, hlo, by omega, by
    change (e 3 : ℤ) ≤ 1726 at hcap
    change e 3 ≤ 1726
    exact_mod_cast hcap⟩

private theorem triple12_injOn {k : ℕ} {i : BlockIndex12} (hs : residualDegree12 k i = 5179) :
    Set.InjOn ofExp12 (↑(oldColumns (initialFlag12 k i)) : Set JetExp) := by
  intro e he f hf h
  have h1 := congrArg Triple12.b h
  have h2 := congrArg Triple12.c h
  have h3 := congrArg Triple12.f h
  simp only [ofExp12] at h1 h2 h3
  have hd : e 0 + e 1 + e 2 + e 3 = 5179 := (source_data12 hs he).2.2.1
  have hdf : f 0 + f 1 + f 2 + f 3 = 5179 := (source_data12 hs hf).2.2.1
  ext j
  fin_cases j
  · change e 0 = f 0; omega
  · exact h1
  · exact h2
  · exact h3

private def good12 (k : ℕ) (i : BlockIndex12) (e : JetExp) : Prop :=
  (initialFlag12 k i).order.toNat ≤ (ofExp12 e).contact

private instance (k : ℕ) (i : BlockIndex12) (e : JetExp) : Decidable (good12 k i e) := by
  unfold good12; infer_instance

private theorem good_kernel12 {k : ℕ} {i : BlockIndex12} (hs : residualDegree12 k i = 5179)
    (e : ↑((oldColumns (initialFlag12 k i)).filter (good12 k i))) :
    ∃ w : LinearMap.ker (flagContact (initialFlag12 k i)),
      (encode12 (w.val : Form)).degree = (key12 (ofExp12 e).exponent : ℕ) := by
  obtain ⟨he, hg⟩ := Finset.mem_filter.mp e.property
  let p := ofExp12 e
  obtain ⟨hi, hl, _, hf⟩ := source_data12 hs he
  obtain ⟨hBand, hContact, hKey⟩ := row_sound12 p hi hf
  have hOld : polynomial12 p ∈ oldSpace (initialFlag12 k i) := by
    intro e he
    have h := (mem_restrictSupport_iff Geom).mp hBand he
    change K1_13_1_1.BandExponent 5179 p.index 5179 1726 e at h
    obtain ⟨hd, hlow, hupp, ht⟩ := h
    refine ⟨?_, hl.trans hlow, hupp, ?_⟩
    · have hweight : gradeWeight = (fun _ : Fin 4 => (1 : ℕ)) := rfl
      have hg' : (initialFlag12 k i).degree = 5179 := by
        change (residualDegree12 k i : ℤ) = 5179; exact_mod_cast hs
      rw [hweight, ← Finsupp.degree_eq_weight_one, hg']
      exact_mod_cast hd
    · change (e 3 : ℤ) ≤ 1726; exact_mod_cast ht
  let q : oldSpace (initialFlag12 k i) := ⟨polynomial12 p, hOld⟩
  have hz : q ∈ LinearMap.ker (flagContact (initialFlag12 k i)) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ hg hContact
  exact ⟨⟨q, hz⟩, hKey⟩

private theorem rank_le_bad12 {k : ℕ} (i : BlockIndex12) (hs : residualDegree12 k i = 5179) :
    Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤
      ((oldColumns (initialFlag12 k i)).filter (fun e => ¬ good12 k i e)).card := by
  classical
  let S := (oldColumns (initialFlag12 k i)).filter (good12 k i)
  let w : S → LinearMap.ker (flagContact (initialFlag12 k i)) :=
    fun e => Classical.choose (good_kernel12 hs e)
  let L : LinearMap.ker (flagContact (initialFlag12 k i)) →ₗ[Geom] Polynomial Geom :=
    encode12.toLinearMap.comp ((oldSpace (initialFlag12 k i)).subtype.comp (LinearMap.ker _).subtype)
  have keyInj : Function.Injective (fun e : S => key12 (ofExp12 e).exponent) := by
    intro p q hkey
    have hp := (Finset.mem_filter.mp p.property).1
    have hq := (Finset.mem_filter.mp q.property).1
    exact Subtype.ext (triple12_injOn hs hp hq
      (key12_injective _ _ (source_data12 hs hp).1 (source_data12 hs hq).1 hkey))
  have hind := independent L w (fun e => key12 (ofExp12 e).exponent) keyInj
    (fun e => Classical.choose_spec (good_kernel12 hs e))
  have hdim := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at hdim
  have hnull := (flagContact (initialFlag12 k i)).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hnull
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := oldColumns (initialFlag12 k i)) (good12 k i)
  have hbound := (origin_block_rank12 k i).trans (Submodule.finrank_mono (taper_active_range_le12 k i))
  change S.card ≤ _ at hdim
  change S.card + _ = _ at hpartition
  omega

abbrev Column12 := Fin 1727 × Fin 2590 × Fin 5180

def columnPoint12 (q : Column12) : Triple12 := ⟨q.2.2.val, q.2.1.val, q.1.val⟩

private def slot12 (p : Triple12) (h : p.index ≤ 5179) (hf : p.f ≤ 1726) : Column12 :=
  ⟨⟨p.f, by omega⟩,
    ⟨p.c, by unfold Triple12.index at h; omega⟩,
    ⟨p.b, by unfold Triple12.index at h; omega⟩⟩

private theorem slot12_inv (p : Triple12) (h : p.index ≤ 5179) (hf : p.f ≤ 1726) :
    columnPoint12 (slot12 p h hf) = p := by cases p; rfl

def pays12 (k : ℕ) (i : BlockIndex12) (q : Column12) : Prop :=
  let p := columnPoint12 q
  p.index ≤ 5179 ∧ -offset12 i ≤ (p.index : ℤ) ∧ p.contact < (initialFlag12 k i).order.toNat

instance (k : ℕ) (i : BlockIndex12) (q : Column12) : Decidable (pays12 k i q) := by
  unfold pays12; infer_instance

def charge12 (k : ℕ) (i : BlockIndex12) (q : Column12) : ℕ :=
  if pays12 k i q then 1 else 0

set_option backward.isDefEq.respectTransparency false in
theorem block_le_charge12 {k : ℕ} (i : BlockIndex12) (hs : residualDegree12 k i = 5179) :
    Module.finrank Geom (LinearMap.range (originBlock12 k i)) ≤ ∑ q, charge12 k i q := by
  classical
  let f : JetExp → Column12 := fun e =>
    if hp : (ofExp12 e).index ≤ 5179 ∧ (ofExp12 e).f ≤ 1726 then slot12 (ofExp12 e) hp.1 hp.2 else default
  let S : Finset JetExp := (oldColumns (initialFlag12 k i)).filter (fun e => ¬ good12 k i e)
  let T : Finset Column12 := Finset.univ.filter (pays12 k i)
  have hT : (∑ q, charge12 k i q) = T.card := by
    unfold charge12 T
    rw [Finset.sum_boole]
    rfl
  rw [hT]
  refine (rank_le_bad12 i hs).trans (Finset.card_le_card_of_injOn (s := S) (t := T) f ?_ ?_)
  · intro e he
    have helem : e ∈ (oldColumns (initialFlag12 k i)).filter (fun e => ¬ good12 k i e) := he
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp helem
    obtain ⟨hi, hl, _, hf⟩ := source_data12 hs hm
    unfold f
    rw [dite_eq_left (show (ofExp12 e).index ≤ 5179 ∧ (ofExp12 e).f ≤ 1726 from ⟨hi, hf⟩)]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold pays12
    rw [slot12_inv]
    exact ⟨hi, hl, lt_of_not_ge hbad⟩
  · intro e he q hq h
    have hem := (Finset.mem_filter.mp
      (show e ∈ (oldColumns (initialFlag12 k i)).filter (fun e => ¬ good12 k i e) from he)).1
    have hqm := (Finset.mem_filter.mp
      (show q ∈ (oldColumns (initialFlag12 k i)).filter (fun e => ¬ good12 k i e) from hq)).1
    have hei : (ofExp12 e).index ≤ 5179 ∧ (ofExp12 e).f ≤ 1726 :=
      ⟨(source_data12 hs hem).1, (source_data12 hs hem).2.2.2⟩
    have hqi : (ofExp12 q).index ≤ 5179 ∧ (ofExp12 q).f ≤ 1726 :=
      ⟨(source_data12 hs hqm).1, (source_data12 hs hqm).2.2.2⟩
    simp only [f, dite_eq_left hei, dite_eq_left hqi] at h
    have heq := congrArg columnPoint12 h
    rw [slot12_inv, slot12_inv] at heq
    exact triple12_injOn hs hem hqm heq

end Pivot12

section RankBudget12

def valuePower12 (q a : ℕ) : ℕ :=
  let d := min q (cap12 q)
  if 10542 ≤ q then min d (8994 + d - (q + 4 * a)) else 0

def power12 (i : BlockIndex12) : Fin 11 → ℕ :=
  (⟨valuePower12 i.1.val i.2.val, 0, 0⟩ : Powers).expand

def debit12 (i : BlockIndex12) : ℕ :=
  let k := cap12 i.1.val
  let old := bound12 k i (power12 i)
  if residualDegree12 k i = 5179 then
    min old (∑ q, charge12 k i q)
  else old

theorem block_rank12 (i : BlockIndex12) :
    Module.finrank Geom (LinearMap.range (originBlock12 (cap12 i.1.val) i)) ≤ debit12 i := by
  have h := origin_block_rank_bound12 (cap12 i.1.val) K1_13_2_2_2.proof
    K1_13_2_2_3.proof K1_13_2_2_4.proof K1_13_2_2_5.proof i (power12 i)
  unfold debit12
  dsimp
  split
  · rename_i hh
    exact le_min h (block_le_charge12 i hh)
  · exact h

theorem local_rank12 (x y : Geom) :
    Module.finrank Geom (LinearMap.range
      ((localConstraintAt 8994 x y).domRestrict (space12 cap12))) ≤ ∑ i : BlockIndex12, debit12 i :=
  rank_le_of_blocks12 cap12_antitone x y debit12 block_rank12

def plateau12 (i : BlockIndex12) : Prop := 5179 ≤ i.1.val ∧ i.1.val < 10542

instance (i : BlockIndex12) : Decidable (plateau12 i) := by
  unfold plateau12; infer_instance

def triangle12 (z : Column12) : ℤ :=
  let p := columnPoint12 z
  if p.index ≤ 5179 then
    twiceTri (8994 + (p.index : ℤ) - (p.contact : ℤ) - 5179) -
      twiceTri (8994 + (p.index : ℤ) - (p.contact : ℤ) - 10542)
  else 0

def plateauRows12 (z : Column12) : Finset BlockIndex12 :=
  Finset.univ.filter fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z

set_option backward.isDefEq.respectTransparency false in
private theorem plateauRows12_card_le_on (rows : Finset BlockIndex12) (z : Column12) :
    2 * ((rows.filter (fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z)).card : ℤ)
      ≤ triangle12 z := by
  let p := columnPoint12 z
  by_cases hp : p.index ≤ 5179
  · let T := ((Finset.Ico (0 : ℤ) (8994 + p.index)).product (Finset.Ico (5179 : ℤ) 10542)).filter
        fun x => (p.contact : ℤ) ≤ x.1 - x.2 ∧ x.1 - x.2 < 16000
    let encodeRow (i : BlockIndex12) : ℤ × ℤ := (14172 - i.2.val, i.1.val)
    have ht : (rows.filter (fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn encodeRow ?_ ?_
      · intro i hi
        have hi₂ := i.2.isLt
        change i ∈ rows.filter (fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z) at hi
        have hm := ((Finset.mem_filter (s := rows)
          (p := fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z)).mp hi).2
        change (5179 ≤ i.1.val ∧ i.1.val < 10542) ∧
          p.index ≤ 5179 ∧ -((i.2.val : ℤ) - 5179) ≤ (p.index : ℤ) ∧
            p.contact < (8994 - (i.1.val : ℤ) - ((i.2.val : ℤ) - 5179)).toNat at hm
        obtain ⟨⟨hq0, hq1⟩, _, hl, hc⟩ := hm
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [encodeRow]; omega, by dsimp [encodeRow]; omega⟩,
          Finset.mem_Ico.mpr ⟨by dsimp [encodeRow]; omega, by dsimp [encodeRow]; omega⟩⟩, ?_, ?_⟩
        · change (p.contact : ℤ) ≤ 14172 - (i.2.val : ℤ) - (i.1.val : ℤ); omega
        · change (14172 - (i.2.val : ℤ) - (i.1.val : ℤ)) < 16000; omega
      · intro i _ j _ hh
        have hi := congrArg Prod.snd hh
        have hj := congrArg Prod.fst hh
        change (i.1.val : ℤ) = j.1.val at hi
        change (14172 : ℤ) - (i.2.val : ℤ) = 14172 - (j.2.val : ℤ) at hj
        apply Prod.ext <;> apply Fin.ext <;> omega
    apply le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr ht) (by decide : (0 : ℤ) ≤ 2))
    apply le_of_eq
    have hcontact : p.contact ≤ 16000 := by
      rw [contact12_eq_gain]
      have hs := min_le_left (p.room + p.floorChoice)
        (min (p.b + p.c - p.floorChoice) (p.b + (1726 - p.f) - 2 * p.floorChoice))
      change p.gainAt p.floorChoice ≤ p.room + p.floorChoice at hs
      have hb : p.floorChoice ≤ p.room := by unfold Triple12.floorChoice Triple12.fourthCap; omega
      have hb' : p.floorChoice ≤ p.b / 3 := by unfold Triple12.floorChoice Triple12.fourthCap; omega
      unfold Triple12.index Triple12.room at *; omega
    have he : 2 * (T.card : ℤ) = fee2 0 (8994 + p.index) 5179 10542 p.contact 16000 :=
      band_card _ _ _ _ _ _ (by omega) (by decide) (by omega)
    rw [he]
    unfold fee2 cutFee triangle12
    change (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) -
      (twiceTri _ - twiceTri _ - (twiceTri _ - twiceTri _)) = _
    simp only [show (columnPoint12 z).index ≤ 5179 from hp, ite_true]
    have hz (n : ℤ) (hn : n ≤ 0) : twiceTri n = 0 := by simp [twiceTri, max_eq_left hn]
    rw [hz (0 - ↑p.contact - 5179) (by omega), hz (0 - ↑p.contact - 10542) (by omega),
      hz (8994 + ↑p.index - 16000 - 5179) (by omega),
      hz (0 - 16000 - 5179) (by decide),
      hz (8994 + ↑p.index - 16000 - 10542) (by omega),
      hz (0 - 16000 - 10542) (by decide)]
    simp [p]
  · have hz : (rows.filter (fun i => plateau12 i ∧ pays12 (cap12 i.1.val) i z)) = ∅ := by
      ext i; simp [pays12, p, hp]
    simp [hz, triangle12, p, hp]

theorem plateau_total12 :
    2 * (↑(∑ i : BlockIndex12, if plateau12 i then ∑ z, charge12 (cap12 i.1.val) i z else 0) : ℤ) ≤
      ∑ z : Column12, triangle12 z := by
  let f : BlockIndex12 → Column12 → ℤ := fun i z =>
    if plateau12 i ∧ pays12 (cap12 i.1.val) i z then 1 else 0
  have hwrite (i : BlockIndex12) :
      ((if plateau12 i then ∑ z, charge12 (cap12 i.1.val) i z else 0 : ℕ) : ℤ) =
        ∑ z, f i z := by
    by_cases hp : plateau12 i
    · simp only [hp, ite_true, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hq : pays12 (cap12 i.1.val) i z <;> simp [f, charge12, hp, hq]
    · simp [f, hp]
  push_cast only [Nat.cast_sum]
  simp_rw [hwrite]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have he : (∑ i : BlockIndex12, f i z) = ((plateauRows12 z).card : ℤ) :=
    (Finset.natCast_card_filter (fun i : BlockIndex12 => plateau12 i ∧ pays12 (cap12 i.1.val) i z) Finset.univ).symm
  rw [he]
  exact plateauRows12_card_le_on Finset.univ z

open Wide50EulerPrimary (oldCountI kernelLowerI oldCount_eq kernelLower_eq)

def rowFlag12 (q a : ℕ) : Flag :=
  ⟨(min q (cap12 q) : ℕ), -((a : ℤ) - 5179), 5179, 1726, 8994 - (q : ℤ) - ((a : ℤ) - 5179)⟩

def activeRowFlag12 (q a : ℕ) : Flag :=
  { rowFlag12 q a with upper := min 5179 (8993 - ((a : ℤ) - 5179)) }

def remainderCell12 (q a : ℕ) : ℕ :=
  let F := rowFlag12 q a
  if F.order ≤ 0 then 0 else
    let C := oldCountI (activeRowFlag12 q a)
    let K := max 0 (max (kernelLowerI F)
      (kernelLowerI { F with degree := F.degree - valuePower12 q a }))
    (min C (oldCountI F - K)).toNat

private theorem stripValue12 (F : Flag) (a : ℕ) :
    residualFlag F (Powers.expand ⟨a, 0, 0⟩) = { F with degree := F.degree - (a : ℤ) } := by
  simp [residualFlag, factorFlag, Powers.expand, Fin.sum_univ_succ]

theorem remainderCell12_eq (i : BlockIndex12) :
    remainderCell12 i.1.val i.2.val = bound12 (cap12 i.1.val) i (power12 i) := by
  let F := initialFlag12 (cap12 i.1.val) i
  have hpow : power12 i = Powers.expand ⟨valuePower12 i.1.val i.2.val, 0, 0⟩ := rfl
  have hstrip := stripValue12 F (valuePower12 i.1.val i.2.val)
  unfold remainderCell12 bound12
  simp only [oldCount_eq, kernelLower_eq, hpow]
  change (if F.order ≤ 0 then 0 else
      (min (oldCountI (activeFlag12 (cap12 i.1.val) i))
        (oldCountI F - max 0 (max (kernelLowerI F)
          (kernelLowerI { F with degree := F.degree - valuePower12 i.1.val i.2.val })))).toNat) =
    (if F.order ≤ 0 then 0 else
      (min (oldCountI (activeFlag12 (cap12 i.1.val) i))
        (oldCountI F - max 0 (max (kernelLowerI F)
          (kernelLowerI (residualFlag F (Powers.expand ⟨valuePower12 i.1.val i.2.val, 0, 0⟩)))))).toNat)
  rw [hstrip]

def remainderRow12 (q : ℕ) : ℕ :=
  if 5179 ≤ q ∧ q < 10542 then 0 else
    TaperBudget.sumRange (remainderCell12 q) (14173 - q)

theorem remainderRow12_eq (q : Fin 12073) :
    remainderRow12 q.val = ∑ a : Fin 14173,
      if plateau12 (q, a) then 0 else bound12 (cap12 q.val) (q, a) (power12 (q, a)) := by
  unfold remainderRow12
  by_cases hq : 5179 ≤ q.val ∧ q.val < 10542
  · simp [hq, plateau12]
  · rw [ite_eq_right hq]
    let m := 14173 - q.val
    have hm : m ≤ 14173 := Nat.sub_le _ _
    have hz (a : ℕ) (ha : m ≤ a) : remainderCell12 q.val a = 0 := by
      unfold remainderCell12 rowFlag12
      dsimp only
      simp [show (8994 : ℤ) - q.val - ((a : ℤ) - 5179) ≤ 0 by dsimp [m] at ha; omega]
    calc
      TaperBudget.sumRange (remainderCell12 q.val) m =
          TaperBudget.sumRange (remainderCell12 q.val) 14173 := by
        simp only [TaperBudget.sumRange_eq]
        symm
        calc
          _ = ∑ a ∈ Finset.range (m + (14173 - m)), remainderCell12 q.val a := by
            rw [show m + (14173 - m) = 14173 by omega]
          _ = _ := by
            rw [Finset.sum_range_add]
            have he : (∑ a ∈ Finset.range (14173 - m), remainderCell12 q.val (m + a)) = 0 :=
              Finset.sum_eq_zero fun a _ => hz _ (Nat.le_add_right _ _)
            rw [he, add_zero]
      _ = ∑ a : Fin 14173, remainderCell12 q.val a.val := TaperBudget.sumRange_fin _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        have hn : ¬ plateau12 (q, a) := hq
        rw [ite_eq_right hn]
        exact remainderCell12_eq (q, a)

theorem remainder_total12 :
    (∑ i : BlockIndex12, if plateau12 i then 0 else bound12 (cap12 i.1.val) i (power12 i)) =
      TaperBudget.sumRange remainderRow12 12073 := by
  rw [TaperBudget.sumRange_fin, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  exact (remainderRow12_eq q).symm

private theorem choose_debit12 (atFull inPlateau : Prop) [Decidable atFull] [Decidable inPlateau]
    (r p : ℕ) (h : inPlateau → atFull) :
    (if atFull then min r p else r) ≤
      (if inPlateau then p else 0) + (if inPlateau then 0 else r) := by
  by_cases hp : inPlateau
  · simpa only [ite_eq_left hp, ite_eq_left (h hp), Nat.add_zero] using min_le_right r p
  · by_cases hq : atFull
    · simpa only [ite_eq_right hp, ite_eq_left hq, Nat.zero_add] using min_le_left r p
    · simp only [ite_eq_right hp, ite_eq_right hq, Nat.zero_add, le_refl]

private theorem debit12_le_split (i : BlockIndex12) :
    debit12 i ≤
      (if plateau12 i then ∑ z, charge12 (cap12 i.1.val) i z else 0) +
      (if plateau12 i then 0 else bound12 (cap12 i.1.val) i (power12 i)) := by
  have hk : plateau12 i → residualDegree12 (cap12 i.1.val) i = 5179 := by
    intro hi
    have h : 5179 ≤ i.1.val ∧ i.1.val < 10542 := hi
    simp only [residualDegree12, cap12, ite_eq_left h.2, Nat.min_eq_right h.1]
  exact choose_debit12 (residualDegree12 (cap12 i.1.val) i = 5179) (plateau12 i)
    (bound12 (cap12 i.1.val) i (power12 i))
    (∑ z, charge12 (cap12 i.1.val) i z) hk

private theorem sum_debit12_le_split (rows : Finset BlockIndex12) :
    (∑ i ∈ rows, debit12 i) ≤
      (∑ i ∈ rows, if plateau12 i then ∑ z, charge12 (cap12 i.1.val) i z else 0) +
      (∑ i ∈ rows, if plateau12 i then 0 else bound12 (cap12 i.1.val) i (power12 i)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => debit12_le_split i

private theorem close_budget12 (a b d : ℕ) (hx : d ≤ a + b)
    (ha : 2 * (a : ℤ) ≤ 69102609688598290) (hb : b ≤ 58446554816944746) :
    d ≤ 92997859661243891 := by omega

theorem rank_budget_of_certificates12
    (hp : (∑ z : Column12, triangle12 z) ≤ 69102609688598290)
    (hr : TaperBudget.sumRange remainderRow12 12073 ≤ 58446554816944746) :
    (∑ i : BlockIndex12, debit12 i) ≤ 92997859661243891 :=
  close_budget12 _ _ _ (sum_debit12_le_split Finset.univ)
    (plateau_total12.trans hp) (remainder_total12.trans_le hr)

end RankBudget12

section Columns12

noncomputable section

open Finset

def gradeCap12 (q : ℕ) : ℕ := min q (cap12 q)

private theorem memBand12 {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc

def EligibleAD12 (A D : ℕ) (e : SourceExponent) : Prop :=
  Eligible12 cap12 e ∧ e.weight (differentialWeight D) ≤ 8994 * A - 1

def exponents12 (A D : ℕ) : Set SourceExponent := { e | EligibleAD12 A D e }

theorem finite_exponents12 (A D : ℕ) (hD : 3 < D) : (exponents12 A D).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) D) ?_
    (8994 * A - 1)).subset (fun e he => he.2)
  intro v
  cases v with
  | none => change 1 ≠ (0 : ℕ); decide
  | some j => exact (differentialWeight_some_pos_of_order_lt_degree hD j).ne'

def columns12 (A D : ℕ) (hD : 3 < D) : Finset SourceExponent :=
  (finite_exponents12 A D hD).toFinset

def Source12 (A D : ℕ) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (exponents12 A D)

instance (A D : ℕ) [Fact (3 < D)] : Module.Finite Geom (Source12 A D) :=
  restrictSupport_finite (finite_exponents12 A D Fact.out)

theorem finrank_source12 (A D : ℕ) (hD : 3 < D) :
    Module.finrank Geom (Source12 A D) = (columns12 A D hD).card := by
  have h : (↑(columns12 A D hD) : Set SourceExponent) = exponents12 A D :=
    Set.Finite.coe_toFinset (finite_exponents12 A D hD)
  rw [Source12, ← h]
  exact MvPolynomial.finrank_restrictSupport_finset (K := Geom) (columns12 A D hD)

abbrev vectors12 := Σ _ : ℕ, Σ _ : JetExp, ℕ

def width12 (A D q : ℕ) (m : JetExp) : ℕ :=
  8994 * A + m.weight oldWeight - D * q

def tuples12 (A D : ℕ) : Finset vectors12 :=
  (range 12073).sigma fun q =>
    (cappedColumns (gradeCap12 q) 5179 1726).sigma fun m => range (width12 A D q m)

private def jetOf12 (e : SourceExponent) : JetExp := e.some
private def jetCount12 (e : SourceExponent) : ℕ := e.weight jetDegreeWeight
private def fill12 (q : ℕ) (m : JetExp) : JetExp := m + Finsupp.single 0 (q - gradeCap12 q)
private def trim12 (q : ℕ) (m : JetExp) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![m 0 - (q - gradeCap12 q), m 1, m 2, m 3]
private def encodeV12 (u : vectors12) : SourceExponent := (fill12 u.1 u.2.1).optionElim u.2.2
private def decodeV12 (e : SourceExponent) : vectors12 :=
  ⟨jetCount12 e, trim12 (jetCount12 e) (jetOf12 e), e none⟩

private theorem weight_add12 (D : ℕ) (hD : 3 < D) (e : SourceExponent) :
    e.weight (differentialWeight D) + e.weight jetDerivativeWeight =
      e none + D * (e.weight jetDegreeWeight) := by
  rw [ExpandedColumns6970.sumIndex, ExpandedColumns6970.sumCount]
  have hs (j a : ℕ) (hj : j ≤ D) : (D - j) * a + j * a = D * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, differentialWeight, smul_eq_mul, Nat.mul_one]
  rw [Fin.sum_univ_four]
  change e none + (e (some 0) * D + e (some 1) * (D - 1) + e (some 2) * (D - 2) +
    e (some 3) * (D - 3)) + (e (some 1) + 2 * e (some 2) + 3 * e (some 3)) =
      e none + D * (e (some 0) + e (some 1) + e (some 2) + e (some 3))
  rw [Nat.mul_comm (e (some 0)) D, Nat.mul_comm (e (some 1)) (D - 1),
    Nat.mul_comm (e (some 2)) (D - 2), Nat.mul_comm (e (some 3)) (D - 3)]
  simp only [Nat.mul_add]
  have h₁ := hs 1 (e (some 1)) (by omega)
  have h₂ := hs 2 (e (some 2)) (by omega)
  have h₃ := hs 3 (e (some 3)) (by omega)
  omega

private theorem eligible_iff12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent) :
    EligibleAD12 A D e ↔
      e.weight jetDegreeWeight ≤ 12072 ∧ e.weight jetDerivativeWeight ≤ 5179 ∧
      e (some 3) ≤ 1726 ∧ e.weight differentiated ≤ cap12 (e.weight jetDegreeWeight) ∧
      e none < 8994 * A + e.weight jetDerivativeWeight - D * (e.weight jetDegreeWeight) := by
  unfold EligibleAD12 Eligible12
  have hw := weight_add12 D hD e
  have hj := ExpandedColumns6970.sumIndex e
  have ht := ExpandedColumns6970.sumTop e
  omega

private theorem fill12_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    fill12 q m i = m i := by simp [fill12, Finsupp.single_eq_of_ne hi]
private theorem fill12_zero (q : ℕ) (m : JetExp) :
    fill12 q m 0 = m 0 + (q - gradeCap12 q) := by simp [fill12]
private theorem trim12_succ (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    trim12 q m i = m i := by fin_cases i <;> simp_all [trim12]
private theorem trim12_zero (q : ℕ) (m : JetExp) :
    trim12 q m 0 = m 0 - (q - gradeCap12 q) := by simp [trim12]
private theorem jetOf12_some (e : SourceExponent) (i : Fin 4) : jetOf12 e i = e (some i) := rfl
private theorem encodeV12_some (u : vectors12) (i : Fin 4) :
    encodeV12 u (some i) = fill12 u.1 u.2.1 i := by simp [encodeV12]
private theorem encodeV12_none (u : vectors12) : encodeV12 u none = u.2.2 := by simp [encodeV12]

private theorem encodeV12_grade (q : ℕ) (m : JetExp) (x : ℕ)
    (hm : m.weight gradeWeight = gradeCap12 q) :
    (encodeV12 ⟨q, m, x⟩).weight jetDegreeWeight = q := by
  rw [ExpandedColumns6970.sumGrade] at hm
  rw [ExpandedColumns6970.sumCount, encodeV12_some, encodeV12_some, encodeV12_some, encodeV12_some,
    fill12_zero, fill12_succ _ _ 1 (by decide), fill12_succ _ _ 2 (by decide),
    fill12_succ _ _ 3 (by decide)]
  change (m 0 + (q - gradeCap12 q)) + m 1 + m 2 + m 3 = q
  have hq : gradeCap12 q ≤ q := min_le_left _ _
  omega

private theorem encodeV12_index (q : ℕ) (m : JetExp) (x : ℕ) :
    (encodeV12 ⟨q, m, x⟩).weight jetDerivativeWeight = m.weight oldWeight := by
  rw [ExpandedColumns6970.sumIndex, ExpandedColumns6970.sumOld, encodeV12_some, encodeV12_some,
    encodeV12_some, fill12_succ _ _ 1 (by decide), fill12_succ _ _ 2 (by decide),
    fill12_succ _ _ 3 (by decide)]

private theorem decodeV12_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent)
    (he : e ∈ columns12 A D hD) : decodeV12 e ∈ tuples12 A D := by
  have he' : EligibleAD12 A D e := by
    change e ∈ exponents12 A D
    simpa only [columns12, Set.Finite.mem_toFinset] using he
  obtain ⟨hq, hj, ht, hd, hx⟩ := (eligible_iff12 A D hA hD e).mp he'
  let q := jetCount12 e
  let m := trim12 q (jetOf12 e)
  change ⟨q, m, e none⟩ ∈ tuples12 A D
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap12 q := by
    rw [ExpandedColumns6970.sumDifferentiated] at hd
    have h := ExpandedColumns6970.sumCount e
    exact le_min (by unfold q jetCount12; omega) hd
  have hdeg : m.weight gradeWeight = gradeCap12 q := by
    rw [ExpandedColumns6970.sumGrade, show m = trim12 q (jetOf12 e) by rfl, trim12_zero,
      trim12_succ _ _ 1 (by decide), trim12_succ _ _ 2 (by decide), trim12_succ _ _ 3 (by decide)]
    simp only [jetOf12_some]
    have h := ExpandedColumns6970.sumCount e
    change q = _ at h
    have hcap : gradeCap12 q ≤ q := min_le_left _ _
    omega
  have hidx : m.weight oldWeight = e.weight jetDerivativeWeight := by
    rw [ExpandedColumns6970.sumOld, ExpandedColumns6970.sumIndex,
      show m = trim12 q (jetOf12 e) by rfl, trim12_succ _ _ 1 (by decide),
      trim12_succ _ _ 2 (by decide), trim12_succ _ _ 3 (by decide)]
    simp only [jetOf12_some]
  have hq' : q ∈ range 12073 := mem_range.mpr (Nat.lt_succ_of_le hq)
  refine mem_sigma.mpr ⟨hq', mem_sigma.mpr ⟨?_, ?_⟩⟩
  · exact memBand12.mpr ⟨by exact_mod_cast hdeg, by exact_mod_cast hidx.trans_le hj, by
      have htop : m 3 = e (some 3) := by simp [m, trim12_succ _ _ 3 (by decide), jetOf12_some]
      rw [htop]; exact_mod_cast ht⟩
  · exact mem_range.mpr (by rwa [width12, hidx])

private theorem encodeV12_mem (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (u : vectors12)
    (hu : u ∈ tuples12 A D) : encodeV12 u ∈ columns12 A D hD := by
  obtain ⟨q, m, x⟩ := u
  obtain ⟨hq, hm, hx⟩ := by simpa only [tuples12, mem_sigma, mem_range] using hu
  have hme := memBand12.mp hm
  have hgrade : m.weight gradeWeight = gradeCap12 q := by exact_mod_cast hme.1
  have hidx : m.weight oldWeight ≤ 5179 := by exact_mod_cast hme.2.1
  rw [columns12, Set.Finite.mem_toFinset]
  change EligibleAD12 A D (encodeV12 ⟨q, m, x⟩)
  apply (eligible_iff12 A D hA hD _).mpr
  rw [encodeV12_grade _ _ _ hgrade, encodeV12_index, encodeV12_none]
  refine ⟨by omega, hidx, ?_, ?_, hx⟩
  · rw [encodeV12_some, fill12_succ _ _ 3 (by decide)]; exact_mod_cast hme.2.2
  · rw [ExpandedColumns6970.sumDifferentiated, encodeV12_some, encodeV12_some, encodeV12_some,
      fill12_succ _ _ 1 (by decide), fill12_succ _ _ 2 (by decide), fill12_succ _ _ 3 (by decide)]
    rw [ExpandedColumns6970.sumGrade] at hgrade
    have := min_le_right q (cap12 q)
    unfold gradeCap12 at hgrade
    change m 1 + m 2 + m 3 ≤ cap12 q; omega

private theorem encode_decode12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D)
    (e : SourceExponent) (he : e ∈ columns12 A D hD) : encodeV12 (decodeV12 e) = e := by
  have he' : EligibleAD12 A D e := by
    change e ∈ exponents12 A D
    simpa only [columns12, Set.Finite.mem_toFinset] using he
  obtain ⟨_, _, _, hd, _⟩ := (eligible_iff12 A D hA hD e).mp he'
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap12 (jetCount12 e) := by
    rw [ExpandedColumns6970.sumDifferentiated] at hd
    have h := ExpandedColumns6970.sumCount e
    exact le_min (by unfold jetCount12; omega) hd
  ext v
  cases v with
  | none => rw [encodeV12_none]; rfl
  | some i =>
    rw [encodeV12_some]
    change fill12 (jetCount12 e) (trim12 (jetCount12 e) (jetOf12 e)) i = _
    by_cases hi : i = 0
    · subst i
      rw [fill12_zero, trim12_zero, jetOf12_some, Nat.sub_add_cancel]
      have h := ExpandedColumns6970.sumCount e
      change jetCount12 e = _ at h
      omega
    · rw [fill12_succ _ _ _ hi, trim12_succ _ _ _ hi, jetOf12_some]

private theorem decode_encode12 (A D : ℕ) (u : vectors12) (hu : u ∈ tuples12 A D) :
    decodeV12 (encodeV12 u) = u := by
  obtain ⟨q, m, x⟩ := u
  obtain ⟨_, hm, _⟩ := by simpa only [tuples12, mem_sigma, mem_range] using hu
  have hgrade : m.weight gradeWeight = gradeCap12 q := by exact_mod_cast (memBand12.mp hm).1
  have hq : jetCount12 (encodeV12 ⟨q, m, x⟩) = q := encodeV12_grade _ _ _ hgrade
  have hm' : trim12 q (jetOf12 (encodeV12 ⟨q, m, x⟩)) = m := by
    ext i
    by_cases hi : i = 0
    · subst i; rw [trim12_zero, jetOf12_some, encodeV12_some, fill12_zero, Nat.add_sub_cancel]
    · rw [trim12_succ _ _ _ hi, jetOf12_some, encodeV12_some, fill12_succ _ _ _ hi]
  simp [decodeV12, hq, hm', encodeV12_none]

theorem card_columns12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) :
    (columns12 A D hD).card = (tuples12 A D).card :=
  Finset.card_bij' (fun e _ => decodeV12 e) (fun u _ => encodeV12 u)
    (decodeV12_mem A D hA hD) (encodeV12_mem A D hA hD)
    (encode_decode12 A D hA hD) (decode_encode12 A D)

def jetExponents12 : Set JetExp :=
  { m | m.weight gradeWeight ≤ 12072 ∧ m.weight oldWeight ≤ 5179 ∧
    m 3 ≤ 1726 ∧ m 1 + m 2 + m 3 ≤ cap12 (m.weight gradeWeight) }

theorem jetExponents12_finite : jetExponents12.Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) 12072).subset
    (fun _ h => h.1)

def jetColumns12 : Finset JetExp := jetExponents12_finite.toFinset

theorem capped12_eq_cum (d u : ℤ) (hu : u ≤ 5179) :
    cappedCount d u 1726 = cumulative d u := by
  unfold cappedCount
  rw [ite_eq_right (by decide : ¬ (1726 : ℤ) < 0)]
  have h0 : cumulative (d - 1726 - 1) (u - 3 * (1726 + 1)) = 0 := by
    unfold cumulative
    rw [ite_eq_left]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [h0, sub_zero]

def indexMoment12 (d : ℕ) : ℤ :=
  24 * (5179 * cappedCount (d : ℤ) 5179 1726 -
    ∑ u ∈ Finset.range 5179, cappedCount (d : ℤ) (u : ℤ) 1726)

def sourceCount12 : ℤ := ∑ q ∈ range 12073, cappedCount (gradeCap12 q) 5179 1726
def sourceDegree12 : ℤ := ∑ q ∈ range 12073, (q : ℤ) * cappedCount (gradeCap12 q) 5179 1726
def sourceIndex24_12 : ℤ := ∑ q ∈ range 12073, indexMoment12 (gradeCap12 q)

private theorem count_range_ge12 (v j : ℕ) :
    (∑ u ∈ range j, if v ≤ u then (1 : ℕ) else 0) = j - v := by
  have hset : (range j).filter (fun u => v ≤ u) = Ico v j := by ext x; simp [and_comm]
  rw [← sum_filter, ← card_eq_sum_ones, hset, Nat.card_Ico]

theorem indexMoment12_eq (d : ℕ) :
    indexMoment12 d = 24 * ∑ e ∈ cappedColumns d 5179 1726, (e.weight oldWeight : ℤ) := by
  let F := cappedColumns d 5179 1726
  have hfilter (u : ℕ) (hu : u < 5179) :
      cappedColumns d u 1726 = F.filter (fun m => m.weight oldWeight ≤ u) := by
    ext m
    simp only [F, mem_filter, memBand12]
    constructor
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, by omega, hc⟩, by omega⟩
    · rintro ⟨⟨ha, _, hc⟩, hd⟩; exact ⟨ha, by omega, hc⟩
  have hswap : (∑ u ∈ range 5179, (cappedColumns d u 1726).card) =
      ∑ e ∈ F, (5179 - e.weight oldWeight) := by
    calc
      _ = ∑ u ∈ range 5179, ∑ e ∈ F, if e.weight oldWeight ≤ u then 1 else 0 := by
        apply sum_congr rfl; intro u hu
        rw [hfilter u (mem_range.mp hu), card_eq_sum_ones, sum_filter]
      _ = _ := by
        rw [sum_comm]; exact sum_congr rfl fun e _ => count_range_ge12 _ _
  have hcast : (∑ u ∈ range 5179, cappedCount d (u : ℤ) 1726) =
      ∑ e ∈ F, (5179 - (e.weight oldWeight : ℤ)) := by
    have hu (u : ℕ) := capped_card K1_13_2_2_2.proof (d : ℤ) (u : ℤ) 1726
    simp_rw [← hu]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    apply sum_congr rfl
    intro e he
    have h := (memBand12.mp he).2.1
    rw [Nat.cast_sub (by exact_mod_cast h), Nat.cast_ofNat]
  unfold indexMoment12
  rw [hcast, ← capped_card K1_13_2_2_2.proof d 5179 1726]
  have hF : (cappedColumns d 5179 1726).card = F.card := rfl
  rw [hF, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  ring

private theorem scaled_grade_columns12 (A D q : ℕ) (hb : D * q ≤ 8994 * A) :
    24 * (∑ e ∈ cappedColumns (gradeCap12 q) 5179 1726, (width12 A D q e : ℤ)) =
      (24 * (8994 * (A : ℤ) - (D : ℤ) * q)) * cappedCount (gradeCap12 q) 5179 1726 +
        indexMoment12 (gradeCap12 q) := by
  have hwidth (e : JetExp) :
      (width12 A D q e : ℤ) = ((8994 : ℤ) * A - D * q) + e.weight oldWeight := by
    have hsub : D * q ≤ 8994 * A + e.weight oldWeight := by omega
    simp only [width12, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [hwidth]
  rw [Finset.sum_add_distrib, mul_add, indexMoment12_eq,
    ← capped_card K1_13_2_2_2.proof (gradeCap12 q : ℤ) 5179 1726]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem scaled_columns12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hb : D * 12072 ≤ 8994 * A) :
    24 * ((columns12 A D hD).card : ℤ) =
      24 * (8994 * (A : ℤ)) * sourceCount12 - (24 * (D : ℤ)) * sourceDegree12 + sourceIndex24_12 := by
  rw [card_columns12 A D hA hD]
  simp only [tuples12, card_sigma, card_range, Nat.cast_sum]
  rw [mul_sum]
  have hsum : (∑ q ∈ range 12073,
      24 * (∑ e ∈ cappedColumns (gradeCap12 q) 5179 1726, (width12 A D q e : ℤ))) =
      ∑ q ∈ range 12073,
        (24 * (8994 * (A : ℤ)) * cappedCount (gradeCap12 q) 5179 1726 -
          (24 * (D : ℤ)) * ((q : ℤ) * cappedCount (gradeCap12 q) 5179 1726) +
          indexMoment12 (gradeCap12 q)) := by
    apply sum_congr rfl
    intro q hq
    have hq' : q ≤ 12072 := by have := mem_range.mp hq; omega
    rw [scaled_grade_columns12 A D q ((Nat.mul_le_mul_left D hq').trans hb)]
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib]
  simp only [sourceCount12, sourceDegree12, sourceIndex24_12, mul_sum]

theorem indexMomentFast12 (d : ℕ) :
    indexMoment12 d = 24 * 5179 * cumulative (d : ℤ) 5179 - TaperMoments.cumPrefix d 5179 := by
  unfold indexMoment12
  rw [capped12_eq_cum (d : ℤ) 5179 (by decide)]
  have hsum : (∑ u ∈ range 5179, cappedCount (d : ℤ) (u : ℤ) 1726) =
      ∑ u ∈ range 5179, cumulative (d : ℤ) (u : ℤ) := by
    apply sum_congr rfl
    intro u hu
    exact capped12_eq_cum (d : ℤ) (u : ℤ) (by have := mem_range.mp hu; omega)
  rw [hsum, mul_sub, TaperMoments.cumulative_prefix d 5179]
  ring

end
end Columns12

section MomentsExact12

structure Acc6 where
  p0 : ℕ
  n0 : ℕ
  p1 : ℕ
  n1 : ℕ
  p2 : ℕ
  n2 : ℕ

private def cap12N (q : ℕ) : ℕ :=
  cond (Nat.blt q 10542) 5179 (Nat.div (Nat.sub 401808 (Nat.mul 27 q)) 25)

private theorem cap12N_eq (q : ℕ) : cap12N q = cap12 q := by
  unfold cap12N cap12
  by_cases h : q < 10542
  · rw [ite_eq_left h]; simp [Nat.blt_eq, h]
  · rw [ite_eq_right h]; simp [Nat.blt_eq, h]; rfl

private def gradeCap12N (q : ℕ) : ℕ :=
  let c := cap12N q
  cond (Nat.ble q c) q c

private theorem gradeCap12N_eq (q : ℕ) : gradeCap12N q = gradeCap12 q := by
  unfold gradeCap12N gradeCap12
  dsimp only
  rw [cap12N_eq, Nat.min_def]
  by_cases h : q ≤ cap12 q
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]; rfl
  · have hb : Nat.ble q (cap12 q) = false := by
      cases e : Nat.ble q (cap12 q) with
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
      | false => rfl
    rw [ite_eq_right h, hb]; rfl

private def addRow6 (q : ℕ) : Acc6 → Acc6
  | ⟨p0, n0, p1, n1, p2, n2⟩ =>
    let d := gradeCap12N q
    let cp := cpN d 5179
    let cn := cnN d 5179
    let pref := cumPrefixPN d 5179
    ⟨Nat.add p0 cp, Nat.add n0 cn,
     Nat.add p1 (Nat.mul q cp), Nat.add n1 (Nat.mul q cn),
     Nat.add p2 (Nat.add (Nat.mul 124296 cp) pref.2),
     Nat.add n2 (Nat.add (Nat.mul 124296 cn) pref.1)⟩

private def sumAcc6 (lo : ℕ) : ℕ → Acc6 → Acc6
  | 0, acc => acc
  | n + 1, acc => sumAcc6 (Nat.add lo 1) n (addRow6 lo acc)

private def evalAcc6 (a : Acc6) : ℤ × ℤ × ℤ :=
  ((a.p0 : ℤ) - (a.n0 : ℤ), (a.p1 : ℤ) - (a.n1 : ℤ), (a.p2 : ℤ) - (a.n2 : ℤ))

private theorem addRow6_eval (q : ℕ) (acc : Acc6) :
    evalAcc6 (addRow6 q acc) =
      ((evalAcc6 acc).1 + cappedCount (gradeCap12 q) 5179 1726,
       (evalAcc6 acc).2.1 + (q : ℤ) * cappedCount (gradeCap12 q) 5179 1726,
       (evalAcc6 acc).2.2 + indexMoment12 (gradeCap12 q)) := by
  rcases acc with ⟨p0, n0, p1, n1, p2, n2⟩
  have hcum : cumulative (gradeCap12 q : ℤ) 5179 =
      (cpN (gradeCap12 q) 5179 : ℤ) - (cnN (gradeCap12 q) 5179 : ℤ) := by
    rw [Wide50EulerPrimary.cumulative_eq, ← cumP_eq]
    unfold Wide50EulerPrimary.cumI
    rw [ite_eq_right (by simp)]
    have e1 : (gradeCap12 q : ℤ).toNat = gradeCap12 q := by omega
    have e2 : (5179 : ℤ).toNat = 5179 := rfl
    rw [e1, e2]
  have hc : cappedCount (gradeCap12 q) 5179 1726 = cumulative (gradeCap12 q : ℤ) 5179 :=
    capped12_eq_cum _ 5179 (by decide)
  have hp := cumPrefixPN_eq (gradeCap12 q) 5179
  unfold spv at hp
  unfold evalAcc6 addRow6
  dsimp only
  simp only [gradeCap12N_eq, Nat.add_eq, Nat.mul_eq]
  rw [hc, indexMomentFast12, hcum, hp]
  push_cast
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private theorem sum_range_shift (f : ℕ → ℤ) (lo n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f (lo + i) =
      f lo + ∑ i ∈ Finset.range n, f (Nat.add lo 1 + i) := by
  rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_eq, show lo + (i + 1) = lo + 1 + i by omega]

private theorem sumAcc6_eval : ∀ (n lo : ℕ) (acc : Acc6),
    evalAcc6 (sumAcc6 lo n acc) =
      ((evalAcc6 acc).1 + ∑ i ∈ Finset.range n, cappedCount (gradeCap12 (lo + i)) 5179 1726,
       (evalAcc6 acc).2.1 + ∑ i ∈ Finset.range n, ((lo + i : ℕ) : ℤ) * cappedCount (gradeCap12 (lo + i)) 5179 1726,
       (evalAcc6 acc).2.2 + ∑ i ∈ Finset.range n, indexMoment12 (gradeCap12 (lo + i))) := by
  intro n
  induction n with
  | zero => intro lo acc; simp [sumAcc6]
  | succ n ih =>
    intro lo acc
    have hstep : sumAcc6 lo (n + 1) acc = sumAcc6 (Nat.add lo 1) n (addRow6 lo acc) := rfl
    rw [hstep, ih, addRow6_eval]
    rw [sum_range_shift (fun q => cappedCount (gradeCap12 q) 5179 1726) lo n,
        sum_range_shift (fun q => (q : ℤ) * cappedCount (gradeCap12 q) 5179 1726) lo n,
        sum_range_shift (fun q => indexMoment12 (gradeCap12 q)) lo n]
    exact Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))

private def addPlateau6 : Acc6 → Acc6
  | ⟨p0, n0, p1, n1, p2, n2⟩ =>
    let cp := cpN 5179 5179
    let cn := cnN 5179 5179
    let pref := cumPrefixPN 5179 5179
    ⟨Nat.add p0 (Nat.mul 5363 cp), Nat.add n0 (Nat.mul 5363 cn),
     Nat.add p1 (Nat.mul 42153180 cp), Nat.add n1 (Nat.mul 42153180 cn),
     Nat.add p2 (Nat.mul 5363 (Nat.add (Nat.mul 124296 cp) pref.2)),
     Nat.add n2 (Nat.mul 5363 (Nat.add (Nat.mul 124296 cn) pref.1))⟩

private theorem sum_range_const_mul (n : ℕ) (c : ℤ) :
    (∑ _ ∈ Finset.range n, c) = (n : ℤ) * c := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem sum_range_add_id (a n : ℕ) :
    (∑ i ∈ Finset.range n, (a + i)) = n * a + n * (n - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_range_id]

private theorem cum_nat_eq (d u : ℕ) :
    cumulative (d : ℤ) (u : ℤ) = (cpN d u : ℤ) - (cnN d u : ℤ) := by
  rw [Wide50EulerPrimary.cumulative_eq, ← cumP_eq]
  unfold Wide50EulerPrimary.cumI
  rw [ite_eq_right (by simp)]
  have e1 : (d : ℤ).toNat = d := by omega
  have e2 : (u : ℤ).toNat = u := by omega
  rw [e1, e2]

private theorem addPlateau6_eval (acc : Acc6) :
    evalAcc6 (addPlateau6 acc) =
      ((evalAcc6 acc).1 + ∑ i ∈ Finset.range 5363, cappedCount (gradeCap12 (5179 + i)) 5179 1726,
       (evalAcc6 acc).2.1 + ∑ i ∈ Finset.range 5363, ((5179 + i : ℕ) : ℤ) * cappedCount (gradeCap12 (5179 + i)) 5179 1726,
       (evalAcc6 acc).2.2 + ∑ i ∈ Finset.range 5363, indexMoment12 (gradeCap12 (5179 + i))) := by
  have hgc (i : ℕ) (hi : i ∈ Finset.range 5363) : gradeCap12 (5179 + i) = 5179 := by
    have hi' := Finset.mem_range.mp hi
    unfold gradeCap12 cap12
    rw [ite_eq_left (by omega : 5179 + i < 10542)]
    omega
  have hs1 : (∑ i ∈ Finset.range 5363, cappedCount (gradeCap12 (5179 + i)) 5179 1726) =
      5363 * cappedCount 5179 5179 1726 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hgc i hi], sum_range_const_mul]
    simp only [Nat.cast_ofNat]
  have hs3 : (∑ i ∈ Finset.range 5363, indexMoment12 (gradeCap12 (5179 + i))) =
      5363 * indexMoment12 5179 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hgc i hi], sum_range_const_mul]
    simp only [Nat.cast_ofNat]
  have hsumQ : (∑ i ∈ Finset.range 5363, ((5179 + i : ℕ) : ℤ)) = 42153180 := by
    have hN : (∑ i ∈ Finset.range 5363, (5179 + i)) = 42153180 := by
      rw [sum_range_add_id 5179 5363]
    exact_mod_cast hN
  have hs2 : (∑ i ∈ Finset.range 5363, ((5179 + i : ℕ) : ℤ) * cappedCount (gradeCap12 (5179 + i)) 5179 1726) =
      42153180 * cappedCount 5179 5179 1726 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [hgc i hi], ← Finset.sum_mul, hsumQ]
    simp only [Nat.cast_ofNat]
  rw [hs1, hs2, hs3]
  rcases acc with ⟨p0, n0, p1, n1, p2, n2⟩
  have hcum : cumulative (5179 : ℤ) 5179 = (cpN 5179 5179 : ℤ) - (cnN 5179 5179 : ℤ) := by
    simpa only [Nat.cast_ofNat] using cum_nat_eq 5179 5179
  have hc : cappedCount 5179 5179 1726 = cumulative 5179 5179 := capped12_eq_cum 5179 5179 (by decide)
  have hp := cumPrefixPN_eq 5179 5179
  unfold spv at hp
  unfold evalAcc6 addPlateau6
  dsimp only
  simp only [Nat.add_eq, Nat.mul_eq]
  rw [hc, indexMomentFast12, Nat.cast_ofNat, hcum, hp]
  push_cast
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private def checkChunk12 (lo n c d idx : ℕ) : Bool :=
  let t := sumAcc6 lo n ⟨0, 0, 0, 0, 0, 0⟩
  Nat.beq t.p0 (Nat.add t.n0 c) &&
  Nat.beq t.p1 (Nat.add t.n1 d) &&
  Nat.beq t.p2 (Nat.add t.n2 idx)

private theorem chunk12_eq (lo n c d idx : ℕ) (h : checkChunk12 lo n c d idx = true) :
    (∑ i ∈ Finset.range n, cappedCount (gradeCap12 (lo + i)) 5179 1726,
     ∑ i ∈ Finset.range n, ((lo + i : ℕ) : ℤ) * cappedCount (gradeCap12 (lo + i)) 5179 1726,
     ∑ i ∈ Finset.range n, indexMoment12 (gradeCap12 (lo + i))) = ((c : ℤ), (d : ℤ), (idx : ℤ)) := by
  unfold checkChunk12 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hev := sumAcc6_eval n lo ⟨0, 0, 0, 0, 0, 0⟩
  have e0 : evalAcc6 ⟨0, 0, 0, 0, 0, 0⟩ = (0, 0, 0) := rfl
  rw [e0] at hev
  dsimp only at hev
  simp only [zero_add] at hev
  rw [← hev]
  unfold evalAcc6
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private def checkPlat12 : Bool :=
  let t := addPlateau6 ⟨0, 0, 0, 0, 0, 0⟩
  Nat.beq t.p0 (Nat.add t.n0 20735913276432) &&
  Nat.beq t.p1 (Nat.add t.n1 162984278352755520) &&
  Nat.beq t.p2 (Nat.add t.n2 1932856750244460672)

private theorem plat12_eq :
    (∑ i ∈ Finset.range 5363, cappedCount (gradeCap12 (5179 + i)) 5179 1726,
     ∑ i ∈ Finset.range 5363, ((5179 + i : ℕ) : ℤ) * cappedCount (gradeCap12 (5179 + i)) 5179 1726,
     ∑ i ∈ Finset.range 5363, indexMoment12 (gradeCap12 (5179 + i))) =
      (20735913276432, 162984278352755520, 1932856750244460672) := by
  have h : checkPlat12 = true := by decide +kernel
  unfold checkPlat12 at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.add_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hev := addPlateau6_eval ⟨0, 0, 0, 0, 0, 0⟩
  have e0 : evalAcc6 ⟨0, 0, 0, 0, 0, 0⟩ = (0, 0, 0) := rfl
  rw [e0] at hev
  dsimp only at hev
  simp only [zero_add] at hev
  rw [← hev]
  unfold evalAcc6
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private theorem mc0 : checkChunk12 0 864 23380597080 16141964224032 581110712065152 = true := by decide +kernel
private theorem mc1 : checkChunk12 864 864 349414902358 498912297798818 17960842720633128 = true := by decide +kernel
private theorem mc2 : checkChunk12 1728 864 1406844895611 3137349254868429 107701334248901496 = true := by decide +kernel
private theorem mc3 : checkChunk12 2592 864 2589077521512 7891094632738680 228070769621126400 = true := by decide +kernel
private theorem mc4 : checkChunk12 3456 864 3167619448680 12337086611862648 291363438335065344 = true := by decide +kernel
private theorem mc5 : checkChunk12 4320 859 3309854243831 15721443644281993 308212762866609120 = true := by decide +kernel
private theorem mc6 : checkChunk12 10542 766 2904165969022 31717893676066418 269285779896305592 = true := by decide +kernel
private theorem mc7 : checkChunk12 11308 765 2606697414959 30441666029546554 235910473324851168 = true := by decide +kernel

theorem exact_moments12 :
    (sourceCount12, sourceDegree12, sourceIndex24_12) =
      (37092968269485, 264745866464143092, 3391943261970018072) := by
  have c0 := chunk12_eq _ _ _ _ _ mc0
  have c1 := chunk12_eq _ _ _ _ _ mc1
  have c2 := chunk12_eq _ _ _ _ _ mc2
  have c3 := chunk12_eq _ _ _ _ _ mc3
  have c4 := chunk12_eq _ _ _ _ _ mc4
  have c5 := chunk12_eq _ _ _ _ _ mc5
  have cp := plat12_eq
  have c6 := chunk12_eq _ _ _ _ _ mc6
  have c7 := chunk12_eq _ _ _ _ _ mc7
  have sSplit (f : ℕ → ℤ) :
      ∑ q ∈ Finset.range 12073, f q =
        ((((((((∑ i ∈ Finset.range 864, f (0 + i)) + ∑ i ∈ Finset.range 864, f (864 + i)) +
          ∑ i ∈ Finset.range 864, f (1728 + i)) + ∑ i ∈ Finset.range 864, f (2592 + i)) +
          ∑ i ∈ Finset.range 864, f (3456 + i)) + ∑ i ∈ Finset.range 859, f (4320 + i)) +
          ∑ i ∈ Finset.range 5363, f (5179 + i)) + ∑ i ∈ Finset.range 766, f (10542 + i)) +
          ∑ i ∈ Finset.range 765, f (11308 + i) := by
    simp only [Nat.zero_add]
    rw [← Finset.sum_range_add (n := 864) (m := 864),
        ← Finset.sum_range_add (n := 1728) (m := 864),
        ← Finset.sum_range_add (n := 2592) (m := 864),
        ← Finset.sum_range_add (n := 3456) (m := 864),
        ← Finset.sum_range_add (n := 4320) (m := 859),
        ← Finset.sum_range_add (n := 5179) (m := 5363),
        ← Finset.sum_range_add (n := 10542) (m := 766),
        ← Finset.sum_range_add (n := 11308) (m := 765)]
  obtain ⟨c0a, c0bc⟩ := Prod.mk.inj c0; obtain ⟨c0b, c0c⟩ := Prod.mk.inj c0bc
  obtain ⟨c1a, c1bc⟩ := Prod.mk.inj c1; obtain ⟨c1b, c1c⟩ := Prod.mk.inj c1bc
  obtain ⟨c2a, c2bc⟩ := Prod.mk.inj c2; obtain ⟨c2b, c2c⟩ := Prod.mk.inj c2bc
  obtain ⟨c3a, c3bc⟩ := Prod.mk.inj c3; obtain ⟨c3b, c3c⟩ := Prod.mk.inj c3bc
  obtain ⟨c4a, c4bc⟩ := Prod.mk.inj c4; obtain ⟨c4b, c4c⟩ := Prod.mk.inj c4bc
  obtain ⟨c5a, c5bc⟩ := Prod.mk.inj c5; obtain ⟨c5b, c5c⟩ := Prod.mk.inj c5bc
  obtain ⟨cpa, cpbc⟩ := Prod.mk.inj cp; obtain ⟨cpb, cpc⟩ := Prod.mk.inj cpbc
  obtain ⟨c6a, c6bc⟩ := Prod.mk.inj c6; obtain ⟨c6b, c6c⟩ := Prod.mk.inj c6bc
  obtain ⟨c7a, c7bc⟩ := Prod.mk.inj c7; obtain ⟨c7b, c7c⟩ := Prod.mk.inj c7bc
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [sourceCount12]
    rw [sSplit, c0a, c1a, c2a, c3a, c4a, c5a, cpa, c6a, c7a]; decide
  · dsimp only [sourceDegree12]
    rw [sSplit, c0b, c1b, c2b, c3b, c4b, c5b, cpb, c6b, c7b]; decide
  · dsimp only [sourceIndex24_12]
    rw [sSplit, c0c, c1c, c2c, c3c, c4c, c5c, cpc, c6c, c7c]; decide

theorem exact_finrank12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hBudget : D * 12072 ≤ 8994 * A) :
    Module.finrank Geom (Source12 A D) =
      8994 * A * 37092968269485 + 141330969248750753 - D * 264745866464143092 := by
  rw [finrank_source12 A D hD]
  have h := scaled_columns12 A D hA hD hBudget
  obtain ⟨hx, hyz⟩ := Prod.mk.inj exact_moments12
  obtain ⟨hy, hz⟩ := Prod.mk.inj hyz
  rw [hx, hy, hz] at h
  omega

end MomentsExact12

section Primary12

noncomputable section

def primaryBox12 : Shape := ⟨12072, 5179, 1726⟩

def JetsBounded12 (P : Row 4) : Prop := ∀ m ∈ P.support, m ∈ jetExponents12

def Contact8994 (w : I → K) (P : Row 4) : Prop :=
  ∀ i (S : Polynomial Geom), S.eval (embed (node i)) = embed (w i) →
    (Polynomial.X - Polynomial.C (embed (node i))) ^ 8994 ∣ K1_13.atJet P S

theorem row_bounds12_src {A D : ℕ} (Q : Source12 A D) :
    InBox (shape (toRow Q.1)) primaryBox12 ∧
    TrueWeightLE D (toRow Q.1) (8994 * A - 1) ∧ JetsBounded12 (toRow Q.1) := by
  classical
  have h (m : Fin 4 →₀ ℕ) (hm : m ∈ (toRow Q.1).support) :
      m.sum (fun _ a => a) ≤ 12072 ∧
      m.sum (fun i a => i.val * a) ≤ 5179 ∧ m 3 ≤ 1726 ∧
      ((toRow Q.1).coeff m).natDegree + m.sum (fun i a => (D - i.val) * a) ≤ 8994 * A - 1 ∧
      m ∈ jetExponents12 := by
    let n := ((toRow Q.1).coeff m).natDegree
    have hc : (Q.1).coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    have supportBound : ∀ e ∈ Q.1.support, EligibleAD12 A D e := Q.2
    obtain ⟨⟨hb, hj, ht, hcap⟩, hw⟩ := supportBound _ (mem_support_iff.mpr hc)
    have hmem : m ∈ jetExponents12 := by
      change m.weight gradeWeight ≤ 12072 ∧ m.weight oldWeight ≤ 5179 ∧
        m 3 ≤ 1726 ∧ m 1 + m 2 + m 3 ≤ cap12 (m.weight gradeWeight)
      rw [ExpandedColumns6970.sumGrade, ExpandedColumns6970.sumOld]
      rw [ExpandedColumns6970.sumCount] at hb
      rw [ExpandedColumns6970.sumIndex] at hj
      rw [ExpandedColumns6970.sumDifferentiated, ExpandedColumns6970.sumCount] at hcap
      have htop : m 3 ≤ 1726 := by
        simpa only [ExpandedColumns6970.sumTop, Finsupp.optionElim_apply_some] using ht
      simpa only [Finsupp.optionElim_apply_some] using
        And.intro hb (And.intro hj (And.intro htop hcap))
    have jb : jetDegreeWeight (d := 3) = (fun v => v.elim 0 (fun _ => 1)) := by
      funext v; cases v <;> rfl
    have ji : jetDerivativeWeight (d := 3) = (fun v => v.elim 0 (fun i => i.val)) := by
      funext v; cases v <;> rfl
    have jw : differentialWeight (d := 3) D = (fun v => v.elim 1 (fun i => D - i.val)) := by
      funext v; cases v <;> rfl
    rw [jb] at hb; rw [ji] at hj; rw [jw] at hw
    change (m.optionElim n).weight (fun v => v.elim 0 (Pi.single (3 : Fin 4) (1 : ℕ))) ≤ 1726 at ht
    simp only [Finsupp.weight_optionElim, zero_mul, zero_add, one_mul] at hb hj ht hw
    rw [Finsupp.weight_single_one_apply] at ht
    rw [P0_9_2.weight_eq_sum m (fun _ => 1)] at hb
    rw [P0_9_2.weight_eq_sum m (fun i => i.val)] at hj
    rw [P0_9_2.weight_eq_sum m (fun i => D - i.val)] at hw
    exact ⟨by simpa only [one_mul] using hb, hj, ht, hw, hmem⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sup_le fun m hm => (h m hm).1
  · exact Finset.sup_le fun m hm => (h m hm).2.1
  · exact MvPolynomial.degreeOf_le_iff.mpr fun m hm => (h m hm).2.2.1
  · exact fun m hm => (h m hm).2.2.2.1
  · exact fun m hm => (h m hm).2.2.2.2

def nodeMap12 {A D : ℕ} (x y : Geom) : Source12 A D →ₗ[Geom] Local :=
  (localConstraintAt 8994 x y).domRestrict (Source12 A D)

def wordMap12 (A D : ℕ) (w : I → K) : Source12 A D →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i => nodeMap12 (embed (node i)) (embed (w i))

theorem contact_of_word_kernel12 {A D : ℕ} (w : I → K) (Q : Source12 A D)
    (hQ : wordMap12 A D w Q = 0) : Contact8994 w (toRow Q.1) := by
  intro i S hS
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 8994 (embed (node i)) (embed (w i)) Q.1 :=
    congrFun hQ i
  have hd := P0_9_2.pointContact (embed (node i)) (embed (w i)) Q.1 S hS hi
  with_reducible exact hd

theorem local_range_finite12 (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 8994 x y).domRestrict (space12 cap12))) := by
  have hsub :
      LinearMap.range ((localConstraintAt 8994 x y).domRestrict (space12 cap12)) ≤
        LinearMap.range ((localConstraintAt 8994 0 0).domRestrict SourceSpace12) := by
    rintro _ ⟨Q, rfl⟩
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space12 cap12 := translate12 cap12_antitone x y Q
    change localConstraintAt 8994 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    change localConstraintAt 8994 0 0 R ∈ _
    rw [congrArg (localConstraintAt 8994 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 8994
    · obtain ⟨hg, hj, ht, _⟩ := hR he
      have hw := weight_le_add_mul_totalJetDegree 133671 e
      change e.weight (differentialWeight 133671) ≤ e none + 133671 * e.weight jetDegreeWeight at hw
      have hOld : SourceEligible12 e := ⟨hg, hj, ht, by omega⟩
      have hMono : monomial e (R.coeff e) ∈ SourceSpace12 :=
        (MvPolynomial.monomial_mem_restrictSupport Geom).mpr (Or.inl hOld)
      exact ⟨⟨_, hMono⟩, rfl⟩
    · rw [high_monomial_vanishes_8994 _ _ (Nat.le_of_not_gt hx)]
      exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

@[irreducible] noncomputable def rankCharge12 : ℕ := ∑ i : BlockIndex12, debit12 i

theorem rankCharge12_eq : rankCharge12 = ∑ i : BlockIndex12, debit12 i := by
  unfold rankCharge12; rfl

theorem rank_at_position12 {A D : ℕ} (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap12 (A := A) (D := D) x y)) ≤ rankCharge12 := by
  let _ := local_range_finite12 x y
  have hr := local_rank12 x y
  rw [← rankCharge12_eq] at hr
  apply (Submodule.finrank_mono ?_).trans hr
  rintro _ ⟨Q, rfl⟩
  exact ⟨⟨Q.1, fun e he => (Q.2 he).1⟩, rfl⟩

private theorem sumConstant12 {ι : Type*} [Fintype ι] (n : ℕ) :
    (∑ _ : ι, n) = Fintype.card ι * n := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem word_rank12 (A D : ℕ) (hD : 3 < D) (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap12 A D w)) ≤ 262144 * rankCharge12 := by
  let _ : Fact (3 < D) := ⟨hD⟩
  let nmap (i : I) := nodeMap12 (A := A) (D := D) (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source12 A D →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) :=
    LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hw : wordMap12 A D w = g.comp f := rfl
  rw [hw]
  calc
    _ ≤ Module.finrank Geom (LinearMap.range g) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, rankCharge12 := Finset.sum_le_sum fun i _ => rank_at_position12 _ _
    _ = _ := by
      have hc : Fintype.card I = 262144 := Fintype.card_fin _
      exact (sumConstant12 (ι := I) rankCharge12).trans
        (congrArg (fun n : ℕ => n * rankCharge12) hc)

def sourceRank12 (A D : ℕ) : ℕ :=
  (8994 * A * 37092968269485 + 141330969248750753 - D * 264745866464143092) - 262144 * rankCharge12

theorem primary_family12 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hBudget : D * 12072 ≤ 8994 * A)
    (w : I → K) {n : ℕ} (hn : n ≤ sourceRank12 A D) :
    ∃ e : Fin n → Row 4, LinearIndependent Geom e ∧
      ∀ i, InBox (shape (e i)) primaryBox12 ∧ TrueWeightLE D (e i) (8994 * A - 1) ∧
        JetsBounded12 (e i) ∧ Contact8994 w (e i) := by
  let _ : Fact (3 < D) := ⟨hD⟩
  let lift : LinearMap.ker (wordMap12 A D w) →ₗ[Geom] Row 4 :=
    toRow.toLinearMap.comp ((Source12 A D).subtype.comp (LinearMap.ker (wordMap12 A D w)).subtype)
  have hinj : Function.Injective lift := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    exact toRow.injective hab
  have hdim := (wordMap12 A D w).finrank_range_add_finrank_ker
  have hcols := exact_finrank12 A D hA hD hBudget
  have hr := word_rank12 A D hD w
  have hker : n ≤ Module.finrank Geom (LinearMap.ker (wordMap12 A D w)) := by
    have : n ≤ Module.finrank Geom (Source12 A D) - 262144 * rankCharge12 := by
      rw [hcols]; exact hn
    omega
  let admissible (P : Row 4) :=
    InBox (shape P) primaryBox12 ∧ TrueWeightLE D P (8994 * A - 1) ∧
      JetsBounded12 P ∧ Contact8994 w P
  refine P0_9_2.map_independent_family (V := LinearMap.ker (wordMap12 A D w)) (W := Row 4)
    (n := n) lift hinj admissible ?_ hker
  intro Q
  obtain ⟨hbox, hweight, hJets⟩ := row_bounds12_src Q.1
  exact ⟨hbox, hweight, hJets, contact_of_word_kernel12 w Q.1 (LinearMap.mem_ker.mp Q.2)⟩

end
end Primary12

section Cofactor12

noncomputable section

def fitsBox12 (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j ∧ m 3 ≤ t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox12 b j t m) := by
  unfold fitsBox12; infer_instance

def ambCount12 (b j t : ℕ) : ℕ := (jetColumns12.filter (fitsBox12 b j t)).card

private theorem down12 {a b : JetExp} (h : a + b ∈ jetExponents12) : b ∈ jetExponents12 := by
  obtain ⟨hB, hJ, hT, hcap⟩ := h
  change (a + b).weight gradeWeight ≤ 12072 at hB
  change (a + b).weight oldWeight ≤ 5179 at hJ
  change (a + b) 3 ≤ 1726 at hT
  change (a + b) 1 + (a + b) 2 + (a + b) 3 ≤ cap12 ((a + b).weight gradeWeight) at hcap
  rw [map_add] at hB hJ hcap
  simp only [Finsupp.add_apply] at hT hcap
  have hc := cap12_antitone
    (show b.weight gradeWeight ≤ a.weight gradeWeight + b.weight gradeWeight by omega)
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem lead_in_box12 {P Q : MvPolynomial (Fin 4) Geom} {b j : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hB : P.totalDegree = b)
    (hJ : weightedTotalDegree oldWeight P = j)
    (support : ∀ m ∈ (P * Q).support, m ∈ jetExponents12) :
    MonomialOrder.degLex.degree Q ∈ jetColumns12.filter (fitsBox12 (12072 - b) (5179 - j) 1726) := by
  let m := MonomialOrder.degLex.degree Q
  have hm : m ∈ Q.support := MonomialOrder.degLex.degree_mem_support hQ
  have hp := support _ (MonomialOrder.degLex.degree_mem_support (mul_ne_zero hP hQ))
  rw [MonomialOrder.degLex.degree_mul hP hQ] at hp
  have hd : m ∈ jetExponents12 := down12 hp
  have bd : (P * Q).totalDegree ≤ 12072 := by
    rw [← weightedTotalDegree_one]
    exact Finset.sup_le fun a ha => (support a ha).1
  have id : weightedTotalDegree oldWeight (P * Q) ≤ 5179 :=
    Finset.sup_le fun a ha => (support a ha).2.1
  rw [totalDegree_mul_of_isDomain hP hQ, hB] at bd
  rw [weightedTotalDegree_mul _ _ _ hP hQ, hJ] at id
  have bq : m.weight gradeWeight ≤ Q.totalDegree := by
    rw [← weightedTotalDegree_one]; exact le_weightedTotalDegree gradeWeight hm
  have jq : m.weight oldWeight ≤ weightedTotalDegree oldWeight Q :=
    le_weightedTotalDegree oldWeight hm
  change m ∈ jetColumns12.filter (fitsBox12 (12072 - b) (5179 - j) 1726)
  exact Finset.mem_filter.mpr ⟨jetExponents12_finite.mem_toFinset.mpr hd,
    ⟨show m.weight gradeWeight ≤ 12072 - b by omega,
      show m.weight oldWeight ≤ 5179 - j by omega, hd.2.2.1⟩⟩

def remaining12 (b j : ℕ) : ℕ :=
  if b ≤ 12072 ∧ j ≤ 5179 then ambCount12 (12072 - b) (5179 - j) 1726 else 0

theorem cofactor_rank12 {r b j : ℕ} (P : MvPolynomial (Fin 4) Geom) (hP : P ≠ 0)
    (hB : P.totalDegree = b) (hJ : weightedTotalDegree oldWeight P = j)
    (e : Fin r → MvPolynomial (Fin 4) Geom) (hli : LinearIndependent Geom e)
    (hs : ∀ i m, m ∈ (e i).support → m ∈ jetExponents12)
    (hd : ∀ i, P ∣ e i) :
    r ≤ remaining12 b j := by
  classical
  by_cases h0 : r = 0
  · simp [h0]
  choose Q hQ using hd
  have hQne (i : Fin r) : Q i ≠ 0 := by
    intro hz; exact hli.ne_zero i (by rw [hQ i, hz, mul_zero])
  have hQli : LinearIndependent Geom Q := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft Geom P)
    have heq : (LinearMap.mulLeft Geom P) ∘ Q = e := funext fun i => (hQ i).symm
    rwa [heq]
  let U := restrictSupport Geom jetExponents12
  let V := U.comap (LinearMap.mulLeft Geom P)
  let C := jetColumns12.filter (fitsBox12 (12072 - b) (5179 - j) 1726)
  let W := restrictSupport Geom (C : Set JetExp)
  have memV (i : Fin r) : Q i ∈ V := by
    change P * Q i ∈ U; rw [← hQ i]; exact (mem_restrictSupport_iff Geom).mpr (hs i)
  have projMem (q : V) : filterSupport (fun m => m ∈ C) q.val ∈ W := by
    apply (mem_restrictSupport_iff Geom).mpr
    intro m hm
    by_contra hmc
    have hc := mem_support_iff.mp hm
    rw [coeff_filterSupport] at hc
    exact hc (ite_eq_right hmc)
  let project : V →ₗ[Geom] W :=
    ((filterSupport (fun m => m ∈ C)).domRestrict V).codRestrict W projMem
  have ker : LinearMap.ker project = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hz
    apply Subtype.ext
    by_contra hq
    have support : ∀ m ∈ (P * q.val).support, m ∈ jetExponents12 :=
      (mem_restrictSupport_iff Geom).mp q.property
    have member := lead_in_box12 hP hq hB hJ support
    have hc := congrArg (fun z : W => z.val.coeff (MonomialOrder.degLex.degree q.val)) hz
    change (filterSupport (fun m => m ∈ C) q.val).coeff _ = 0 at hc
    rw [coeff_filterSupport, ite_eq_left member] at hc
    exact (MonomialOrder.degLex.coeff_degree_ne_zero_iff.mpr hq) hc
  have independent : LinearIndependent Geom (fun i => (⟨Q i, memV i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hQli
  have projected := (project.linearIndependent_iff_of_injOn
    (LinearMap.ker_eq_bot.mp ker).injOn).mpr independent
  let _ : Module.Finite Geom W := restrictSupport_finite C.finite_toSet
  have dim : r ≤ Module.finrank Geom W := by simpa using projected.fintype_card_le_finrank
  rw [finrank_restrictSupport_finset] at dim
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero h0⟩
  have capB : (e i).totalDegree ≤ 12072 := by
    rw [← weightedTotalDegree_one]; exact Finset.sup_le fun a ha => (hs i a ha).1
  have capJ : weightedTotalDegree oldWeight (e i) ≤ 5179 :=
    Finset.sup_le fun a ha => (hs i a ha).2.1
  rw [hQ i, totalDegree_mul_of_isDomain hP (hQne i), hB] at capB
  rw [hQ i, weightedTotalDegree_mul _ _ _ hP (hQne i), hJ] at capJ
  simpa [remaining12, show b ≤ 12072 by omega, show j ≤ 5179 by omega, C, ambCount12] using dim

end
end Cofactor12

end Left2276Bank12072
