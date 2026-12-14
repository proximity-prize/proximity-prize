import ProximityPrize.SubmissionLower.AnchorNinth82190
import ProximityPrize.SubmissionLower.Fast075
import ProximityPrize.SubmissionLower.Fast063
import Mathlib.Algebra.BigOperators.Intervals
import ProximityPrize.SubmissionLower.Low50Euler2367JetDegree
import ProximityPrize.SubmissionLower.Fast068
import Mathlib.Data.Int.Interval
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
open K1_13_2_2 (rank_zero_of_order_nonpos lower_le_kernel)

def initialFlag (i : BlockIndex) : Flag :=
  {K1_13_2.initialFlag i with degree := (residualDegree k i : ℤ)}

def bound (i : BlockIndex) (power : Fin 11 → ℕ) : ℕ :=
  let F := initialFlag k i
  if F.order ≤ 0 then 0 else
    let active := oldCount (activeFlag k i)
    let lower := max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))
    (min active (oldCount F - lower)).toNat

open P0_9_2 (high_monomial_vanishes)
open K1_13_2 (finrank_finset_sup_le)

def differentiated : JetVariable 3 → ℕ := fun v => v.elim 0 (fun j => if j = 0 then 0 else 1)

def Eligible (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 4012 ∧ e.weight jetDerivativeWeight ≤ 1650 ∧
    e.weight topWeight ≤ 550 ∧ e.weight differentiated ≤ cap (e.weight jetDegreeWeight)

def space (cap : ℕ → ℕ) : Submodule Geom SourcePolynomial := restrictSupport Geom {e | Eligible cap e}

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

def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n



open K1_13_2_3_7 (fastCum signedKernel)
open K1_13_2_3_7 (chart oldCount_eq kernel_eq residual_eq)
open TaperNormalize (residualDegree)

theorem sumRange_eq (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Finset.sum_range_succ, ih]

theorem sumRange_fin (f : ℕ → ℕ) (n : ℕ) :
    sumRange f n = ∑ k : Fin n, f k.val := by
  rw [sumRange_eq, Fin.sum_univ_eq_sum_range]

open K1_13_2_3_7 (sum_embed_le)

open K1_13_2_3_7 (countParts natKernel)
open K1_13_2_3_7 (countParts_eq partValue natKernel_signed)

def natOld (d j : ℕ) : ℕ :=
  let hi := countParts d 1651
  let lo := countParts d (1650 - j)
  hi.1 + lo.2 - (hi.2 + lo.1)

def removed (d q : ℕ) : ℕ := (3003 + d - q) / 4

def rankNat (d q j p : ℕ) : ℕ :=
  if q + j < 4650 then
    let h := 4650 - q - j
    natOld d j - max (natKernel d j h (removed d q))
      (natKernel (d - p) j h (removed (d - p) q))
  else 0

def natCell (t j : ℕ) : ℕ :=
  let q := 3514 + t
  let d := cap q
  rankNat 1650 q j 0 - rankNat d q j (valuePower d q j)

def rowSum (J t : ℕ) : ℕ := sumRange (natCell t) J

open K1_13_2_3 (combine baseline_budget_on sum_add_pointwise_eq bound_le_baseline savings_parts)

def fees (p₁ p₂ p₃ : BlockIndex → Powers) (i : BlockIndex) : ℕ :=
  if i.1.val < 3514 then blockBound i (combine p₁ p₂ p₃ (fun _ => ⟨0,0,0⟩) i).expand
  else min (baseline i) (TaperNormalize.bound (cap i.1.val) i (power i))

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

private def good (i : BlockIndex) (e : JetExp) : Prop :=
  (initialFlag i).order.toNat ≤ (ofExp e).contact

private instance (i : BlockIndex) (e : JetExp) : Decidable (good i e) := by
  unfold good
  infer_instance

abbrev Column := Fin 551 × Fin 826 × Fin 1651

def columnPoint (q : Column) : Triple := ⟨q.2.2.val,q.2.1.val,q.1.val⟩

private def slot (p : Triple) (h : p.index ≤ 1650) : Column :=
  ⟨⟨p.f,by unfold Triple.index at h; omega⟩,
    ⟨p.c,by unfold Triple.index at h; omega⟩,
    ⟨p.b,by unfold Triple.index at h; omega⟩⟩

def pays (i : BlockIndex) (q : Column) : Prop :=
  let p := columnPoint q
  p.index ≤ 1650 ∧ -offset i ≤ (p.index : ℤ) ∧ p.contact < (initialFlag i).order.toNat

instance (i : BlockIndex) (q : Column) : Decidable (pays i q) := by
  unfold pays
  infer_instance

def charge (i : BlockIndex) (q : Column) : ℕ := if pays i q then 1 else 0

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

def debit (w : Window) : ℕ :=
  ∑ i : BlockIndex, if w.Contains i then ∑ q : Column, charge i q else 0

end Low48PrimaryPivot

end Merged_Low48PrimaryPivotRect

end Merged_Low48PrimaryPivotRect
