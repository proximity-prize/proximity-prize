import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring
import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rem

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-!
# `m_p = 24000` 4-Pivot Tapered `Row 4` Primary Bank — Rank & Ambient Dimension (`Jet4_PrimaryRow4_24000_Rank`)

Target: Operation Mog-6977 (`A = 179,662`, `D = 133,441`, `W₄ = A - D + 3 = 46,224`).

Locked parameters (`Box₄(32160, 13920, 4320)` with taper at `q₀ = 28800`):
- `m = 24000`, `B = 32160`, `J = 13920`, `T = 4320`, `q₀ = 28800`
- `cap24000 q := if q < 28800 then 13920 else (1041100 - 26 * q) / 25` (antitone, `cap 28800 = 11692`, `cap 32160 = 8197`)
- `symCount24000 = 1,911,342,284,634,230`
- `dim(Source24000) = 3,385,093,199,535,198,459,445,912`
- Per-node rank `≤ 12,789,771,455,626,793,423`:
  - 4-pivot plateau (`q ∈ [13920, 28800)`): `≤ 4,730,750,537,091,039,960` (`POS7 - NEG3` via 2D quartic `sumStride4`)
  - `HEAD` remainder (`q ∈ [0, 13920)`): `≤ 8,017,331,223,453,871,013` (`O(1)` `activeRun` + `targetRun`)
  - `TAIL` remainder (`q ∈ [28800, 32160]`): `≤ 41,689,695,081,882,450` (`O(1)` `activeRun` + `sumDenLin(kl1)` + `targetRun`)
-/

namespace Koala6978.Jet4.Row4Bank24000

/-! ## Section 1: Tapered Box, Block Decomposition, & 4-Pivot Plateau Rank Bound -/

section TaperAndPivot

noncomputable section

open K1_13 K1_13_2 K1_13_2_2
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2_2 (rank_zero_of_order_nonpos lower_le_kernel)
open P0_9_2 (high_monomial_vanishes)
open K1_13_2 (finrank_finset_sup_le)
open scoped BigOperators

abbrev m24000 : ℕ := 24000
abbrev B24000 : ℕ := 32160
abbrev J24000 : ℕ := 13920
abbrev T24000 : ℕ := 4320
abbrev q0_24000 : ℕ := 28800
abbrev agreement24000 : ℕ := 179643
abbrev bankDegree24000 : ℕ := 133415

/-- Antitone differentiated-degree cap for the `m_p = 24000` tapered `Row 4` bank. -/
def cap24000 (q : ℕ) : ℕ := if q < 28800 then 13920 else (1041100 - 26 * q) / 25

theorem cap24000_antitone : Antitone cap24000 := by
  intro a b hab
  unfold cap24000
  split <;> split <;> omega

/-- Inverse cap: maximum `b`-degree allowed for a given differentiated count `u = m 1 + m 2 + m 3`. -/
def bMax24000 (u : ℕ) : ℕ := min 32160 (max 28799 ((1041100 - 25 * u) / 26))

theorem le_bMax24000_iff {q u : ℕ} (hq : q ≤ 32160) (hu : u ≤ 13920) :
    u ≤ cap24000 q ↔ q ≤ bMax24000 u := by
  unfold cap24000 bMax24000
  split <;> omega

def SourceEligible24000 (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 32160 ∧
  e.weight jetDerivativeWeight ≤ 13920 ∧
  e.weight topWeight ≤ 4320 ∧
  e.weight (differentialWeight 133415) ≤ 24000 * 179643 - 1

def sourceExponents24000 : Set SourceExponent := { e | SourceEligible24000 e }

theorem sourceExponents24000_finite : sourceExponents24000.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133415)
    ?_ (24000 * 179643 - 1)).subset (fun e he => he.2.2.2)
  intro v
  cases v with
  | none => decide
  | some j =>
    exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133415) j).ne'

abbrev BlockIndex24000 := Fin 32161 × Fin 37920

def offset24000 (i : BlockIndex24000) : ℤ := (i.2.val : ℤ) - 13920

def sourceBlock24000 (i : BlockIndex24000) : Set SourceExponent :=
  { e | SourceEligible24000 e ∧ e none < 24000 ∧
    e.weight jetDegreeWeight = i.1.val ∧ (e none : ℤ) - e.weight jetDerivativeWeight = offset24000 i }

def rawFlag24000 (i : BlockIndex24000) : Flag :=
  ⟨min i.1.val 13920, -offset24000 i, 13920, 4320, 24000 - (i.1.val : ℤ) - offset24000 i⟩

def blockExponents24000 (k : ℕ) (i : BlockIndex24000) : Set SourceExponent :=
  { e | e ∈ sourceBlock24000 i ∧ e (some 1) + e (some 2) + e (some 3) ≤ k }

def BlockSpace24000 (k : ℕ) (i : BlockIndex24000) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents24000 k i)

instance (k : ℕ) (i : BlockIndex24000) : Module.Finite Geom (BlockSpace24000 k i) :=
  restrictSupport_finite (sourceExponents24000_finite.subset (fun _ h => h.1.1))

def originBlock24000 (k : ℕ) (i : BlockIndex24000) : BlockSpace24000 k i →ₗ[Geom] Local :=
  (localConstraintAt 24000 0 0).domRestrict (BlockSpace24000 k i)

def residualDegree24000 (k : ℕ) (i : BlockIndex24000) : ℕ := min i.1.val k

def activeFlag24000 (k : ℕ) (i : BlockIndex24000) : Flag :=
  { rawFlag24000 i with
    upper := min (rawFlag24000 i).upper (23999 - offset24000 i)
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
    stripped24000 k i e ∈ oldExponents (activeFlag24000 k i) := by
  have hd := e.property.1.2.2.1
  have hj := e.property.1.1.2.1
  have hc := e.property.1.1.2.2.1
  have hx := e.property.1.2.1
  have hg := e.property.1.2.2.2
  have ha := removed_le24000 k i e
  rw [source_grade24000] at hd
  rw [source_index24000] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply,
    smul_eq_mul] at hc
  change ((stripped24000 k i e).weight gradeWeight : ℤ) = (activeFlag24000 k i).degree ∧
    -offset24000 i ≤ ((stripped24000 k i e).weight oldWeight : ℤ) ∧
    ((stripped24000 k i e).weight oldWeight : ℤ) ≤ min 13920 (23999 - offset24000 i) ∧
    ((stripped24000 k i e) 3 : ℤ) ≤ 4320
  rw [active_degree24000]
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, stripped24000,
    smul_eq_mul, Nat.mul_comm]
  simp only [removed24000, residualDegree24000] at *
  omega

private def encodeColumn24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    oldSpace (activeFlag24000 k i) :=
  ⟨monomial (stripped24000 k i e) 1,
    (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped_mem24000 k i e))⟩

private def encode24000 (k : ℕ) (i : BlockIndex24000) :
    BlockSpace24000 k i →ₗ[Geom] oldSpace (activeFlag24000 k i) :=
  (basisRestrictSupport Geom (blockExponents24000 k i)).constr Geom (encodeColumn24000 k i)

private theorem encode_basis24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    ((encode24000 k i (basisRestrictSupport Geom (blockExponents24000 k i) e)) : JetPoly) =
      monomial (stripped24000 k i e) 1 :=
  congrArg Subtype.val
    ((basisRestrictSupport Geom (blockExponents24000 k i)).constr_basis Geom (encodeColumn24000 k i) e)

local notation "T_loc" => (MvPolynomial.X (localT 3) : Local)
local notation "E_loc" => (MvPolynomial.X (localE 3) : Local)
private def jetVar24000 (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage24000 : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage24000 : Fin 4 → Local :=
  ![T_loc * E_loc, T_loc * jetVar24000 0, T_loc ^ 2 * jetVar24000 1, T_loc ^ 3 * jetVar24000 2]
private def originSubst24000 : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0

private theorem scaled_shear_zero24000 : bind₁ scaledImage24000 (shearImage 0) = valueImage24000 := by
  simp [shearImage, scaledImage24000, valueImage24000, unscaledLocalImage, localCorrection,
    Fin.sum_univ_three, jetVar24000]
  ring

private theorem scaled_shear_succ24000 (j : Fin 3) :
    bind₁ scaledImage24000 (shearImage j.succ) = T_loc ^ j.succ.val * jetVar24000 j := by
  fin_cases j <;> simp [shearImage, scaledImage24000]

private theorem bind_monomial_one24000 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)

private theorem origin_monomial24000 (e : SourceExponent) :
    originSubst24000 (monomial e 1) = T_loc ^ e none *
      (valueImage24000 ^ e (some 0) * (jetVar24000 0) ^ e (some 1) *
        (jetVar24000 1) ^ e (some 2) * (jetVar24000 2) ^ e (some 3)) := by
  rw [originSubst24000, unscaledLocalSubstitution, bind_monomial_one24000, Fintype.prod_option,
    Fin.prod_univ_four]
  change (C (0 : Geom) + T_loc) ^ e none *
    (valueImage24000 ^ e (some 0) * (jetVar24000 0) ^ e (some 1) *
      (jetVar24000 1) ^ e (some 2) * (jetVar24000 2) ^ e (some 3)) = _
  simp

private theorem stripped_monomial24000 (k : ℕ) (i : BlockIndex24000) (e : SourceExponent) :
    bind₁ scaledImage24000 (coordinateChange (monomial (stripped24000 k i e) 1)) =
    valueImage24000 ^ (e (some 0) - removed24000 k i) *
      (T_loc * jetVar24000 0) ^ e (some 1) * (T_loc ^ 2 * jetVar24000 1) ^ e (some 2) *
      (T_loc ^ 3 * jetVar24000 2) ^ e (some 3) := by
  rw [coordinateChange, bind₁_bind₁, bind_monomial_one24000, Fin.prod_univ_four]
  have h1 := scaled_shear_succ24000 (0 : Fin 3)
  have h2 := scaled_shear_succ24000 (1 : Fin 3)
  have h3 := scaled_shear_succ24000 (2 : Fin 3)
  change bind₁ scaledImage24000 (shearImage 1) = T_loc ^ 1 * jetVar24000 0 at h1
  change bind₁ scaledImage24000 (shearImage 2) = T_loc ^ 2 * jetVar24000 1 at h2
  change bind₁ scaledImage24000 (shearImage 3) = T_loc ^ 3 * jetVar24000 2 at h3
  simp [scaled_shear_zero24000, h1, h2, h3, stripped24000]

private theorem shifted_origin_monomial24000 (k : ℕ) (i : BlockIndex24000) (e : blockExponents24000 k i) :
    T_loc ^ (-offset24000 i).toNat * originSubst24000 (monomial e.val 1) =
    T_loc ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
      bind₁ scaledImage24000 (coordinateChange (monomial (stripped24000 k i e) 1)) := by
  have hx := e.property.1.2.2.2
  rw [source_index24000] at hx
  have ht : (-offset24000 i).toNat + e.val none =
      (offset24000 i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
  have ha : removed24000 k i + (e.val (some 0) - removed24000 k i) = e.val (some 0) := by
    have := removed_le24000 k i e; omega
  have hT : T_loc ^ (-offset24000 i).toNat * T_loc ^ e.val none =
      T_loc ^ (offset24000 i).toNat * T_loc ^ e.val (some 1) * T_loc ^ (2 * e.val (some 2)) *
        T_loc ^ (3 * e.val (some 3)) := by
    simpa only [pow_add] using congrArg (T_loc ^ ·) ht
  have hA : valueImage24000 ^ e.val (some 0) =
      valueImage24000 ^ removed24000 k i * valueImage24000 ^ (e.val (some 0) - removed24000 k i) := by
    rw [← pow_add, ha]
  rw [origin_monomial24000, stripped_monomial24000]
  simp only [mul_pow, ← pow_mul]
  calc
    _ = (T_loc ^ (-offset24000 i).toNat * T_loc ^ e.val none) *
        (valueImage24000 ^ e.val (some 0) * (jetVar24000 0) ^ e.val (some 1) *
          (jetVar24000 1) ^ e.val (some 2) * (jetVar24000 2) ^ e.val (some 3)) := by ring
    _ = _ := by rw [hT, hA]; ring

private theorem shifted_origin24000 (k : ℕ) (i : BlockIndex24000) (p : BlockSpace24000 k i) :
    T_loc ^ (-offset24000 i).toNat * originSubst24000 (p : SourcePolynomial) =
    T_loc ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
      bind₁ scaledImage24000 (coordinateChange ((encode24000 k i p : oldSpace (activeFlag24000 k i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom (T_loc ^ (-offset24000 i).toNat)).comp
    (originSubst24000.toLinearMap.comp (BlockSpace24000 k i).subtype)
  let r := (LinearMap.mulLeft Geom (T_loc ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i)).comp
    ((bind₁ scaledImage24000).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((oldSpace (activeFlag24000 k i)).subtype.comp (encode24000 k i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents24000 k i)).ext
    intro e
    change T_loc ^ (-offset24000 i).toNat *
      originSubst24000 (↑(basisRestrictSupport Geom (blockExponents24000 k i) e) : SourcePolynomial) =
      T_loc ^ (offset24000 i).toNat * valueImage24000 ^ removed24000 k i *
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
    T_loc ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
  simpa using pow_mem_restrictWeightedOrder
    (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
private theorem scaled_image_order24000 (j : Fin 4) :
    scaledImage24000 j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight24000 j) := by
  have hY (k : Fin 3) : jetVar24000 k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
  have hE : E_loc ∈ restrictWeightedOrder (localContactWeight 3) 3 :=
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
    (h : T_loc ^ n * p ∈ restrictWeightedOrder (localContactWeight 3) (m + n)) :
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
    LinearMap.ker ((flagContact (activeFlag24000 k i)).comp (encode24000 k i)) ≤
      LinearMap.ker (originBlock24000 k i) := by
  intro p hp
  let q : oldSpace (activeFlag24000 k i) := encode24000 k i p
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
  have hbound : 24000 + (-offset24000 i).toNat ≤
      (offset24000 i).toNat + removed24000 k i + (cut + residualDegree24000 k i) := by
    change 24000 + (-offset24000 i).toNat ≤ (offset24000 i).toNat + removed24000 k i +
      ((24000 - (i.1.val : ℤ) - offset24000 i).toNat + residualDegree24000 k i)
    simp only [removed24000, residualDegree24000]
    omega
  have hshift : T_loc ^ (-offset24000 i).toNat * originSubst24000 (p : SourcePolynomial) ∈
      restrictWeightedOrder (localContactWeight 3) (24000 + (-offset24000 i).toNat) := by
    rw [shifted_origin24000]
    exact restrictWeightedOrder_anti _ hbound hprod
  apply LinearMap.mem_ker.mpr
  change weightedTruncation (localContactWeight 3) 24000 (originSubst24000 (p : SourcePolynomial)) = 0
  exact (weightedTruncation_eq_zero_iff _ _ _).mpr (order_of_t_power_mul24000 hshift)

theorem origin_block_rank24000 (k : ℕ) (i : BlockIndex24000) :
    Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
      Module.finrank Geom (LinearMap.range (flagContact (activeFlag24000 k i))) := by
  let f := (flagContact (activeFlag24000 k i)).comp (encode24000 k i)
  have hker := Submodule.finrank_mono (kernel_le24000 k i)
  change Module.finrank Geom (LinearMap.ker f) ≤
    Module.finrank Geom (LinearMap.ker (originBlock24000 k i)) at hker
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock24000 k i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem taper_active_range_le24000 (k : ℕ) (i : BlockIndex24000) :
    LinearMap.range (flagContact (activeFlag24000 k i)) ≤
      LinearMap.range (flagContact (initialFlag24000 k i)) := by
  rintro _ ⟨p, rfl⟩
  refine ⟨⟨p.1, ?_⟩, rfl⟩
  intro e he
  obtain ⟨hgrade, hlow, hupp, hcap⟩ := p.2 he
  exact ⟨hgrade, hlow, hupp.trans (min_le_left _ _), hcap⟩

def bound24000 (k : ℕ) (i : BlockIndex24000) (power : Fin 11 → ℕ) : ℕ :=
  let F := initialFlag24000 k i
  if F.order ≤ 0 then 0 else
    let active := oldCount (activeFlag24000 k i)
    let lower := max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))
    (min active (oldCount F - lower)).toNat

theorem origin_block_rank_bound24000 (k : ℕ)
    (h2 : K1_13_2_2.c2) (h3 : K1_13_2_2.c3) (h4 : K1_13_2_2.c4) (h5 : K1_13_2_2.c5)
    (i : BlockIndex24000) (power : Fin 11 → ℕ) :
    Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤ bound24000 k i power := by
  let F := initialFlag24000 k i
  let A := activeFlag24000 k i
  have hOrigin := origin_block_rank24000 k i
  change Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
    Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  by_cases ho : F.order ≤ 0
  · have hz := rank_zero_of_order_nonpos A (show A.order ≤ 0 from ho)
    have h := hOrigin.trans (le_of_eq hz)
    have horder : (initialFlag24000 k i).order ≤ 0 := ho
    simpa [bound24000, horder] using h
  have hActive := (flagContact A).finrank_range_le
  rw [finrank_oldSpace] at hActive
  have hCols := h3 h2
  have hRows := h4 h2
  have hKernel0 := lower_le_kernel F (hCols F) (hRows F)
  have hKernel1 := lower_le_kernel (residualFlag F power)
    (hCols (residualFlag F power)) (hRows (residualFlag F power))
  obtain ⟨f, hf⟩ := h5 F power
  have hInj := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hRank := Submodule.finrank_mono (taper_active_range_le24000 k i)
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  have hActiveCols := hCols A
  have hbound :
      (Module.finrank Geom (LinearMap.range (originBlock24000 k i)) : ℤ) ≤
      min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power)))) := by
    apply le_min
    · omega
    · have hMax :
          max 0 (max (kernelLower F) (kernelLower (residualFlag F power))) ≤
            (Module.finrank Geom (LinearMap.ker (flagContact F)) : ℤ) :=
        max_le (Int.natCast_nonneg _) (max_le hKernel0 (by omega))
      omega
  unfold bound24000
  change Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
    (if F.order ≤ 0 then 0 else
      (min (oldCount A)
        (oldCount F - max 0 (max (kernelLower F) (kernelLower (residualFlag F power))))).toNat)
  rw [ite_eq_right ho]
  omega

def differentiated24000 : JetVariable 3 → ℕ := fun v => v.elim 0 (fun j => if j = 0 then 0 else 1)

def Eligible24000 (cap : ℕ → ℕ) (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 32160 ∧ e.weight jetDerivativeWeight ≤ 13920 ∧
    e.weight topWeight ≤ 4320 ∧ e.weight differentiated24000 ≤ cap (e.weight jetDegreeWeight)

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
  exact ⟨hgrade.trans he.1, preserve he.2.1 a ha, preserve he.2.2.1 a ha,
    (preserve he.2.2.2 a ha).trans (hc hgrade)⟩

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
    Module.finrank Geom (LinearMap.range ((localConstraintAt 24000 x y).domRestrict (space24000 cap))) ≤
      ∑ i : BlockIndex24000, budget i := by
  let ranges : BlockIndex24000 → Submodule Geom Local :=
    fun i => LinearMap.range (originBlock24000 (cap i.1.val) i)
  have (i : BlockIndex24000) : Module.Finite Geom (ranges i) := by dsimp only [ranges]; infer_instance
  refine finrank_of_column_cover24000 { e | Eligible24000 cap e }
    (localConstraintAt 24000 0 0) (localConstraintAt 24000 x y) (globalPointTranslation x y)
    (fun Q hQ => translate24000 hc x y ⟨Q, hQ⟩)
    (fun Q => localConstraintAt_eq_zero_globalPointTranslation x y Q)
    ranges budget ?_ hbudget
  intro e he c
  by_cases hx : e none < 24000
  · have he' : Eligible24000 cap e := he
    let grade := e.weight jetDegreeWeight
    let idx := e.weight jetDerivativeWeight
    have hb : grade ≤ 32160 := he'.1
    have hj : idx ≤ 13920 := he'.2.1
    let i : BlockIndex24000 := (⟨grade, by omega⟩, ⟨e none + (13920 - idx), by omega⟩)
    have hw := weight_le_add_mul_totalJetDegree 133415 e
    change e.weight (differentialWeight 133415) ≤ e none + 133415 * grade at hw
    have hold : SourceEligible24000 e := ⟨hb, hj, he'.2.2.1, by omega⟩
    have hi : e ∈ blockExponents24000 (cap i.1.val) i := by
      refine ⟨⟨hold, hx, rfl, ?_⟩, ?_⟩
      · change (e none : ℤ) - idx = ((e none + (13920 - idx) : ℕ) : ℤ) - 13920
        omega
      · simpa only [← differentiated24000_eq] using he'.2.2.2
    have hm : monomial e c ∈ BlockSpace24000 (cap i.1.val) i :=
      (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)
    exact Or.inr ⟨i, ⟨⟨_, hm⟩, rfl⟩⟩
  · refine Or.inl ?_
    have hge : 24000 ≤ e none := Nat.le_of_not_gt hx
    change weightedTruncation (localContactWeight 3) 24000 (originSubst24000 (monomial e c)) = 0
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    have hmon : monomial e c = C c * monomial e 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hmon, map_mul, origin_monomial24000]
    have hT : T_loc ^ e none ∈ restrictWeightedOrder (localContactWeight 3) 24000 :=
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

/-! ### 4-Pivot Plateau Optimizer (`src0, src3, src6, src7`) at `J = 13920, T = 4320` -/

namespace PivotOpt24000
open K1_13 (Geom)
open K1_13_1_1 (Form bandSpace backShift targetOrder)
open AnchorPivot82180 (E mon poly Term sound_monomial src0 src3 src6 src7 spec0 spec3 spec6 spec7 independent)
open K1_13_2 K1_13_2_2 MvPolynomial
open scoped BigOperators

/-- Monomial ordering key for `J = 13920` (`M = 13921`, `M² = 193,794,241`). -/
def key (e : E) : ℕ :=
  581382723 * e.a + 387588482 * e.b + 193794242 * e.c + 13921 * e.f

noncomputable def encode : Form →ₐ[Geom] Polynomial Geom :=
  aeval (fun i => (Polynomial.X : Polynomial Geom) ^ (![581382723, 387588482, 193794242, 13921] i : ℕ))

private theorem encode_mon (e : E) : encode (mon e) = Polynomial.X ^ key e := by
  simp [mon, encode, key, ← pow_mul, ← pow_add]

private theorem degree_le (xs : List Term) (v : ℕ)
    (h : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly xs)).degree ≤ (v : ℕ) := by
  induction xs with
  | nil => simp [poly]
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hp, hr⟩ := h
    rw [poly, map_add, map_zsmul, encode_mon]
    apply Polynomial.degree_add_le_of_degree_le _ (ih hr)
    rw [← Int.cast_smul_eq_zsmul (R := Geom)]
    exact (Polynomial.degree_smul_le _ _).trans ((Polynomial.degree_X_pow_le _).trans
      (WithBot.coe_le_coe.mpr (of_decide_eq_true hp)))

private theorem leading {e : E} {v : ℕ} (xs : List Term) (h : v < key e)
    (ht : xs.all (fun t => decide (key t.2 ≤ v)) = true) :
    (encode (poly ((1, e) :: xs))).degree = (key e : ℕ) := by
  rw [poly, one_zsmul, map_add, encode_mon, Polynomial.degree_add_eq_left_of_degree_lt,
    Polynomial.degree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact (degree_le xs _ ht).trans_lt (WithBot.coe_lt_coe.mpr h)

private theorem leading0 : (encode (poly src0)).degree = (key ⟨1, 0, 0, 0⟩ : ℕ) := by
  unfold src0; exact leading _ (v := key ⟨0, 1, 0, 0⟩) (by decide) (by decide)
private theorem leading3 : (encode (poly src3)).degree = (key ⟨1, 1, 0, 0⟩ : ℕ) := by
  unfold src3; exact leading _ (v := key ⟨1, 0, 1, 0⟩) (by decide) (by decide)
private theorem leading6 : (encode (poly src6)).degree = (key ⟨2, 0, 1, 0⟩ : ℕ) := by
  unfold src6; exact leading _ (v := key ⟨1, 2, 0, 0⟩) (by decide) (by decide)
private theorem leading7 : (encode (poly src7)).degree = (key ⟨1, 3, 0, 0⟩ : ℕ) := by
  unfold src7; exact leading _ (v := key ⟨2, 1, 0, 1⟩) (by decide) (by decide)

structure Triple where
  b : ℕ
  c : ℕ
  f : ℕ
  deriving DecidableEq

def Triple.index (p : Triple) : ℕ := p.b + 2 * p.c + 3 * p.f
def Triple.exponent (p : Triple) : E := ⟨13920 - p.b - p.c - p.f, p.b, p.c, p.f⟩
def Triple.room (p : Triple) : ℕ := 13920 - p.index

structure Groups where
  fourth : ℕ
  first : ℕ
  second : ℕ

def Groups.width (g : Groups) : ℕ := g.fourth + g.first + g.second
def Groups.gain (g : Groups) : ℕ := 2 * g.fourth + g.first + g.second

def Triple.gainAt (p : Triple) (q : ℕ) : ℕ :=
  min (p.room + q) (min (p.b + p.c - q) (p.b + (4320 - p.f) - 2 * q))

def Triple.fourthCap (p : Triple) : ℕ := min (min (p.b / 3) p.room) (4320 - p.f)

def Triple.floorChoice (p : Triple) : ℕ :=
  min p.fourthCap (min ((p.b + p.c - p.room) / 2) ((p.b + (4320 - p.f) - p.room) / 3))

def Triple.packet (p : Triple) : Groups :=
  let q := p.floorChoice
  let first := min (p.room - q) (p.b - 3 * q)
  ⟨q, first, min (min p.c (p.room - q - first)) (4320 - p.f - q)⟩

def Triple.contact (p : Triple) : ℕ := p.c + 2 * p.f + p.room + p.packet.gain

private theorem floorChoice_le (p : Triple) : p.floorChoice ≤ p.fourthCap :=
  min_le_left _ _

theorem contact_eq_gain (p : Triple) :
    p.contact = p.c + 2 * p.f + p.room + p.gainAt p.floorChoice := by
  have h := floorChoice_le p
  rw [Triple.fourthCap] at h
  simp only [Triple.contact, Triple.packet, Groups.gain, Triple.gainAt]
  omega

private theorem packet_valid (p : Triple) :
    p.packet.width ≤ p.room ∧ 3 * p.packet.fourth + p.packet.first ≤ p.b ∧
      p.packet.second ≤ p.c ∧ p.packet.second + p.packet.fourth ≤ 4320 - p.f := by
  have h := floorChoice_le p
  simp only [Triple.fourthCap] at h
  simp only [Triple.packet, Groups.width]
  omega

private def linear (p : Triple) : ℕ := p.room - p.packet.width
private def remainder (p : Triple) : E :=
  let g := p.packet
  ⟨p.exponent.a - (linear p + g.fourth + g.first + 2 * g.second),
    p.b - (3 * g.fourth + g.first), p.c - g.second, p.f⟩

noncomputable def polynomial (p : Triple) : Form :=
  mon (remainder p) * poly src0 ^ linear p *
    poly src3 ^ p.packet.first * poly src6 ^ p.packet.second *
    poly src7 ^ p.packet.fourth

private theorem bot_nsmul (n k : ℕ) :
    k • (n : WithBot ℕ) = ((k * n : ℕ) : WithBot ℕ) := by
  have hn : k • n = k * n := rfl
  exact (WithBot.coe_nsmul n k).symm.trans (congrArg WithBot.some hn)

private theorem bot_add (n k : ℕ) :
    (n : WithBot ℕ) + (k : WithBot ℕ) = ((n + k : ℕ) : WithBot ℕ) := rfl

private theorem row_bounds (p : Triple) (h : p.index ≤ 13920) (hf : p.f ≤ 4320) :
    polynomial p ∈ bandSpace 13920 (p.index : ℤ) 13920 4320 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact := by
  obtain ⟨hu, hb, hc, ht⟩ := packet_valid p
  have hs := ((((sound_monomial (remainder p)).mul (spec0.pow (linear p))).mul
    (spec3.pow p.packet.first)).mul (spec6.pow p.packet.second)).mul
    (spec7.pow p.packet.fourth)
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have hTotal : p.exponent.a + p.b + p.c + p.f = 13920 := by
    simp only [Triple.exponent, Triple.index] at *; omega
  have ha : linear p + p.packet.fourth + p.packet.first + 2 * p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *; omega
  have helpDegree : (remainder p).deg + linear p + p.packet.first * 2 + p.packet.second * 3 +
      p.packet.fourth * 4 = 13920 := by
    simp only [remainder, E.deg]; omega
  have helpIndex : (remainder p).index + p.packet.first + 2 * p.packet.second +
      3 * p.packet.fourth = p.index := by
    simp only [remainder, E.index, Triple.index]; omega
  have helpTop : p.f + p.packet.second + p.packet.fourth ≤ 4320 := by
    simp only [Groups.width, Triple.room, Triple.index] at *; omega
  have helpUpper : (remainder p).index + linear p + 2 * p.packet.first + 3 * p.packet.second +
      4 * p.packet.fourth = 13920 := by
    simp only [Groups.width, Triple.room] at hp; omega
  have helpOrder : (remainder p).c + 2 * (remainder p).f + linear p +
      p.packet.first * 2 + p.packet.second * 3 + p.packet.fourth * 3 = p.contact := by
    simp only [remainder, Triple.contact, Groups.gain]
    unfold Groups.width at hp; omega
  have hd := hs.band
  simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
    AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
    AnchorPivot82180.data6, AnchorPivot82180.data7] at hd
  have he (f : Fin 4 →₀ ℕ) (hf : f ∈ (polynomial p).support) :=
    (mem_restrictSupport_iff Geom).mp hd hf
  refine ⟨(mem_restrictSupport_iff Geom).mpr ?_, ?_⟩
  · intro e helem
    obtain ⟨h0, h1, h2, h3⟩ := he e helem
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Nat.mul_comm] using (h0.trans (by omega))
    · omega
    · have := helpUpper; omega
    · exact h3.trans (by simpa [remainder, Nat.mul_comm] using helpTop)
  · have hContact := hs.contact
    simp only [AnchorPivot82180.Data.plus, AnchorPivot82180.Data.times,
      AnchorPivot82180.monoData, AnchorPivot82180.data0, AnchorPivot82180.data3,
      AnchorPivot82180.data6, AnchorPivot82180.data7] at hContact
    exact restrictWeightedOrder_anti _ (by omega) hContact

private theorem degree_products (A B C D E : Polynomial Geom) (k l m n a b c d e : ℕ)
    (hA : A.degree = (a : WithBot ℕ)) (hB : B.degree = (b : WithBot ℕ))
    (hC : C.degree = (c : WithBot ℕ)) (hD : D.degree = (d : WithBot ℕ))
    (hE : E.degree = (e : WithBot ℕ)) :
    (A * B ^ k * C ^ l * D ^ m * E ^ n).degree = ((a + k * b + l * c + m * d + n * e : ℕ) : WithBot ℕ) := by
  simp only [Polynomial.degree_mul, Polynomial.degree_pow, hA, hB, hC, hD, hE, bot_nsmul, bot_add]

private theorem row_key (p : Triple) (h : p.index ≤ 13920) :
    key (remainder p) + linear p * key ⟨1, 0, 0, 0⟩ +
      p.packet.first * key ⟨1, 1, 0, 0⟩ + p.packet.second * key ⟨2, 0, 1, 0⟩ +
      p.packet.fourth * key ⟨1, 3, 0, 0⟩ = key p.exponent := by
  obtain ⟨hu, hb, hc, ht⟩ := packet_valid p
  have hp : linear p + p.packet.width = p.room := by unfold linear; omega
  have ha : linear p + p.packet.fourth + p.packet.first + 2 * p.packet.second ≤ p.exponent.a := by
    simp only [Groups.width, Triple.exponent, Triple.room, Triple.index] at *; omega
  have hA : (remainder p).a + (linear p + p.packet.fourth + p.packet.first + 2 * p.packet.second) =
      p.exponent.a := Nat.sub_add_cancel ha
  have hB : (remainder p).b + (3 * p.packet.fourth + p.packet.first) =
      p.exponent.b := Nat.sub_add_cancel hb
  have hC : (remainder p).c + p.packet.second = p.exponent.c := Nat.sub_add_cancel hc
  have hF : p.exponent.f = (remainder p).f := rfl
  unfold key
  rw [← hA, ← hB, ← hC, hF]
  ring

private theorem row_degree (p : Triple) (h : p.index ≤ 13920) :
    (encode (polynomial p)).degree = (key p.exponent : ℕ) := by
  rw [polynomial, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  exact (degree_products _ _ _ _ _ (linear p) p.packet.first p.packet.second p.packet.fourth
    _ _ _ _ _ (by rw [encode_mon, Polynomial.degree_X_pow]) leading0 leading3 leading6 leading7).trans
      (congrArg (fun n : ℕ => (n : WithBot ℕ)) (row_key p h))

theorem row_sound (p : Triple) (h : p.index ≤ 13920) (hf : p.f ≤ 4320) :
    polynomial p ∈ bandSpace 13920 (p.index : ℤ) 13920 4320 ∧
      backShift (polynomial p) ∈ restrictWeightedOrder targetOrder p.contact ∧
      (encode (polynomial p)).degree = (key p.exponent : ℕ) :=
  ⟨(row_bounds p h hf).1, (row_bounds p h hf).2, row_degree p h⟩

theorem key_injective (p q : Triple) (hp : p.index ≤ 13920) (hq : q.index ≤ 13920)
    (h : key p.exponent = key q.exponent) : p = q := by
  have hform (r : Triple) (hr : r.index ≤ 13920) :
      key r.exponent = 193794241 * (41760 - r.index) + 13921 * r.f + r.c := by
    simp only [key, Triple.exponent, Triple.index] at *; omega
  rw [hform p hp, hform q hq] at h
  have hi : p.index = q.index := by unfold Triple.index at *; omega
  rw [hi] at h
  have hcf : p.c = q.c ∧ p.f = q.f := by unfold Triple.index at *; omega
  rcases p with ⟨pb, pc, pf⟩
  rcases q with ⟨qb, qc, qf⟩
  simp only [Triple.index] at hi
  simp only at hcf
  obtain ⟨rfl, rfl⟩ := hcf
  congr; omega

private def ofExp (e : JetExp) : Triple := ⟨e 1, e 2, e 3⟩

private theorem old_jet_index (e : JetExp) :
    e.weight oldWeight = (ofExp e).index := by
  simp [oldWeight, ofExp, Triple.index, Finsupp.weight_eq_sum, Fin.sum_univ_four, smul_eq_mul, mul_comm]

private theorem old_jet_degree (e : JetExp) :
    e.weight gradeWeight = e 0 + e 1 + e 2 + e 3 := by
  simp [gradeWeight, Finsupp.weight_eq_sum, Fin.sum_univ_four]

private theorem source_data {k : ℕ} {i : BlockIndex24000} (hs : residualDegree24000 k i = 13920)
    {e : JetExp} (he : e ∈ oldColumns (initialFlag24000 k i)) :
    (ofExp e).index ≤ 13920 ∧ -offset24000 i ≤ ((ofExp e).index : ℤ) ∧
      (e 0 + e 1 + e 2 + e 3 = 13920) ∧ (ofExp e).f ≤ 4320 := by
  obtain ⟨hgrade, hlo, hhi, hcap⟩ := mem_oldColumns.mp he
  rw [old_jet_index] at hlo hhi
  rw [old_jet_degree] at hgrade
  have hg : (initialFlag24000 k i).degree = 13920 := by
    change (residualDegree24000 k i : ℤ) = 13920; exact_mod_cast hs
  change ((ofExp e).index : ℤ) ≤ 13920 at hhi
  rw [hg] at hgrade
  push_cast at hgrade
  exact ⟨by omega, hlo, by omega, by
    change (e 3 : ℤ) ≤ 4320 at hcap; change e 3 ≤ 4320; exact_mod_cast hcap⟩

private theorem triple_injOn {k : ℕ} {i : BlockIndex24000} (hs : residualDegree24000 k i = 13920) :
    Set.InjOn ofExp (↑(oldColumns (initialFlag24000 k i)) : Set JetExp) := by
  intro e he f hf h
  have h1 := congrArg Triple.b h
  have h2 := congrArg Triple.c h
  have h3 := congrArg Triple.f h
  simp only [ofExp] at h1 h2 h3
  have hd : e 0 + e 1 + e 2 + e 3 = 13920 := (source_data hs he).2.2.1
  have hdf : f 0 + f 1 + f 2 + f 3 = 13920 := (source_data hs hf).2.2.1
  ext j; fin_cases j
  · change e 0 = f 0; omega
  · exact h1
  · exact h2
  · exact h3

private def good (k : ℕ) (i : BlockIndex24000) (e : JetExp) : Prop :=
  (initialFlag24000 k i).order.toNat ≤ (ofExp e).contact

private instance (k : ℕ) (i : BlockIndex24000) (e : JetExp) : Decidable (good k i e) := by
  unfold good; infer_instance

private theorem good_kernel {k : ℕ} {i : BlockIndex24000} (hs : residualDegree24000 k i = 13920)
    (e : ↑((oldColumns (initialFlag24000 k i)).filter (good k i))) :
    ∃ w : LinearMap.ker (flagContact (initialFlag24000 k i)),
      (encode (w.val : Form)).degree = (key (ofExp e).exponent : ℕ) := by
  obtain ⟨he, hg⟩ := Finset.mem_filter.mp e.property
  let p := ofExp e
  obtain ⟨hi, hl, _, hf⟩ := source_data hs he
  obtain ⟨hBand, hContact, hKey⟩ := row_sound p hi hf
  have hOld : polynomial p ∈ oldSpace (initialFlag24000 k i) := by
    intro e' he'
    have h := (mem_restrictSupport_iff Geom).mp hBand he'
    change K1_13_1_1.BandExponent 13920 p.index 13920 4320 e' at h
    obtain ⟨hd, hlow, hupp, ht⟩ := h
    refine ⟨?_, hl.trans hlow, hupp, ?_⟩
    · have hweight : gradeWeight = (fun _ : Fin 4 => (1 : ℕ)) := rfl
      have hg' : (initialFlag24000 k i).degree = 13920 := by
        change (residualDegree24000 k i : ℤ) = 13920; exact_mod_cast hs
      rw [hweight, ← Finsupp.degree_eq_weight_one, hg']
      exact_mod_cast hd
    · change (e' 3 : ℤ) ≤ 4320; exact_mod_cast ht
  let q : oldSpace (initialFlag24000 k i) := ⟨polynomial p, hOld⟩
  have hz : q ∈ LinearMap.ker (flagContact (initialFlag24000 k i)) := by
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    exact restrictWeightedOrder_anti _ hg hContact
  exact ⟨⟨q, hz⟩, hKey⟩

private theorem rank_le_bad {k : ℕ} (i : BlockIndex24000) (hs : residualDegree24000 k i = 13920) :
    Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤
      ((oldColumns (initialFlag24000 k i)).filter (fun e => ¬ good k i e)).card := by
  classical
  let S := (oldColumns (initialFlag24000 k i)).filter (good k i)
  let w : S → LinearMap.ker (flagContact (initialFlag24000 k i)) :=
    fun e => Classical.choose (good_kernel hs e)
  let L : LinearMap.ker (flagContact (initialFlag24000 k i)) →ₗ[Geom] Polynomial Geom :=
    encode.toLinearMap.comp ((oldSpace (initialFlag24000 k i)).subtype.comp (LinearMap.ker _).subtype)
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
  have hnull := (flagContact (initialFlag24000 k i)).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hnull
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := oldColumns (initialFlag24000 k i)) (good k i)
  have hbound := (origin_block_rank24000 k i).trans (Submodule.finrank_mono (taper_active_range_le24000 k i))
  change S.card ≤ _ at hdim
  change S.card + _ = _ at hpartition
  omega

abbrev Column := Fin 4321 × Fin 6961 × Fin 13921

def columnPoint (q : Column) : Triple := ⟨q.2.2.val, q.2.1.val, q.1.val⟩

private def slot (p : Triple) (h : p.index ≤ 13920) (hf : p.f ≤ 4320) : Column :=
  ⟨⟨p.f, by omega⟩, ⟨p.c, by unfold Triple.index at h; omega⟩, ⟨p.b, by unfold Triple.index at h; omega⟩⟩

private theorem slot_inv (p : Triple) (h : p.index ≤ 13920) (hf : p.f ≤ 4320) :
    columnPoint (slot p h hf) = p := by
  cases p; rfl

def pays (k : ℕ) (i : BlockIndex24000) (q : Column) : Prop :=
  let p := columnPoint q
  p.index ≤ 13920 ∧ -offset24000 i ≤ (p.index : ℤ) ∧ p.contact < (initialFlag24000 k i).order.toNat

instance (k : ℕ) (i : BlockIndex24000) (q : Column) : Decidable (pays k i q) := by
  unfold pays; infer_instance

def charge (k : ℕ) (i : BlockIndex24000) (q : Column) : ℕ := if pays k i q then 1 else 0

set_option backward.isDefEq.respectTransparency false in
theorem block_le_charge {k : ℕ} (i : BlockIndex24000) (hs : residualDegree24000 k i = 13920) :
    Module.finrank Geom (LinearMap.range (originBlock24000 k i)) ≤ ∑ q, charge k i q := by
  classical
  let f : JetExp → Column := fun e =>
    if hp : (ofExp e).index ≤ 13920 ∧ (ofExp e).f ≤ 4320 then slot (ofExp e) hp.1 hp.2 else default
  let S : Finset JetExp := (oldColumns (initialFlag24000 k i)).filter (fun e => ¬ good k i e)
  let T : Finset Column := Finset.univ.filter (pays k i)
  have hT : (∑ q, charge k i q) = T.card := by
    unfold charge T; rw [Finset.sum_boole]; rfl
  rw [hT]
  refine (rank_le_bad i hs).trans (Finset.card_le_card_of_injOn (s := S) (t := T) f ?_ ?_)
  · intro e he
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp (show e ∈ S from he)
    obtain ⟨hi, hl, _, hf⟩ := source_data hs hm
    unfold f
    rw [dite_eq_left (show (ofExp e).index ≤ 13920 ∧ (ofExp e).f ≤ 4320 from ⟨hi, hf⟩)]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold pays; rw [slot_inv]
    exact ⟨hi, hl, lt_of_not_ge hbad⟩
  · intro e he q hq h
    have hem := (Finset.mem_filter.mp (show e ∈ S from he)).1
    have hqm := (Finset.mem_filter.mp (show q ∈ S from hq)).1
    have hei : (ofExp e).index ≤ 13920 ∧ (ofExp e).f ≤ 4320 :=
      ⟨(source_data hs hem).1, (source_data hs hem).2.2.2⟩
    have hqi : (ofExp q).index ≤ 13920 ∧ (ofExp q).f ≤ 4320 :=
      ⟨(source_data hs hqm).1, (source_data hs hqm).2.2.2⟩
    simp only [f, dite_eq_left hei, dite_eq_left hqi] at h
    have heq := congrArg columnPoint h
    rw [slot_inv, slot_inv] at heq
    exact triple_injOn hs hem hqm heq

end PivotOpt24000

open K1_13 (Geom)
open PolynomialDifferential ReedSolomon.HiddenDerivative
open K1_13_2_3 (Powers)

def power24000 (i : BlockIndex24000) : Fin 11 → ℕ :=
  let d := residualDegree24000 (cap24000 i.1.val) i
  let p := if 28800 ≤ i.1.val then min d (24000 + d - (i.1.val + 4 * i.2.val)) else 0
  (⟨p, 0, 0⟩ : Powers).expand

def plateau24000 (i : BlockIndex24000) : Prop := 13920 ≤ i.1.val ∧ i.1.val < 28800

instance (i : BlockIndex24000) : Decidable (plateau24000 i) := by unfold plateau24000; infer_instance

theorem residualDegree_eq_J_of_plateau {i : BlockIndex24000} (hp : plateau24000 i) :
    residualDegree24000 (cap24000 i.1.val) i = 13920 := by
  unfold residualDegree24000 cap24000 plateau24000 at *
  simp only [hp.2, ite_true]; omega

def debit24000 (i : BlockIndex24000) : ℕ :=
  let k := cap24000 i.1.val
  if plateau24000 i then ∑ q, PivotOpt24000.charge k i q
  else bound24000 k i (power24000 i)

theorem block_rank24000 (i : BlockIndex24000) :
    Module.finrank Geom (LinearMap.range (originBlock24000 (cap24000 i.1.val) i)) ≤ debit24000 i := by
  unfold debit24000
  split
  · rename_i hp
    exact PivotOpt24000.block_le_charge i (residualDegree_eq_J_of_plateau hp)
  · exact origin_block_rank_bound24000 (cap24000 i.1.val) K1_13_2_2_2.proof
      K1_13_2_2_3.proof K1_13_2_2_4.proof K1_13_2_2_5.proof i (power24000 i)

theorem local_rank24000 (x y : Geom) :
    Module.finrank Geom (LinearMap.range
      ((localConstraintAt 24000 x y).domRestrict (space24000 cap24000))) ≤
      ∑ i : BlockIndex24000, debit24000 i :=
  rank_le_of_blocks24000 cap24000_antitone x y debit24000 block_rank24000

end TaperAndPivot

/-! ## Section 2: Ambient Dimension & Exact Moments (`symCount24000`, `sumQ24000`, `sumIdx24000`) -/

section AmbientAndMoments

noncomputable section

open K1_13 (Geom)
open K1_13_2 (SourceExponent SourcePolynomial topWeight cumulative cappedCount)
open K1_13_2_2 (JetExp oldWeight gradeWeight cumulativeColumns)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial Finset
open scoped BigOperators

def gradeCap24000 (q : ℕ) : ℕ := min q (cap24000 q)

private theorem memBand24000 {d u t : ℤ} {e : JetExp} :
    e ∈ cappedColumns d u t ↔
      (e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u ∧ (e 3 : ℤ) ≤ t := by
  rw [mem_cappedColumns, K1_13_2_2.mem_cumulativeColumns]
  change (((e.weight gradeWeight : ℤ) = d ∧ (e.weight oldWeight : ℤ) ≤ u) ∧
    (e 3 : ℤ) ≤ t) ↔ _
  exact and_assoc

def SourceEligibleAD (A D : ℕ) (e : SourceExponent) : Prop :=
  Eligible24000 cap24000 e ∧ e.weight (differentialWeight D) ≤ 24000 * A - 1

def exponents24000 (A D : ℕ) : Set SourceExponent := { e | SourceEligibleAD A D e }

theorem finite_exponents24000 (A D : ℕ) (hD : 3 < D) : (exponents24000 A D).Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) D) ?_
    (24000 * A - 1)).subset (fun e he => he.2)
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

private abbrev vectors24000 := Σ _ : ℕ, Σ _ : JetExp, ℕ

private def width24000 (A D q : ℕ) (m : JetExp) : ℕ :=
  24000 * A + m.weight oldWeight - D * q

private def tuples24000 (A D : ℕ) : Finset vectors24000 :=
  (range 32161).sigma fun q =>
    (cappedColumns (gradeCap24000 q) 13920 4320).sigma fun m => range (width24000 A D q m)

private def jetOf24000 (e : SourceExponent) : JetExp := e.some
private def jetCount24000 (e : SourceExponent) : ℕ := e.weight jetDegreeWeight
private def fill24000 (q : ℕ) (m : JetExp) : JetExp := m + Finsupp.single 0 (q - gradeCap24000 q)
private def trim24000 (q : ℕ) (m : JetExp) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![m 0 - (q - gradeCap24000 q), m 1, m 2, m 3]
private def encodeVec (u : vectors24000) : SourceExponent := (fill24000 u.1 u.2.1).optionElim u.2.2
private def decodeVec (e : SourceExponent) : vectors24000 :=
  ⟨jetCount24000 e, trim24000 (jetCount24000 e) (jetOf24000 e), e none⟩

private theorem sumCount24000 (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]
private theorem sumIndex24000 (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]
private theorem sumDiff24000 (e : SourceExponent) :
    e.weight differentiated24000 = e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, differentiated24000]
private theorem sumTop24000 (e : SourceExponent) : e.weight topWeight = e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul]
private theorem sumOld24000 (m : JetExp) : m.weight oldWeight = m 1 + 2 * m 2 + 3 * m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, oldWeight, smul_eq_mul, Nat.mul_comm]
private theorem sumGrade24000 (m : JetExp) : m.weight gradeWeight = m 0 + m 1 + m 2 + m 3 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, smul_eq_mul]

private theorem weight_add24000 (D : ℕ) (hD : 3 < D) (e : SourceExponent) :
    e.weight (differentialWeight D) + e.weight jetDerivativeWeight =
      e none + D * (e.weight jetDegreeWeight) := by
  rw [sumIndex24000, sumCount24000]
  have hs (j a : ℕ) (hj : j ≤ D) : (D - j) * a + j * a = D * a := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, differentialWeight, smul_eq_mul, Nat.mul_one]
  rw [Fin.sum_univ_four]
  change e none + (e (some 0) * D + e (some 1) * (D - 1) + e (some 2) * (D - 2) +
    e (some 3) * (D - 3)) + (e (some 1) + 2 * e (some 2) + 3 * e (some 3)) =
      e none + D * (e (some 0) + e (some 1) + e (some 2) + e (some 3))
  rw [Nat.mul_comm (e (some 0)) D, Nat.mul_comm (e (some 1)) (D - 1), Nat.mul_comm (e (some 2)) (D - 2),
    Nat.mul_comm (e (some 3)) (D - 3)]
  simp only [Nat.mul_add]
  have h₁ := hs 1 (e (some 1)) (by omega)
  have h₂ := hs 2 (e (some 2)) (by omega)
  have h₃ := hs 3 (e (some 3)) (by omega)
  omega

private theorem eligible_iff24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent) :
    SourceEligibleAD A D e ↔
      e.weight jetDegreeWeight ≤ 32160 ∧ e.weight jetDerivativeWeight ≤ 13920 ∧
      e (some 3) ≤ 4320 ∧ e.weight differentiated24000 ≤ cap24000 (e.weight jetDegreeWeight) ∧
      e none < 24000 * A + e.weight jetDerivativeWeight - D * (e.weight jetDegreeWeight) := by
  unfold SourceEligibleAD Eligible24000
  have hw := weight_add24000 D hD e
  have hj := sumIndex24000 e
  have ht := sumTop24000 e
  omega

private theorem fill_succ24000 (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    fill24000 q m i = m i := by simp [fill24000, Finsupp.single_eq_of_ne hi]
private theorem fill_zero24000 (q : ℕ) (m : JetExp) :
    fill24000 q m 0 = m 0 + (q - gradeCap24000 q) := by simp [fill24000]
private theorem trim_succ24000 (q : ℕ) (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    trim24000 q m i = m i := by fin_cases i <;> simp_all [trim24000]
private theorem trim_zero24000 (q : ℕ) (m : JetExp) :
    trim24000 q m 0 = m 0 - (q - gradeCap24000 q) := by simp [trim24000]
private theorem jetOf_some24000 (e : SourceExponent) (i : Fin 4) : jetOf24000 e i = e (some i) := rfl
private theorem encode_some24000 (u : vectors24000) (i : Fin 4) :
    encodeVec u (some i) = fill24000 u.1 u.2.1 i := by simp [encodeVec]
private theorem encode_none24000 (u : vectors24000) : encodeVec u none = u.2.2 := by simp [encodeVec]

private theorem encode_grade24000 (q : ℕ) (m : JetExp) (x : ℕ)
    (hm : m.weight gradeWeight = gradeCap24000 q) :
    (encodeVec ⟨q, m, x⟩).weight jetDegreeWeight = q := by
  rw [sumGrade24000] at hm
  rw [sumCount24000, encode_some24000, encode_some24000, encode_some24000, encode_some24000,
    fill_zero24000, fill_succ24000 _ _ 1 (by decide), fill_succ24000 _ _ 2 (by decide),
    fill_succ24000 _ _ 3 (by decide)]
  change (m 0 + (q - gradeCap24000 q)) + m 1 + m 2 + m 3 = q
  have hq : gradeCap24000 q ≤ q := min_le_left _ _
  omega

private theorem encode_index24000 (q : ℕ) (m : JetExp) (x : ℕ) :
    (encodeVec ⟨q, m, x⟩).weight jetDerivativeWeight = m.weight oldWeight := by
  rw [sumIndex24000, sumOld24000, encode_some24000, encode_some24000, encode_some24000,
    fill_succ24000 _ _ 1 (by decide), fill_succ24000 _ _ 2 (by decide), fill_succ24000 _ _ 3 (by decide)]

private theorem decode_mem24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (e : SourceExponent)
    (he : e ∈ columns24000 A D hD) : decodeVec e ∈ tuples24000 A D := by
  have he' : SourceEligibleAD A D e := by
    change e ∈ exponents24000 A D; simpa only [columns24000, Set.Finite.mem_toFinset] using he
  obtain ⟨hq, hj, ht, hd, hx⟩ := (eligible_iff24000 A D hA hD e).mp he'
  let q := jetCount24000 e
  let m := trim24000 q (jetOf24000 e)
  change ⟨q, m, e none⟩ ∈ tuples24000 A D
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap24000 q := by
    rw [sumDiff24000] at hd; have h := sumCount24000 e
    exact le_min (by unfold q jetCount24000; omega) hd
  have hdeg : m.weight gradeWeight = gradeCap24000 q := by
    rw [sumGrade24000, show m = trim24000 q (jetOf24000 e) by rfl, trim_zero24000,
      trim_succ24000 _ _ 1 (by decide), trim_succ24000 _ _ 2 (by decide), trim_succ24000 _ _ 3 (by decide)]
    simp only [jetOf_some24000]
    have h := sumCount24000 e; change q = _ at h
    have hcap : gradeCap24000 q ≤ q := min_le_left _ _; omega
  have hidx : m.weight oldWeight = e.weight jetDerivativeWeight := by
    rw [sumOld24000, sumIndex24000, show m = trim24000 q (jetOf24000 e) by rfl,
      trim_succ24000 _ _ 1 (by decide), trim_succ24000 _ _ 2 (by decide), trim_succ24000 _ _ 3 (by decide)]
    simp only [jetOf_some24000]
  refine mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq), mem_sigma.mpr ⟨?_, ?_⟩⟩
  · exact memBand24000.mpr ⟨by exact_mod_cast hdeg, by exact_mod_cast hidx.trans_le hj, by
      have htop : m 3 = e (some 3) := by simp [m, trim_succ24000 _ _ 3 (by decide), jetOf_some24000]
      rw [htop]; exact_mod_cast ht⟩
  · exact mem_range.mpr (by rwa [width24000, hidx])

private theorem encode_mem24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (u : vectors24000)
    (hu : u ∈ tuples24000 A D) : encodeVec u ∈ columns24000 A D hD := by
  obtain ⟨q, m, x⟩ := u
  obtain ⟨hq, hm, hx⟩ := by simpa only [tuples24000, mem_sigma, mem_range] using hu
  have hme := memBand24000.mp hm
  have hgrade : m.weight gradeWeight = gradeCap24000 q := by exact_mod_cast hme.1
  have hidx : m.weight oldWeight ≤ 13920 := by exact_mod_cast hme.2.1
  rw [columns24000, Set.Finite.mem_toFinset]
  change SourceEligibleAD A D (encodeVec ⟨q, m, x⟩)
  apply (eligible_iff24000 A D hA hD _).mpr
  rw [encode_grade24000 _ _ _ hgrade, encode_index24000, encode_none24000]
  refine ⟨by omega, hidx, ?_, ?_, hx⟩
  · rw [encode_some24000, fill_succ24000 _ _ 3 (by decide)]; exact_mod_cast hme.2.2
  · rw [sumDiff24000, encode_some24000, encode_some24000, encode_some24000,
      fill_succ24000 _ _ 1 (by decide), fill_succ24000 _ _ 2 (by decide), fill_succ24000 _ _ 3 (by decide)]
    rw [sumGrade24000] at hgrade
    have := min_le_right q (cap24000 q)
    unfold gradeCap24000 at hgrade
    change m 1 + m 2 + m 3 ≤ cap24000 q; omega

private theorem encode_decode24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D)
    (e : SourceExponent) (he : e ∈ columns24000 A D hD) : encodeVec (decodeVec e) = e := by
  have he' : SourceEligibleAD A D e := by
    change e ∈ exponents24000 A D; simpa only [columns24000, Set.Finite.mem_toFinset] using he
  obtain ⟨_, _, _, hd, _⟩ := (eligible_iff24000 A D hA hD e).mp he'
  have hv : e (some 1) + e (some 2) + e (some 3) ≤ gradeCap24000 (jetCount24000 e) := by
    rw [sumDiff24000] at hd; have h := sumCount24000 e
    exact le_min (by unfold jetCount24000; omega) hd
  ext v
  cases v with
  | none => rw [encode_none24000]; rfl
  | some i =>
    rw [encode_some24000]
    change fill24000 (jetCount24000 e) (trim24000 (jetCount24000 e) (jetOf24000 e)) i = _
    by_cases hi : i = 0
    · subst i
      rw [fill_zero24000, trim_zero24000, jetOf_some24000, Nat.sub_add_cancel]
      have h := sumCount24000 e; change jetCount24000 e = _ at h; omega
    · rw [fill_succ24000 _ _ _ hi, trim_succ24000 _ _ _ hi, jetOf_some24000]

private theorem decode_encode24000 (A D : ℕ) (u : vectors24000) (hu : u ∈ tuples24000 A D) :
    decodeVec (encodeVec u) = u := by
  obtain ⟨q, m, x⟩ := u
  obtain ⟨_, hm, _⟩ := by simpa only [tuples24000, mem_sigma, mem_range] using hu
  have hgrade : m.weight gradeWeight = gradeCap24000 q := by exact_mod_cast (memBand24000.mp hm).1
  have hq : jetCount24000 (encodeVec ⟨q, m, x⟩) = q := encode_grade24000 _ _ _ hgrade
  have hm' : trim24000 q (jetOf24000 (encodeVec ⟨q, m, x⟩)) = m := by
    ext i
    by_cases hi : i = 0
    · subst i; rw [trim_zero24000, jetOf_some24000, encode_some24000, fill_zero24000, Nat.add_sub_cancel]
    · rw [trim_succ24000 _ _ _ hi, jetOf_some24000, encode_some24000, fill_succ24000 _ _ _ hi]
  simp [decodeVec, hq, hm', encode_none24000]

theorem card_columns24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) :
    (columns24000 A D hD).card = (tuples24000 A D).card :=
  Finset.card_bij' (fun e _ => decodeVec e) (fun u _ => encodeVec u)
    (decode_mem24000 A D hA hD) (encode_mem24000 A D hA hD)
    (encode_decode24000 A D hA hD) (decode_encode24000 A D)

/-- Tapered `Row 4` jet exponent box `jetExponents24000` (`B=32160, J=13920, T=4320, q₀=28800`). -/
def jetExponents24000 : Set JetExp :=
  { m | m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
    m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight) }

theorem jetExponents24000_finite : jetExponents24000.Finite :=
  (Finsupp.finite_of_nat_weight_le gradeWeight (fun j => by simp [gradeWeight]) 32160).subset
    (fun _ h => h.1)

def jetColumns24000 : Finset JetExp := jetExponents24000_finite.toFinset

private def jetTuples24000 : Finset (Σ _ : ℕ, JetExp) :=
  (range 32161).sigma fun q => cappedColumns (gradeCap24000 q) 13920 4320

private theorem jet_mem_source_zero24000 (m : JetExp) :
    (m.optionElim 0) ∈ columns24000 1000000 4 (by decide) ↔ m ∈ jetExponents24000 := by
  rw [columns24000, Set.Finite.mem_toFinset]
  change SourceEligibleAD 1000000 4 (m.optionElim 0) ↔ _
  rw [eligible_iff24000 _ _ (by decide) (by decide), sumCount24000, sumIndex24000, sumDiff24000]
  simp only [Finsupp.optionElim_apply_some, Finsupp.optionElim_apply_none]
  change m 0 + m 1 + m 2 + m 3 ≤ 32160 ∧ m 1 + 2 * m 2 + 3 * m 3 ≤ 13920 ∧
      m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m 0 + m 1 + m 2 + m 3) ∧
      0 < 24000 * 1000000 + (m 1 + 2 * m 2 + 3 * m 3) - 4 * (m 0 + m 1 + m 2 + m 3) ↔
    m.weight gradeWeight ≤ 32160 ∧ m.weight oldWeight ≤ 13920 ∧
      m 3 ≤ 4320 ∧ m 1 + m 2 + m 3 ≤ cap24000 (m.weight gradeWeight)
  rw [sumGrade24000, sumOld24000]; omega

theorem jet_card_eq24000 :
    (jetColumns24000.card : ℤ) = ∑ q ∈ range 32161, cappedCount (gradeCap24000 q) 13920 4320 := by
  have h : jetColumns24000.card = jetTuples24000.card := by
    refine card_bij' (fun m _ => ⟨m.weight gradeWeight, trim24000 (m.weight gradeWeight) m⟩)
      (fun u _ => fill24000 u.1 u.2) ?_ ?_ ?_ ?_
    · intro m hm
      have hmem : m ∈ jetExponents24000 := by
        simpa only [jetColumns24000, Set.Finite.mem_toFinset] using hm
      have ht := decode_mem24000 1000000 4 (by decide) (by decide) (m.optionElim 0)
        ((jet_mem_source_zero24000 m).mpr hmem)
      have hg : jetCount24000 (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount24000, sumCount24000, sumGrade24000]; simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf24000 (m.optionElim 0) = m := by
        ext i; rw [jetOf_some24000, Finsupp.optionElim_apply_some]
      change decodeVec (m.optionElim 0) ∈ tuples24000 1000000 4 at ht
      simp only [decodeVec, hg, hj, tuples24000, mem_sigma] at ht
      exact mem_sigma.mpr ⟨ht.1, ht.2.1⟩
    · rintro ⟨q, m⟩ hm
      have hq : q ∈ range 32161 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap24000 q) 13920 4320 := (mem_sigma.mp hm).2
      have hwidth : 0 < width24000 1000000 4 q m := by
        have := mem_range.mp hq; unfold width24000; omega
      have h := encode_mem24000 1000000 4 (by decide) (by decide) ⟨q, m, 0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      simpa only [jetColumns24000, Set.Finite.mem_toFinset] using (jet_mem_source_zero24000 (fill24000 q m)).mp h
    · intro m hm
      have h := encode_decode24000 1000000 4 (by decide) (by decide) (m.optionElim 0)
        ((jet_mem_source_zero24000 m).mpr (by simpa only [jetColumns24000, Set.Finite.mem_toFinset] using hm))
      have hg : jetCount24000 (m.optionElim 0) = m.weight gradeWeight := by
        rw [jetCount24000, sumCount24000, sumGrade24000]; simp only [Finsupp.optionElim_apply_some]
      have hj : jetOf24000 (m.optionElim 0) = m := by
        ext i; rw [jetOf_some24000, Finsupp.optionElim_apply_some]
      ext i
      have hi := congrArg (fun e : SourceExponent => e (some i)) h
      simpa only [decodeVec, encode_some24000, hg, hj, Finsupp.optionElim_apply_some] using hi
    · rintro ⟨q, m⟩ hm
      have hq : q ∈ range 32161 := (mem_sigma.mp hm).1
      have hJ : m ∈ cappedColumns (gradeCap24000 q) 13920 4320 := (mem_sigma.mp hm).2
      have hwidth : 0 < width24000 1000000 4 q m := by
        have := mem_range.mp hq; unfold width24000; omega
      have h := decode_encode24000 1000000 4 ⟨q, m, 0⟩
        (mem_sigma.mpr ⟨hq, mem_sigma.mpr ⟨hJ, mem_range.mpr hwidth⟩⟩)
      have hg : jetCount24000 (encodeVec ⟨q, m, 0⟩) = (fill24000 q m).weight gradeWeight := by
        rw [jetCount24000, sumCount24000, sumGrade24000]; simp only [encode_some24000]
      have hj : jetOf24000 (encodeVec ⟨q, m, 0⟩) = fill24000 q m := by
        ext i; rw [jetOf_some24000, encode_some24000]
      simpa only [decodeVec, hg, hj] using
        congrArg (fun u : vectors24000 => (⟨u.1, u.2.1⟩ : Σ _ : ℕ, JetExp)) h
  rw [h, jetTuples24000, card_sigma, Nat.cast_sum]
  exact sum_congr rfl fun q _ => capped_card K1_13_2_2_2.proof _ _ _

def indexMoment24000 (d : ℕ) : ℤ :=
  24 * (13920 * cappedCount (d : ℤ) 13920 4320 -
    ∑ u ∈ Finset.range 13920, cappedCount (d : ℤ) (u : ℤ) 4320)

def sourceCount24000 : ℤ := ∑ q ∈ range 32161, cappedCount (gradeCap24000 q) 13920 4320
def sourceDegree24000 : ℤ := ∑ q ∈ range 32161, (q : ℤ) * cappedCount (gradeCap24000 q) 13920 4320
def sourceIndex24_24000 : ℤ := ∑ q ∈ range 32161, indexMoment24000 (gradeCap24000 q)

private theorem count_range_ge24000 (v j : ℕ) :
    (∑ u ∈ range j, if v ≤ u then (1 : ℕ) else 0) = j - v := by
  have hset : (range j).filter (fun u => v ≤ u) = Ico v j := by ext x; simp [and_comm]
  rw [← sum_filter, ← card_eq_sum_ones, hset, Nat.card_Ico]

theorem indexMoment24000_eq (d : ℕ) :
    indexMoment24000 d = 24 * ∑ e ∈ cappedColumns d 13920 4320, (e.weight oldWeight : ℤ) := by
  let F := cappedColumns d 13920 4320
  have hfilter (u : ℕ) (hu : u < 13920) :
      cappedColumns d u 4320 = F.filter (fun m => m.weight oldWeight ≤ u) := by
    ext m
    simp only [F, mem_filter, memBand24000]
    constructor
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, by omega, hc⟩, by omega⟩
    · rintro ⟨⟨ha, hb, hc⟩, hd⟩; exact ⟨ha, by omega, hc⟩
  have hswap : (∑ u ∈ range 13920, (cappedColumns d u 4320).card) =
      ∑ e ∈ F, (13920 - e.weight oldWeight) := by
    calc _ = ∑ u ∈ range 13920, ∑ e ∈ F, if e.weight oldWeight ≤ u then 1 else 0 :=
          sum_congr rfl fun u hu => by rw [hfilter u (mem_range.mp hu), card_eq_sum_ones, sum_filter]
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun e _ => count_range_ge24000 _ _
  have hcast : (∑ u ∈ range 13920, cappedCount d (u : ℤ) 4320) =
      ∑ e ∈ F, (13920 - (e.weight oldWeight : ℤ)) := by
    have hu (u : ℕ) := capped_card K1_13_2_2_2.proof (d : ℤ) (u : ℤ) 4320
    simp_rw [← hu]
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    refine sum_congr rfl fun e he => ?_
    have h := (memBand24000.mp he).2.1
    rw [Nat.cast_sub (by exact_mod_cast h), Nat.cast_ofNat]
  unfold indexMoment24000
  rw [hcast, ← capped_card K1_13_2_2_2.proof d 13920 4320]
  have hF : (cappedColumns d 13920 4320).card = F.card := rfl
  rw [hF, sum_sub_distrib]; simp only [sum_const, nsmul_eq_mul]; ring

theorem scaled_columns24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hb : D * 32160 ≤ 24000 * A) :
    24 * ((columns24000 A D hD).card : ℤ) =
      24 * (24000 * (A : ℤ)) * sourceCount24000 - (24 * (D : ℤ)) * sourceDegree24000 + sourceIndex24_24000 := by
  rw [card_columns24000 A D hA hD]
  simp only [tuples24000, card_sigma, card_range, Nat.cast_sum]
  rw [mul_sum]
  have hgrade (q : ℕ) (hq : q ∈ range 32161) :
      24 * (∑ e ∈ cappedColumns (gradeCap24000 q) 13920 4320, (width24000 A D q e : ℤ)) =
        (24 * (24000 * (A : ℤ) - (D : ℤ) * q)) * cappedCount (gradeCap24000 q) 13920 4320 +
          indexMoment24000 (gradeCap24000 q) := by
    have hq' : q ≤ 32160 := Nat.lt_succ_iff.mp (mem_range.mp hq)
    have hDq : D * q ≤ 24000 * A := (Nat.mul_le_mul_left D hq').trans hb
    have hwidth (e : JetExp) :
        (width24000 A D q e : ℤ) = ((24000 : ℤ) * A - D * q) + e.weight oldWeight := by
      have hsub : D * q ≤ 24000 * A + e.weight oldWeight := by omega
      simp only [width24000, Nat.cast_sub hsub, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; ring
    simp_rw [hwidth]
    rw [Finset.sum_add_distrib, mul_add, indexMoment24000_eq,
      ← capped_card K1_13_2_2_2.proof (gradeCap24000 q : ℤ) 13920 4320]
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [sum_congr rfl hgrade, sum_add_distrib]
  simp_rw [mul_sub, sub_mul]
  rw [sum_sub_distrib]
  unfold sourceCount24000 sourceDegree24000 sourceIndex24_24000
  rw [mul_sum, mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) rfl
  · exact sum_congr rfl fun q _ => by ring
  · exact sum_congr rfl fun q _ => by ring

/-- Closed-form `indexMoment24000` via `TaperMoments.cumPrefix`. -/
theorem indexMoment24000_closed (d : ℕ) :
    indexMoment24000 d =
      24 * 13920 * cappedCount (d : ℤ) 13920 4320 -
        (TaperMoments.cumPrefix d 13920 -
          if 4321 ≤ d then TaperMoments.cumPrefix (d - 4321) 957 else 0) := by
  unfold indexMoment24000
  have hsum : 24 * (∑ u ∈ range 13920, cappedCount (d : ℤ) (u : ℤ) 4320) =
      TaperMoments.cumPrefix d 13920 -
        if 4321 ≤ d then TaperMoments.cumPrefix (d - 4321) 957 else 0 := by
    have hstep (u : ℕ) : cappedCount (d : ℤ) (u : ℤ) 4320 =
        cumulative (d : ℤ) (u : ℤ) - cumulative ((d : ℤ) - 4321) ((u : ℤ) - 12963) := by
      unfold cappedCount; rw [ite_eq_right (by omega)]; ring_nf
    simp_rw [hstep]
    rw [sum_sub_distrib, mul_sub, TaperMoments.cumulative_prefix d 13920]
    congr 1
    by_cases hd : 4321 ≤ d
    · rw [ite_eq_left hd]
      have hsplit : ∑ u ∈ range 13920, cumulative ((d : ℤ) - 4321) ((u : ℤ) - 12963) =
          ∑ v ∈ range 957, cumulative ((d - 4321 : ℕ) : ℤ) (v : ℤ) := by
        rw [show (13920 : ℕ) = 12963 + 957 by decide, sum_range_add]
        have hz : ∑ u ∈ range 12963, cumulative ((d : ℤ) - 4321) ((u : ℤ) - 12963) = 0 := by
          apply sum_eq_zero; intro u hu
          have hu' : u < 12963 := mem_range.mp hu
          unfold cumulative; rw [ite_eq_left]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [hz, zero_add]
        refine sum_congr rfl fun v _ => ?_
        congr 1 <;> omega
      rw [hsplit, TaperMoments.cumulative_prefix (d - 4321) 957]
    · rw [ite_eq_right hd]
      have hz : ∑ u ∈ range 13920, cumulative ((d : ℤ) - 4321) ((u : ℤ) - 12963) = 0 := by
        apply sum_eq_zero; intro u _
        unfold cumulative; rw [ite_eq_left]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      rw [hz, mul_zero]
  linarith

end

/-! ### Fast Pure-`Nat` (`SP` Signed-Pair) Evaluation of the 3 Exact Moments -/

abbrev SP := ℕ × ℕ

def spv (p : SP) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
def spAdd (a b : SP) : SP := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def spSub (a b : SP) : SP := (Nat.add a.1 b.2, Nat.add a.2 b.1)
def spScale (k : ℕ) (a : SP) : SP := (Nat.mul k a.1, Nat.mul k a.2)

theorem spv_add (a b : SP) : spv (spAdd a b) = spv a + spv b := by
  simp only [spv, spAdd, Nat.add_eq]; push_cast; ring
theorem spv_sub (a b : SP) : spv (spSub a b) = spv a - spv b := by
  simp only [spv, spSub, Nat.add_eq]; push_cast; ring
theorem spv_scale (k : ℕ) (a : SP) : spv (spScale k a) = (k : ℤ) * spv a := by
  simp only [spv, spScale, Nat.mul_eq]; push_cast; ring

def kMinN (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
def kMaxN (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem kMinN_eq (a b : ℕ) : kMinN a b = min a b := by
  unfold kMinN; by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hb, Bool.cond_false, min_eq_right (by omega)]

theorem kMaxN_eq (a b : ℕ) : kMaxN a b = max a b := by
  unfold kMaxN; by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, max_eq_right h]
  · have hb : Nat.ble a b = false := by
      cases e : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) h
    rw [hb, Bool.cond_false, max_eq_left (by omega)]

/-- Fast raw-`Nat` `denN` matching `Low6969GateCell.denN`. -/
def denF (u : ℕ) : ℕ :=
  let q := Nat.div u 6
  let r := Nat.mod u 6
  let t1 := Nat.add 1 (Nat.div (Nat.mul r (Nat.add r 1)) 2)
  let t2 := Nat.mul q (Nat.add (Nat.add 22 (Nat.mul 7 r)) (Nat.div (Nat.mul r (Nat.sub r 1)) 2))
  let t3 := Nat.mul (Nat.add 57 (Nat.mul 6 r)) (Nat.div (Nat.mul q (Nat.sub q 1)) 2)
  let t4 := Nat.mul (Nat.mul (Nat.mul 6 q) (Nat.sub q 1)) (Nat.sub q 2)
  Nat.add (Nat.add (Nat.add t1 t2) t3) t4

theorem denF_eq (u : ℕ) : denF u = Low6969GateCell.denN u := rfl

def dgF (v c : ℕ) : ℕ := cond (Nat.ble c v) (denF (Nat.sub v c)) 0

theorem dgF_eq (v c : ℕ) : dgF v c = Low6969GateCell.dg v c := by
  unfold dgF Low6969GateCell.dg; cases Nat.ble c v <;> rfl

def cumSP (d u : ℕ) : SP :=
  let V := kMinN u (Nat.mul 3 d)
  let p := Nat.add (Nat.add (Nat.add (denF V) (dgF V (Nat.add (Nat.mul 2 d) 3)))
                    (dgF V (Nat.add (Nat.mul 2 d) 4))) (dgF V (Nat.add (Nat.mul 2 d) 5))
  let n := Nat.add (Nat.add (Nat.add (dgF V (Nat.add d 1)) (dgF V (Nat.add d 2)))
                    (dgF V (Nat.add d 3))) (dgF V (Nat.add (Nat.mul 3 d) 6))
  (p, n)

theorem spv_cumSP (d u : ℕ) : spv (cumSP d u) = K1_13_2.cumulative (d : ℤ) (u : ℤ) := by
  rw [Low6969GateCell.cum_eq]
  unfold cumSP spv Low6969GateCell.cumP Low6969GateCell.cumQ Low6969GateCell.cumPV Low6969GateCell.cumQV
  simp only [kMinN_eq, dgF_eq, denF_eq, Nat.add_eq, Nat.mul_eq]
  have h0 : Low6969GateCell.dg (min u (3 * d)) 0 = Low6969GateCell.denN (min u (3 * d)) := by
    unfold Low6969GateCell.dg; simp
  rw [h0]

def cappedSP (d u : ℕ) : SP :=
  cond (Nat.ble 4321 d && Nat.ble 12963 u)
    (spSub (cumSP d u) (cumSP (Nat.sub d 4321) (Nat.sub u 12963)))
    (cumSP d u)

theorem spv_cappedSP (d u : ℕ) : spv (cappedSP d u) = K1_13_2.cappedCount (d : ℤ) (u : ℤ) 4320 := by
  unfold cappedSP K1_13_2.cappedCount
  rw [ite_eq_right (by omega)]
  by_cases h : 4321 ≤ d ∧ 12963 ≤ u
  · have hb : (Nat.ble 4321 d && Nat.ble 12963 u) = true := by
      simp [Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2]
    rw [hb, Bool.cond_true, spv_sub, spv_cumSP, spv_cumSP]
    have hd : ((Nat.sub d 4321 : ℕ) : ℤ) = (d : ℤ) - 4320 - 1 := by simp only [Nat.sub_eq]; omega
    have hu : ((Nat.sub u 12963 : ℕ) : ℤ) = (u : ℤ) - 3 * (4320 + 1) := by simp only [Nat.sub_eq]; omega
    rw [hd, hu]
  · have hb : (Nat.ble 4321 d && Nat.ble 12963 u) = false := by
      by_cases h1 : 4321 ≤ d
      · have h2 : ¬ 12963 ≤ u := fun x => h ⟨h1, x⟩
        have e : Nat.ble 12963 u = false := Bool.eq_false_iff.mpr fun e => h2 (Nat.le_of_ble_eq_true e)
        simp [e]
      · have e : Nat.ble 4321 d = false := Bool.eq_false_iff.mpr fun e => h1 (Nat.le_of_ble_eq_true e)
        simp [e]
    rw [hb, Bool.cond_false, spv_cumSP]
    have hz : K1_13_2.cumulative ((d : ℤ) - 4320 - 1) ((u : ℤ) - 3 * (4320 + 1)) = 0 := by
      unfold K1_13_2.cumulative; rw [ite_eq_left]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [hz, sub_zero]

/-- Pure-`Nat` `denPrefix` for `n : ℕ` (matches `TaperMoments.denPrefix (n : ℤ)`). -/
def denPrefixF (n : ℕ) : ℕ :=
  let q := Nat.div n 6
  let r := Nat.mod n 6
  let q1 := Nat.sub q 1; let q2 := Nat.sub q 2; let q3 := Nat.sub q 3
  let r1 := Nat.sub r 1; let r2 := Nat.sub r 2
  let qq1 := Nat.mul q q1
  let qq12 := Nat.mul qq1 q2
  let t1 := Nat.add (Nat.mul 984 q) (Nat.add (Nat.mul 3084 qq1)
              (Nat.add (Nat.mul 1728 qq12) (Nat.mul 216 (Nat.mul qq12 q3))))
  let t2 := Nat.add (Nat.mul 24 r) (Nat.mul (Nat.mul (Nat.mul 4 r) r1) (Nat.add r 1))
  let t3 := Nat.mul (Nat.mul 12 q) (Nat.add (Nat.mul 44 r) (Nat.mul (Nat.mul 7 r) r1))
  let t4 := Nat.mul (Nat.mul (Nat.mul (Nat.mul 4 q) r) r1) r2
  let t5 := Nat.mul (Nat.mul 12 qq1) (Nat.add (Nat.mul 57 r) (Nat.mul (Nat.mul 3 r) r1))
  let t6 := Nat.mul (Nat.mul 144 r) qq12
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add t1 t2) t3) t4) t5) t6

theorem denPrefixF_eq (n : ℕ) : (denPrefixF n : ℤ) = TaperMoments.denPrefix (n : ℤ) := by
  unfold denPrefixF TaperMoments.denPrefix
  simp only [show ¬ ((n : ℤ) < 0) by omega, ite_false]
  have hq : ((n : ℤ) / 6) = ((n / 6 : ℕ) : ℤ) := by omega
  have hr : ((n : ℤ) % 6) = ((n % 6 : ℕ) : ℤ) := by omega
  change ((Nat.add (Nat.add (Nat.add (Nat.add (Nat.add _ _) _) _) _) _ : ℕ) : ℤ) = _
  rw [hq, hr]
  have hr6 : n % 6 < 6 := Nat.mod_lt n (by decide)
  change ((Nat.add _ _ : ℕ) : ℤ) = _
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  change ((984 * (n / 6) + (3084 * (n / 6 * (n / 6 - 1)) +
      (1728 * (n / 6 * (n / 6 - 1) * (n / 6 - 2)) + 216 * (n / 6 * (n / 6 - 1) * (n / 6 - 2) * (n / 6 - 3)))) +
      (24 * (n % 6) + 4 * (n % 6) * (n % 6 - 1) * (n % 6 + 1)) +
      12 * (n / 6) * (44 * (n % 6) + 7 * (n % 6) * (n % 6 - 1)) +
      4 * (n / 6) * (n % 6) * (n % 6 - 1) * (n % 6 - 2) +
      12 * (n / 6 * (n / 6 - 1)) * (57 * (n % 6) + 3 * (n % 6) * (n % 6 - 1)) +
      144 * (n % 6) * (n / 6 * (n / 6 - 1) * (n / 6 - 2)) : ℕ) : ℤ) = _
  generalize n % 6 = r at *
  generalize n / 6 = q at *
  rcases q with _ | _ | _ | q <;> interval_cases r <;> push_cast <;> ring

def dpG (u c : ℕ) : ℕ := cond (Nat.ble c u) (denPrefixF (Nat.sub u c)) 0

theorem dpG_eq (u c : ℕ) : (dpG u c : ℤ) = TaperMoments.denPrefix ((u : ℤ) - (c : ℤ)) := by
  unfold dpG
  by_cases h : c ≤ u
  · rw [Nat.ble_eq_true_of_le h, Bool.cond_true, denPrefixF_eq]
    congr 1; simp only [Nat.sub_eq]; omega
  · have hb : Nat.ble c u = false := Bool.eq_false_iff.mpr fun e => h (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false]
    unfold TaperMoments.denPrefix; rw [ite_eq_left (by omega)]; rfl

def cumPrefixSP (d n : ℕ) : SP :=
  let u := kMinN n (Nat.add (Nat.mul 3 d) 1)
  let bp : SP :=
    (Nat.add (Nat.add (Nat.add (denPrefixF u) (dpG u (Nat.add (Nat.mul 2 d) 3)))
              (dpG u (Nat.add (Nat.mul 2 d) 4))) (dpG u (Nat.add (Nat.mul 2 d) 5)),
     Nat.add (Nat.add (Nat.add (dpG u (Nat.add d 1)) (dpG u (Nat.add d 2)))
              (dpG u (Nat.add d 3))) (dpG u (Nat.add (Nat.mul 3 d) 6)))
  spAdd bp (spScale (Nat.mul 24 (Nat.sub n u)) (cumSP d (Nat.mul 3 d)))

theorem spv_cumPrefixSP (d n : ℕ) : spv (cumPrefixSP d n) = TaperMoments.cumPrefix d n := by
  unfold cumPrefixSP TaperMoments.cumPrefix TaperMoments.basePrefix
  rw [spv_add, spv_scale, spv_cumSP]
  simp only [spv, kMinN_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  generalize min n (3 * d + 1) = u
  have e0 := denPrefixF_eq u
  have e1 := dpG_eq u (d + 1); have e2 := dpG_eq u (d + 2); have e3 := dpG_eq u (d + 3)
  have e4 := dpG_eq u (2 * d + 3); have e5 := dpG_eq u (2 * d + 4); have e6 := dpG_eq u (2 * d + 5)
  have e7 := dpG_eq u (3 * d + 6)
  push_cast at e0 e1 e2 e3 e4 e5 e6 e7 ⊢
  have r1 : (u : ℤ) - (d + 1) = u - (d + 1 : ℤ) := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7]; ring

def indexMomentSP (d : ℕ) : SP :=
  let pref := cond (Nat.ble 4321 d)
    (spSub (cumPrefixSP d 13920) (cumPrefixSP (Nat.sub d 4321) 957))
    (cumPrefixSP d 13920)
  spSub (spScale 334080 (cappedSP d 13920)) pref

theorem spv_indexMomentSP (d : ℕ) : spv (indexMomentSP d) = indexMoment24000 d := by
  rw [indexMoment24000_closed]
  unfold indexMomentSP
  rw [spv_sub, spv_scale, spv_cappedSP]
  have h112 : ((334080 : ℕ) : ℤ) = 24 * 13920 := by decide
  rw [h112]
  by_cases hd : 4321 ≤ d
  · rw [Nat.ble_eq_true_of_le hd, Bool.cond_true, spv_sub, spv_cumPrefixSP, spv_cumPrefixSP]
    simp only [hd, ite_true, Nat.sub_eq]; rfl
  · have hb : Nat.ble 4321 d = false := Bool.eq_false_iff.mpr fun e => hd (Nat.le_of_ble_eq_true e)
    rw [hb, Bool.cond_false, spv_cumPrefixSP]
    simp only [hd, ite_false, sub_zero]; rfl

private def sumSP (f : ℕ → SP) (lo len : ℕ) : SP :=
  let rec go (q rem : ℕ) (acc : SP) : SP :=
    match rem with
    | 0 => acc
    | rem1 + 1 => go (Nat.add q 1) rem1 (spAdd acc (f q))
  go lo len (0, 0)

private theorem spv_sumSP_go (f : ℕ → SP) (q len : ℕ) (acc : SP) :
    spv (sumSP.go f q len acc) = spv acc + ∑ k ∈ Finset.range len, spv (f (q + k)) := by
  induction len generalizing q acc with
  | zero => simp [sumSP.go]
  | succ len ih =>
    rw [sumSP.go, ih, spv_add, Finset.sum_range_succ']
    simp only [Nat.add_eq, Nat.add_zero]
    have hcongr : ∑ k ∈ Finset.range len, spv (f (q + 1 + k)) =
        ∑ k ∈ Finset.range len, spv (f (q + (k + 1))) :=
      Finset.sum_congr rfl fun k _ => by congr 2; omega
    rw [hcongr]; ring

theorem spv_sumSP (f : ℕ → SP) (lo len : ℕ) :
    spv (sumSP f lo len) = ∑ q ∈ Finset.Ico lo (lo + len), spv (f q) := by
  unfold sumSP
  rw [spv_sumSP_go]
  have h0 : spv (0, 0) = 0 := rfl
  rw [h0, zero_add]
  simpa only [Nat.add_sub_cancel_left] using (Finset.sum_Ico_eq_sum_range (fun q => spv (f q)) lo (lo + len)).symm

def capF (q : ℕ) : ℕ :=
  cond (Nat.blt q 28800) 13920 (Nat.div (Nat.sub 1041100 (Nat.mul 26 q)) 25)

theorem capF_eq (q : ℕ) : capF q = cap24000 q := by
  unfold capF cap24000
  by_cases h : q < 28800
  · rw [Nat.blt_eq.mpr h, Bool.cond_true, ite_eq_left h]
  · have hb : Nat.blt q 28800 = false := Bool.eq_false_iff.mpr fun e => h (Nat.blt_eq.mp e)
    rw [hb, Bool.cond_false, ite_eq_right h]; rfl

-- Collapse constant plateau `[13920, 28800)` (`14880` grades, `gradeCap24000 q = 13920`)!
private def momCountAll : SP :=
  let head := sumSP (fun q => cappedSP q 13920) 0 13920
  let mid := spScale 14880 (cappedSP 13920 13920)
  let tail := sumSP (fun q => cappedSP (capF q) 13920) 28800 3361
  spAdd (spAdd head mid) tail

private def momDegAll : SP :=
  let head := sumSP (fun q => spScale q (cappedSP q 13920)) 0 13920
  let mid := spScale 317829360 (cappedSP 13920 13920)  -- ∑ q ∈ Ico 13920 28800, q = 14880 * (13920 + 28799) / 2 = 317829360
  let tail := sumSP (fun q => spScale q (cappedSP (capF q) 13920)) 28800 3361
  spAdd (spAdd head mid) tail

private def momIdx24All : SP :=
  let head := sumSP (fun q => indexMomentSP q) 0 13920
  let mid := spScale 14880 (indexMomentSP 13920)
  let tail := sumSP (fun q => indexMomentSP (capF q)) 28800 3361
  spAdd (spAdd head mid) tail

private theorem momCountAll_check : spv momCountAll = 1911342284634230 := by decide +kernel
private theorem momDegAll_check : spv momDegAll = 36393763769077725778 := by decide +kernel
private theorem momIdx24All_check : spv momIdx24All = 469671306684929952240 := by decide +kernel

private theorem split_range_32161 (f : ℕ → ℤ) :
    ∑ q ∈ Finset.range 32161, f q =
      (∑ q ∈ Finset.Ico 0 13920, f q) + (∑ q ∈ Finset.Ico 13920 28800, f q) +
        (∑ q ∈ Finset.Ico 28800 32161, f q) := by
  rw [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive f (by decide : 0 ≤ 28800) (by decide : 28800 ≤ 32161)]
  rw [← Finset.sum_Ico_consecutive f (by decide : 0 ≤ 13920) (by decide : 13920 ≤ 28800)]

private theorem gradeCap24000_head {q : ℕ} (hq : q < 13920) : gradeCap24000 q = q := by
  unfold gradeCap24000 cap24000; simp only [show q < 28800 by omega, ite_true]; omega
private theorem gradeCap24000_mid {q : ℕ} (h1 : 13920 ≤ q) (h2 : q < 28800) : gradeCap24000 q = 13920 := by
  unfold gradeCap24000 cap24000; simp only [h2, ite_true]; omega
private theorem gradeCap24000_tail {q : ℕ} (h1 : 28800 ≤ q) : gradeCap24000 q = cap24000 q := by
  unfold gradeCap24000 cap24000; simp only [show ¬ (q < 28800) by omega, ite_false]; omega

theorem sourceCount24000_eq : sourceCount24000 = 1911342284634230 := by
  trans (spv momCountAll)
  · unfold sourceCount24000 momCountAll
    rw [split_range_32161, spv_add, spv_add, spv_sumSP, spv_scale, spv_sumSP]
    simp only [Nat.zero_add, show 28800 + 3361 = 32161 by decide]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_head (Finset.mem_Ico.mp hq).2, spv_cappedSP]; rfl
    · rw [spv_cappedSP]
      calc ∑ q ∈ Finset.Ico 13920 28800, K1_13_2.cappedCount (gradeCap24000 q) 13920 4320
          = ∑ _q ∈ Finset.Ico 13920 28800, K1_13_2.cappedCount 13920 13920 4320 :=
            Finset.sum_congr rfl fun q hq => by
              rw [gradeCap24000_mid (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2]; rfl
        _ = 14880 * K1_13_2.cappedCount 13920 13920 4320 := by
            rw [Finset.sum_const, Nat.card_Ico]; norm_num
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_tail (Finset.mem_Ico.mp hq).1, ← capF_eq, spv_cappedSP]; rfl
  · exact momCountAll_check

theorem sourceDegree24000_eq : sourceDegree24000 = 36393763769077725778 := by
  trans (spv momDegAll)
  · unfold sourceDegree24000 momDegAll
    rw [split_range_32161, spv_add, spv_add, spv_sumSP, spv_scale, spv_sumSP]
    simp only [Nat.zero_add, show 28800 + 3361 = 32161 by decide]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_head (Finset.mem_Ico.mp hq).2, spv_scale, spv_cappedSP]; rfl
    · rw [spv_cappedSP]
      have hsumQ : (∑ q ∈ Finset.Ico (13920 : ℕ) 28800, (q : ℤ)) = 317829360 := by
        have hgen (a b : ℕ) : ∑ q ∈ Finset.Ico a b, q = (b - a) * a + (b - a) * (b - a - 1) / 2 := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, smul_eq_mul, Finset.sum_range_id]
        have hnat : ∑ q ∈ Finset.Ico (13920 : ℕ) 28800, q = 317829360 := hgen 13920 28800
        rw [← Nat.cast_sum, hnat]; rfl
      calc ∑ q ∈ Finset.Ico (13920 : ℕ) 28800, (q : ℤ) * K1_13_2.cappedCount (gradeCap24000 q) 13920 4320
          = ∑ q ∈ Finset.Ico (13920 : ℕ) 28800, (q : ℤ) * K1_13_2.cappedCount 13920 13920 4320 :=
            Finset.sum_congr rfl fun q hq => by
              rw [gradeCap24000_mid (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2]; rfl
        _ = (∑ q ∈ Finset.Ico (13920 : ℕ) 28800, (q : ℤ)) * K1_13_2.cappedCount 13920 13920 4320 := by
            rw [← Finset.sum_mul]
        _ = 317829360 * K1_13_2.cappedCount 13920 13920 4320 := by rw [hsumQ]
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_tail (Finset.mem_Ico.mp hq).1, ← capF_eq, spv_scale, spv_cappedSP]; rfl
  · exact momDegAll_check

theorem sourceIndex24_24000_eq : sourceIndex24_24000 = 469671306684929952240 := by
  trans (spv momIdx24All)
  · unfold sourceIndex24_24000 momIdx24All
    rw [split_range_32161, spv_add, spv_add, spv_sumSP, spv_scale, spv_sumSP]
    simp only [Nat.zero_add, show 28800 + 3361 = 32161 by decide]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_head (Finset.mem_Ico.mp hq).2, spv_indexMomentSP]
    · rw [spv_indexMomentSP]
      calc ∑ q ∈ Finset.Ico 13920 28800, indexMoment24000 (gradeCap24000 q)
          = ∑ _q ∈ Finset.Ico 13920 28800, indexMoment24000 13920 :=
            Finset.sum_congr rfl fun q hq => by
              rw [gradeCap24000_mid (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2]
        _ = 14880 * indexMoment24000 13920 := by rw [Finset.sum_const, Nat.card_Ico]; norm_num
    · exact Finset.sum_congr rfl fun q hq => by
        rw [gradeCap24000_tail (Finset.mem_Ico.mp hq).1, ← capF_eq, spv_indexMomentSP]
  · exact momIdx24All_check

theorem jetColumns24000_card : jetColumns24000.card = 1911342284634230 := by
  have h := jet_card_eq24000
  change (jetColumns24000.card : ℤ) = sourceCount24000 at h
  rw [sourceCount24000_eq] at h
  omega

theorem exact_finrank24000 (A D : ℕ) (hA : 0 < A) (hD : 3 < D) (hb : D * 32160 ≤ 24000 * A) :
    Module.finrank K1_13.Geom (Source24000 A D) =
      24000 * A * 1911342284634230 + 19569637778538748010 - D * 36393763769077725778 := by
  rw [finrank_source24000 A D hD]
  have h := scaled_columns24000 A D hA hD hb
  rw [sourceCount24000_eq, sourceDegree24000_eq, sourceIndex24_24000_eq] at h
  have hnonneg : D * 36393763769077725778 ≤ 24000 * A * 1911342284634230 + 19569637778538748010 := by
    have h1 : D * 36393763769077725778 ≤ D * (32160 * 1911342284634230) :=
      Nat.mul_le_mul_left D (by decide)
    have h2 : D * (32160 * 1911342284634230) = (D * 32160) * 1911342284634230 := by ring
    have h3 : (D * 32160) * 1911342284634230 ≤ (24000 * A) * 1911342284634230 :=
      Nat.mul_le_mul_right _ hb
    exact (h1.trans (h2.le.trans h3)).trans (Nat.le_add_right _ _)
  have hz : ((columns24000 A D hD).card : ℤ) =
      ((24000 * A * 1911342284634230 + 19569637778538748010 - D * 36393763769077725778 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hnonneg]; push_cast; linarith
  exact Int.ofNat.inj hz

theorem finrank_source24000_6977 :
    Module.finrank K1_13.Geom (Source24000 179643 133415) = 3385167865311401271436140 := by
  rw [exact_finrank24000 179643 133415 (by decide) (by decide) (by decide)]

end AmbientAndMoments

end Koala6978.Jet4.Row4Bank24000
