import ProximityPrize.SubmissionLower.Jet4_PrimaryRow4_8000_Rank
import ProximityPrize.SubmissionLower.Jet4_NodeRank
import ProximityPrize.SubmissionLower.Jet4_Subcase2bRow4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 25000

/-!
# Untapered 0-Pivot `m = 230` `Row 4` Bank (`Box₄(308, 129, 43)`) (`Jet4_Subcase2bBank230`)

Provides the compact `Row 4` primary bank for `A = 179613`, `D = 133433`.
The source has dimension at least 273215815266526. An explicit family of
400 savings reduces the per-node upper bound to 1040361347, yielding
source rank at least 491330318558 and retaining the layer need 10544360.
-/

namespace Koala6978.Jet4.Subcase2bBank230

open Finset MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative
open K1 (I K node)
open K1_13 (Geom Row Shape shape InBox extend embed atJet OrderAt indexDegree)
open K1_13_2 (SourceExponent SourcePolynomial Local topWeight cumulative cappedCount
  Flag oldCount targetCount kernelLower finrank_finset_sup_le)
open K1_13_2_2 (JetExp JetPoly gradeWeight oldWeight contactWeight oldExponents oldSpace flagContact
  coordinateChange shearImage shearImage_grade finrank_oldSpace rank_zero_of_order_nonpos
  lower_le_kernel)
open K1_13_6 (GenericField)
open P0_9_2 (map_independent_family pointContact)
open Wide50EulerPrimary (cappedCountI oldCountI targetCountI cumulative_eq cappedCount_eq
  oldCount_eq targetCount_eq)
open Koala6978.Jet4.NodeRank (fsum fsum_zero_eq_sum_range fcum fcum_eq fcumPrefix fcumPrefix_eq
  flayerCard5 flayerCard5_eq flayerIdx24 flayerIdx24_eq layerCard5 layerIdx24
  eulerSpace5 eulerSpace5_finite finrank_eulerSpace5_ge EulerEligible5 BoxEligible5
  gradeWeight5 oldWeight5 source_jetDegree5 source_jetDerivative5 differentialWeight5_add_idx)
open Koala6978.Jet4.Descent (Messages6977 agreement6977 bankDegree6977 pr714Width77)
open Koala6978.Jet4.Subcase2b (GenJets toGen)
open Koala6978.Jet4.Subcase2bRow4 (Bank4Data GenBankRow77 generic_basis_layers_77)
open scoped BigOperators

abbrev m230 : ℕ := 230
abbrev B230 : ℕ := 308
abbrev J230 : ℕ := 129
abbrev T230 : ℕ := 43
abbrev cutoff230 : ℕ := 41310989
abbrev maxOrder230 : ℕ := 895
abbrev symCount230 : ℕ := 16136054
def sourceRank230 : ℕ := 491330318558
abbrev layerNeed230 : ℕ := 10544360
def primaryBox230 : Shape := ⟨308, 129, 43⟩

/-! ## Section 1: Pure-`Nat` Kernel Verification of Dimension & 0-Pivot Node Rank -/

section Data230

private def aCut230List : List ℕ :=
  [  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,
     0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,185,184,183,182,
   181,180,179,178,177,176,175,174,173,172,171,170,169,168,167,166,
   165,164,163,162,161,160,159,158,157,156,155,154,153,152,151,150,
   149,148,147,146,145,144,143,142,141,140,139,138,137,136,135,134,
   133,132,131,130,129,129,128,127,126,125,124,123,122,121,120,119,
   118,117,116,115,114,113,112,111,110,109,108,107,106,105,104,103,
   102,101,100, 99, 98, 97, 96, 95, 95, 94, 93, 92, 91, 90, 89, 88,
    87, 86, 85, 85, 84, 83, 82, 81, 80, 79, 78, 78, 77, 76, 75, 74,
    73, 73, 72, 71, 70, 69, 69, 68, 67, 66, 65, 65, 64, 63, 62, 62,
    61, 60, 59, 59, 58, 57, 56, 56, 55, 54, 53, 53, 52, 51, 51, 50,
    49, 49, 48, 47, 47, 46, 45, 45, 44, 43, 43, 42, 41, 41, 40, 40,
    39, 38, 38, 37, 37, 36, 35, 35, 34, 34, 33, 33, 32, 32, 31, 30,
    30, 29, 29, 28, 28, 27, 27, 26, 26, 25, 25, 24, 24, 23, 23, 22,
    22, 22, 21, 21, 20, 20, 19, 19, 19, 18, 18, 17, 17, 16, 16, 16,
    15, 15, 15, 14, 14, 13, 13, 13, 12, 12, 12, 11, 11, 11, 10, 10,
    10, 10,  9,  9,  9,  8,  8,  8,  8,  7,  7,  7,  7,  6,  6,  6,
     6,  5,  5,  5,  5,  5,  4,  4,  4,  4,  4,  3,  3,  3,  3,  3,
     3,  2,  2,  2,  2]

private def aCut230 (q : ℕ) : ℕ := aCut230List.getD q 0

private def fcumLead230 (d u : ℤ) : ℤ :=
  if d < 0 || u < 0 then 0 else fcumPrefix d.toNat u.toNat

private def fwin230 (d u : ℤ) (n : ℕ) : ℤ :=
  fcumLead230 d (u + 1) - fcumLead230 d (u + 1 - n)

private def factiveRun230 (q n : ℕ) : ℤ :=
  let d : ℤ := (min q 129 : ℕ)
  24 * (n : ℤ) * fcum d 129 - fwin230 d 128 n

private def ftargetRun230 (q lo n : ℕ) : ℤ :=
  let d : ℤ := (min q 129 : ℕ)
  let bal : ℤ := 229 - (q : ℤ) + d
  if bal < 0 then 0 else
    let rem := min d (bal / 4) + 1
    let u := 358 - (q : ℤ) - (lo : ℤ)
    let v := 128 - (lo : ℤ)
    fwin230 d u n - fwin230 (d - rem) (u - 3 * rem) n - fwin230 d v n + fwin230 (d - rem) v n

private def frowCharge230 (q : ℕ) : ℤ :=
  let ac := aCut230 q
  factiveRun230 q ac + ftargetRun230 q ac (359 - q - ac)

private theorem aCut230_bounds :
    (List.range 309).all (fun q => decide (aCut230 q ≤ 230 ∧ aCut230 q ≤ 359 - q)) = true := by
  decide +kernel

private theorem aCut230_le_230 {q : ℕ} (hq : q < 309) : aCut230 q ≤ 230 ∧ aCut230 q ≤ 359 - q := by
  have h := List.all_eq_true.mp aCut230_bounds q (List.mem_range.mpr hq)
  exact of_decide_eq_true h

private theorem symCount230_chk :
    fsum (fun s => flayerCard5 s 129 0) 0 309 = (symCount230 : ℤ) := by
  decide +kernel

private theorem dim230_chk :
    (24 * 273215815266526 : ℤ) ≤
      fsum (fun s =>
        24 * ((230 * 179613 : ℤ) - 133433 * (s : ℤ)) * flayerCard5 s 129 0 + flayerIdx24 s 129 0) 0 309 := by
  decide +kernel

private theorem rank230_chk :
    fsum frowCharge230 0 309 ≤ (24 * 1040991925 : ℤ) := by
  decide +kernel

end Data230

/-! ## Section 2: `Row 4` 0-Pivot Local Rank & `Source230` Kernel Family -/

noncomputable section

private def SourceEligible230 (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 308 ∧
  e.weight jetDerivativeWeight ≤ 129 ∧
  e.weight topWeight ≤ 43 ∧
  e.weight (differentialWeight 133433) ≤ cutoff230

private def sourceExponents230 : Set SourceExponent := { e | SourceEligible230 e }

private theorem sourceExponents230_finite : sourceExponents230.Finite := by
  refine (Finsupp.finite_of_nat_weight_le (differentialWeight (d := 3) 133433)
    ?_ cutoff230).subset (fun e he => he.2.2.2)
  intro v; cases v with
  | none => decide
  | some j => exact (differentialWeight_some_pos_of_order_lt_degree (by decide : 3 < 133433) j).ne'

private abbrev Source230 : Submodule Geom SourcePolynomial :=
  restrictSupport Geom sourceExponents230

private instance instFiniteSource230 : Module.Finite Geom Source230 :=
  restrictSupport_finite sourceExponents230_finite

private def Eligible230 (e : SourceExponent) : Prop :=
  e.weight jetDegreeWeight ≤ 308 ∧ e.weight jetDerivativeWeight ≤ 129 ∧ e.weight topWeight ≤ 43

private def space230 : Submodule Geom SourcePolynomial :=
  restrictSupport Geom { e | Eligible230 e }

private abbrev BlockIndex230 := Fin 309 × Fin 359

private def offset230 (i : BlockIndex230) : ℤ := (i.2.val : ℤ) - 129

private def blockExponents230 (i : BlockIndex230) : Set SourceExponent :=
  { e | SourceEligible230 e ∧ e none < 230 ∧
    e.weight jetDegreeWeight = i.1.val ∧ (e none : ℤ) - e.weight jetDerivativeWeight = offset230 i }

private def BlockSpace230 (i : BlockIndex230) : Submodule Geom SourcePolynomial :=
  restrictSupport Geom (blockExponents230 i)

private instance (i : BlockIndex230) : Module.Finite Geom (BlockSpace230 i) :=
  restrictSupport_finite (sourceExponents230_finite.subset (fun _ h => h.1))

private def originBlock230 (i : BlockIndex230) : BlockSpace230 i →ₗ[Geom] Local :=
  (localConstraintAt 230 0 0).domRestrict (BlockSpace230 i)

private def rowFlag230 (q a : ℕ) : Flag :=
  ⟨(min q 129 : ℕ), 129 - (a : ℤ), 129, 43, 359 - (q : ℤ) - (a : ℤ)⟩

private def activeRowFlag230 (q a : ℕ) : Flag :=
  { rowFlag230 q a with upper := min 129 (358 - (a : ℤ)) }

private def initialFlag230 (i : BlockIndex230) : Flag := rowFlag230 i.1.val i.2.val
private def activeFlag230 (i : BlockIndex230) : Flag := activeRowFlag230 i.1.val i.2.val

private def removed230 (i : BlockIndex230) : ℕ := i.1.val - min i.1.val 129

private def stripped230 (i : BlockIndex230) (e : SourceExponent) : JetExp :=
  Finsupp.equivFunOnFinite.symm ![e (some 0) - removed230 i, e (some 1), e (some 2), e (some 3)]

private theorem source_grade230 (e : SourceExponent) :
    e.weight jetDegreeWeight = e (some 0) + e (some 1) + e (some 2) + e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four]

private theorem source_index230 (e : SourceExponent) :
    e.weight jetDerivativeWeight = e (some 1) + 2 * e (some 2) + 3 * e (some 3) := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, Fin.sum_univ_four, jetDerivativeWeight,
    smul_eq_mul, Nat.mul_comm]

private theorem removed_le230 (i : BlockIndex230) (e : blockExponents230 i) :
    removed230 i ≤ e.val (some 0) := by
  have hd := e.property.2.2.1
  have hj := e.property.1.2.1
  rw [source_grade230] at hd; rw [source_index230] at hj
  simp only [removed230]; omega

private theorem stripped_mem230 (i : BlockIndex230) (e : blockExponents230 i) :
    stripped230 i e ∈ oldExponents (activeFlag230 i) := by
  have hd := e.property.2.2.1
  have hj := e.property.1.2.1
  have hc := e.property.1.2.2.1
  have hx := e.property.2.1
  have hg := e.property.2.2.2
  have ha := removed_le230 i e
  rw [source_grade230] at hd; rw [source_index230] at hj hg
  simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul] at hc
  change ((stripped230 i e).weight gradeWeight : ℤ) = (min i.1.val 129 : ℕ) ∧
    129 - (i.2.val : ℤ) ≤ ((stripped230 i e).weight oldWeight : ℤ) ∧
    ((stripped230 i e).weight oldWeight : ℤ) ≤ min 129 (358 - (i.2.val : ℤ)) ∧
    ((stripped230 i e) 3 : ℤ) ≤ 43
  have hs0 : stripped230 i e 0 = e.val (some 0) - removed230 i := rfl
  have hs1 : stripped230 i e 1 = e.val (some 1) := rfl
  have hs2 : stripped230 i e 2 = e.val (some 2) := rfl
  have hs3 : stripped230 i e 3 = e.val (some 3) := rfl
  simp only [Finsupp.weight_eq_sum, Fin.sum_univ_four, gradeWeight, oldWeight, smul_eq_mul,
    hs0, hs1, hs2, hs3]
  simp only [removed230, offset230] at *
  omega

private def encode230 (i : BlockIndex230) :
    BlockSpace230 i →ₗ[Geom] oldSpace (activeFlag230 i) :=
  (basisRestrictSupport Geom (blockExponents230 i)).constr Geom fun e =>
    ⟨monomial (stripped230 i e) 1, (monomial_mem_restrictSupport Geom).mpr (Or.inl (stripped_mem230 i e))⟩

local notation "T_loc" => (MvPolynomial.X (localT 3) : Local)
local notation "E_loc" => (MvPolynomial.X (localE 3) : Local)
private def jetVar230 (j : Fin 3) : Local := MvPolynomial.X (localY j)
private def valueImage230 : Local := unscaledLocalImage 3 0 0 (some 0)
private def scaledImage230 : Fin 4 → Local :=
  ![T_loc * E_loc, T_loc * jetVar230 0, T_loc ^ 2 * jetVar230 1, T_loc ^ 3 * jetVar230 2]
private def originSubst230 : SourcePolynomial →ₐ[Geom] Local := unscaledLocalSubstitution 3 0 0

private theorem scaled_shear_zero230 : bind₁ scaledImage230 (shearImage 0) = valueImage230 := by
  simp [shearImage, scaledImage230, valueImage230, unscaledLocalImage, localCorrection,
    Fin.sum_univ_three, jetVar230]; ring

private theorem scaled_shear_succ230 (j : Fin 3) :
    bind₁ scaledImage230 (shearImage j.succ) = T_loc ^ j.succ.val * jetVar230 j := by
  fin_cases j <;> simp [shearImage, scaledImage230]

private theorem bind_monomial_one230 {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ Geom) (e : σ →₀ ℕ) :
    bind₁ f (monomial e 1) = ∏ j, f j ^ e j := by
  rw [bind₁_monomial, C_1, one_mul]
  exact Finsupp.prod_fintype e (fun j n => f j ^ n) (fun _ => pow_zero _)

private theorem shifted_origin230 (i : BlockIndex230) (p : BlockSpace230 i) :
    T_loc ^ (-offset230 i).toNat * originSubst230 (p : SourcePolynomial) =
    T_loc ^ (offset230 i).toNat * valueImage230 ^ removed230 i *
      bind₁ scaledImage230 (coordinateChange ((encode230 i p : oldSpace (activeFlag230 i)) : JetPoly)) := by
  let l := (LinearMap.mulLeft Geom (T_loc ^ (-offset230 i).toNat)).comp
    (originSubst230.toLinearMap.comp (BlockSpace230 i).subtype)
  let r := (LinearMap.mulLeft Geom (T_loc ^ (offset230 i).toNat * valueImage230 ^ removed230 i)).comp
    ((bind₁ scaledImage230).toLinearMap.comp
      (coordinateChange.toLinearMap.comp ((oldSpace (activeFlag230 i)).subtype.comp (encode230 i))))
  have h : l = r := by
    apply (basisRestrictSupport Geom (blockExponents230 i)).ext
    intro e
    change T_loc ^ (-offset230 i).toNat *
      originSubst230 (↑(basisRestrictSupport Geom (blockExponents230 i) e) : SourcePolynomial) =
      T_loc ^ (offset230 i).toNat * valueImage230 ^ removed230 i *
        bind₁ scaledImage230 (coordinateChange
          (↑(encode230 i (basisRestrictSupport Geom (blockExponents230 i) e)) : JetPoly))
    have henc : ((encode230 i (basisRestrictSupport Geom (blockExponents230 i) e)) : JetPoly) =
        monomial (stripped230 i e) 1 :=
      congrArg Subtype.val ((basisRestrictSupport Geom (blockExponents230 i)).constr_basis Geom _ e)
    rw [henc, coe_basisRestrictSupport_apply]
    have hx := e.property.2.2.2
    rw [source_index230] at hx
    have ht : (-offset230 i).toNat + e.val none =
        (offset230 i).toNat + e.val (some 1) + 2 * e.val (some 2) + 3 * e.val (some 3) := by omega
    have ha : removed230 i + (e.val (some 0) - removed230 i) = e.val (some 0) := by
      have := removed_le230 i e; omega
    have hT : T_loc ^ (-offset230 i).toNat * T_loc ^ e.val none =
        T_loc ^ (offset230 i).toNat * T_loc ^ e.val (some 1) * T_loc ^ (2 * e.val (some 2)) *
          T_loc ^ (3 * e.val (some 3)) := by
      simpa only [pow_add] using congrArg (T_loc ^ ·) ht
    have hA : valueImage230 ^ e.val (some 0) =
        valueImage230 ^ removed230 i * valueImage230 ^ (e.val (some 0) - removed230 i) := by
      rw [← pow_add, ha]
    have horig : originSubst230 (monomial e.val 1) = T_loc ^ e.val none *
        (valueImage230 ^ e.val (some 0) * (jetVar230 0) ^ e.val (some 1) *
          (jetVar230 1) ^ e.val (some 2) * (jetVar230 2) ^ e.val (some 3)) := by
      rw [originSubst230, unscaledLocalSubstitution, bind_monomial_one230, Fintype.prod_option, Fin.prod_univ_four]
      change (C (0 : Geom) + T_loc) ^ e.val none *
          (valueImage230 ^ e.val (some 0) * (jetVar230 0) ^ e.val (some 1) *
            (jetVar230 1) ^ e.val (some 2) * (jetVar230 2) ^ e.val (some 3)) = _
      simp [mul_assoc]
    have hstr : bind₁ scaledImage230 (coordinateChange (monomial (stripped230 i e) 1)) =
        valueImage230 ^ (e.val (some 0) - removed230 i) *
          (T_loc * jetVar230 0) ^ e.val (some 1) * (T_loc ^ 2 * jetVar230 1) ^ e.val (some 2) *
          (T_loc ^ 3 * jetVar230 2) ^ e.val (some 3) := by
      rw [coordinateChange, bind₁_bind₁, bind_monomial_one230, Fin.prod_univ_four]
      have h1 := scaled_shear_succ230 (0 : Fin 3)
      have h2 := scaled_shear_succ230 (1 : Fin 3)
      have h3 := scaled_shear_succ230 (2 : Fin 3)
      change bind₁ scaledImage230 (shearImage 1) = T_loc ^ 1 * jetVar230 0 at h1
      change bind₁ scaledImage230 (shearImage 2) = T_loc ^ 2 * jetVar230 1 at h2
      change bind₁ scaledImage230 (shearImage 3) = T_loc ^ 3 * jetVar230 2 at h3
      simp [scaled_shear_zero230, h1, h2, h3, stripped230]
    rw [horig, hstr]; simp only [mul_pow, ← pow_mul]
    calc _ = (T_loc ^ (-offset230 i).toNat * T_loc ^ e.val none) *
              (valueImage230 ^ e.val (some 0) * (jetVar230 0) ^ e.val (some 1) *
                (jetVar230 1) ^ e.val (some 2) * (jetVar230 2) ^ e.val (some 3)) := by ring
      _ = _ := by rw [hT, hA]; ring
  exact LinearMap.congr_fun h p

private def scaledWeight230 (j : Fin 4) : ℕ := contactWeight j + gradeWeight j

private theorem origin_block_rank230 (i : BlockIndex230) :
    Module.finrank Geom (LinearMap.range (originBlock230 i)) ≤
      Module.finrank Geom (LinearMap.range (flagContact (activeFlag230 i))) := by
  let f := (flagContact (activeFlag230 i)).comp (encode230 i)
  have hker_le : LinearMap.ker f ≤ LinearMap.ker (originBlock230 i) := by
    intro p hp
    let q : oldSpace (activeFlag230 i) := encode230 i p
    let shear : JetPoly := coordinateChange (q : JetPoly)
    let cut := (activeFlag230 i).order.toNat
    have hcontact := (weightedTruncation_eq_zero_iff _ _ _).mp (LinearMap.mem_ker.mp hp)
    have hgrade : (q : JetPoly).IsWeightedHomogeneous gradeWeight (min i.1.val 129) := fun e he => by
      have hd := (q.property (mem_support_iff.mpr he)).1
      change (e.weight gradeWeight : ℤ) = (min i.1.val 129 : ℕ) at hd; omega
    have hshear := hgrade.bind₁ shearImage_grade
    have hscaled : shear ∈ restrictWeightedOrder scaledWeight230 (cut + min i.1.val 129) := fun e he => by
      have hg := hshear (mem_support_iff.mp he)
      have hc := mem_restrictWeightedOrder.mp hcontact e he
      have hw : e.weight scaledWeight230 = e.weight contactWeight + e.weight gradeWeight := by
        simp [Finsupp.weight_eq_sum, scaledWeight230, smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
      change cut + min i.1.val 129 ≤ e.weight scaledWeight230; rw [hw, hg]; exact Nat.add_le_add_right hc _
    have htpow (n : ℕ) : T_loc ^ n ∈ restrictWeightedOrder (localContactWeight 3) n := by
      simpa using pow_mem_restrictWeightedOrder
        (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) le_rfl) n
    have hsc_ord (j : Fin 4) : scaledImage230 j ∈ restrictWeightedOrder (localContactWeight 3) (scaledWeight230 j) := by
      have hY (k : Fin 3) : jetVar230 k ∈ restrictWeightedOrder (localContactWeight 3) 0 := by simp
      have hE : E_loc ∈ restrictWeightedOrder (localContactWeight 3) 3 := X_mem_restrictWeightedOrder _ _ le_rfl
      fin_cases j
      · simpa [scaledImage230, scaledWeight230, contactWeight, gradeWeight] using mul_mem_restrictWeightedOrder (htpow 1) hE
      · simpa [scaledImage230, scaledWeight230, contactWeight, gradeWeight] using mul_mem_restrictWeightedOrder (htpow 1) (hY 0)
      · simpa [scaledImage230, scaledWeight230, contactWeight, gradeWeight] using mul_mem_restrictWeightedOrder (htpow 2) (hY 1)
      · simpa [scaledImage230, scaledWeight230, contactWeight, gradeWeight] using mul_mem_restrictWeightedOrder (htpow 3) (hY 2)
    have hval_ord : valueImage230 ∈ restrictWeightedOrder (localContactWeight 3) 1 := by
      have h (j : Fin 4) : scaledImage230 j ∈ restrictWeightedOrder (localContactWeight 3) 1 :=
        restrictWeightedOrder_anti _ (Nat.succ_le_succ (Nat.zero_le _)) (hsc_ord j)
      rw [← scaled_shear_zero230]; simp only [shearImage, ite_true, map_add, map_sub, bind₁_X_right]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (h 0) (h 1)) (h 2)) (h 3)
    have hprod := mul_mem_restrictWeightedOrder
      (mul_mem_restrictWeightedOrder (htpow (offset230 i).toNat)
        (by simpa using pow_mem_restrictWeightedOrder hval_ord (removed230 i)))
      (bind₁_mem_restrictWeightedOrder hsc_ord hscaled)
    have hbound : 230 + (-offset230 i).toNat ≤
        (offset230 i).toNat + removed230 i + (cut + min i.1.val 129) := by
      change 230 + (-offset230 i).toNat ≤ (offset230 i).toNat + (i.1.val - min i.1.val 129) +
        ((359 - (i.1.val : ℤ) - (i.2.val : ℤ)).toNat + min i.1.val 129)
      unfold offset230; omega
    have hshift : T_loc ^ (-offset230 i).toNat * originSubst230 (p : SourcePolynomial) ∈
        restrictWeightedOrder (localContactWeight 3) (230 + (-offset230 i).toNat) := by
      rw [shifted_origin230]; exact restrictWeightedOrder_anti _ hbound hprod
    apply LinearMap.mem_ker.mpr
    change weightedTruncation (localContactWeight 3) 230 (originSubst230 (p : SourcePolynomial)) = 0
    apply (weightedTruncation_eq_zero_iff _ _ _).mpr
    intro e he
    rw [MvPolynomial.X_pow_eq_monomial] at hshift
    have hh := mem_restrictWeightedOrder.mp hshift (Finsupp.single (localT 3) (-offset230 i).toNat + e) (by
      rw [MvPolynomial.mem_support_iff, coeff_monomial_mul, one_mul]; exact MvPolynomial.mem_support_iff.mp he)
    change 230 ≤ e.weight (localContactWeight 3)
    simp only [map_add, Finsupp.weight_single, localContactWeight_T, smul_eq_mul, mul_one] at hh
    omega
  have hker := Submodule.finrank_mono hker_le
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (originBlock230 i).finrank_range_add_finrank_ker
  exact (show Module.finrank Geom (LinearMap.range (originBlock230 i)) ≤
      Module.finrank Geom (LinearMap.range f) by omega).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

private def bound230 (i : BlockIndex230) : ℕ :=
  let F := initialFlag230 i
  if F.order ≤ 0 then 0 else
    (min (oldCount (activeFlag230 i)) (oldCount F - max 0 (kernelLower F))).toNat

private theorem origin_block_rank_bound230 (i : BlockIndex230) :
    Module.finrank Geom (LinearMap.range (originBlock230 i)) ≤ bound230 i := by
  let F := initialFlag230 i
  let A := activeFlag230 i
  have hOrigin := origin_block_rank230 i
  change Module.finrank Geom (LinearMap.range (originBlock230 i)) ≤
    Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  by_cases ho : F.order ≤ 0
  · have hz := rank_zero_of_order_nonpos A (show A.order ≤ 0 from ho)
    have h := hOrigin.trans (le_of_eq hz)
    have horder : (initialFlag230 i).order ≤ 0 := ho
    simpa [bound230, horder] using h
  have hActive := (flagContact A).finrank_range_le
  rw [finrank_oldSpace] at hActive
  have hCols := K1_13_2_2_3.proof K1_13_2_2_2.proof
  have hRows := K1_13_2_2_4.proof K1_13_2_2_2.proof
  have hKernel0 := lower_le_kernel F (hCols F) (hRows F)
  have hsub : LinearMap.range (flagContact A) ≤ LinearMap.range (flagContact F) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨p.1, fun e he => ?_⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := p.2 he
    exact ⟨h1, h2, h3.trans (min_le_left _ _), h4⟩
  have hRank := Submodule.finrank_mono hsub
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  have hActiveCols := hCols A
  have hbound : (Module.finrank Geom (LinearMap.range (originBlock230 i)) : ℤ) ≤
      min (oldCount A) (oldCount F - max 0 (kernelLower F)) := by
    apply le_min
    · omega
    · have hMax : max 0 (kernelLower F) ≤ (Module.finrank Geom (LinearMap.ker (flagContact F)) : ℤ) :=
        max_le (Int.natCast_nonneg _) hKernel0
      omega
  unfold bound230
  change Module.finrank Geom (LinearMap.range (originBlock230 i)) ≤
    (if F.order ≤ 0 then 0 else (min (oldCount A) (oldCount F - max 0 (kernelLower F))).toNat)
  simp only [ho, ↓reduceIte]; omega

private theorem cappedCountI_eq_cum_230 (d u : ℤ) (hu : u ≤ 129) :
    cappedCountI d u 43 = cumulative d u := by
  rw [← cappedCount_eq, cappedCount]
  simp only [show ¬ (43 : ℤ) < 0 by decide, ↓reduceIte]
  have hneg : u - 3 * (43 + 1) < 0 := by omega
  have hz : cumulative (d - 43 - 1) (u - 3 * (43 + 1)) = 0 := by
    unfold cumulative K1_13_2.denominator; dsimp only; split_ifs <;> omega
  rw [hz, sub_zero]

private theorem fcumLead230_step (d u : ℤ) :
    fcumLead230 d (u + 1) - fcumLead230 d u = 24 * cumulative d u := by
  by_cases hd : d < 0
  · simp [fcumLead230, cumulative, hd]
  by_cases hu : u < 0
  · by_cases hu1 : u + 1 < 0
    · simp [fcumLead230, cumulative, hd, hu, hu1]
    · have hx : (u + 1).toNat = 0 := by omega
      have h0 : fcumPrefix d.toNat 0 = 0 := by
        rw [fcumPrefix_eq]; have := TaperMoments.cumulative_prefix d.toNat 0; simp at this; exact this.symm
      simp [fcumLead230, cumulative, hd, hu, hu1, hx, h0]
  · have hu1 : ¬ u + 1 < 0 := by omega
    have hx : (u + 1).toNat = u.toNat + 1 := by omega
    have hdc : (d.toNat : ℤ) = d := by omega
    have huc : (u.toNat : ℤ) = u := by omega
    unfold fcumLead230
    simp only [hd, hu, hu1, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hx]
    rw [fcumPrefix_eq, fcumPrefix_eq, TaperMoments.cumPrefix_succ, hdc, huc]
    ring

private theorem fcumLead230_range (d u : ℤ) (n : ℕ) :
    24 * (∑ a ∈ range n, cumulative d (u - (a : ℤ))) = fwin230 d u n := by
  unfold fwin230
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih, ← fcumLead230_step]; push_cast; ring_nf

private theorem rankCharge230_le :
    ∑ i : BlockIndex230, bound230 i ≤ 1040991925 := by
  have h1 : (24 * ∑ i : BlockIndex230, (bound230 i : ℤ)) ≤ fsum frowCharge230 0 309 := by
    let rowSum (q : ℕ) : ℤ := if hq : q < 309 then ∑ a : Fin 359, (bound230 (⟨q, hq⟩, a) : ℤ) else 0
    have hrew : (∑ i : BlockIndex230, (bound230 i : ℤ)) = ∑ q ∈ range 309, rowSum q := by
      rw [Fintype.sum_prod_type]
      have h1 : (∑ x : Fin 309, ∑ y : Fin 359, (bound230 (x, y) : ℤ)) = ∑ x : Fin 309, rowSum x.val :=
        Finset.sum_congr rfl fun x _ => by simp [rowSum, x.isLt]
      rw [h1, Fin.sum_univ_eq_sum_range]
    rw [hrew, Finset.mul_sum, fsum_zero_eq_sum_range]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq' : q < 309 := Finset.mem_range.mp hq
    simp only [rowSum, hq', ↓reduceDIte]
    obtain ⟨hac230, hac_end⟩ := aCut230_le_230 hq'
    set ac := aCut230 q
    set a_end := 359 - q
    let bval (a : ℕ) : ℤ := if ha : a < 359 then (bound230 (⟨q, hq'⟩, ⟨a, ha⟩) : ℤ) else 0
    have hsum_eq : (∑ a : Fin 359, (bound230 (⟨q, hq'⟩, a) : ℤ)) = ∑ a ∈ range a_end, bval a := by
      have h1 : (∑ a : Fin 359, (bound230 (⟨q, hq'⟩, a) : ℤ)) = ∑ a : Fin 359, bval a.val :=
        Finset.sum_congr rfl fun a _ => by simp [bval, a.isLt]
      rw [h1, Fin.sum_univ_eq_sum_range]
      have hle : a_end ≤ 359 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hle, add_eq_left]
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha' := Finset.mem_Ico.mp ha
      dsimp only [bval]; rw [dite_eq_left ha'.2]
      have ho : (initialFlag230 (⟨q, hq'⟩, ⟨a, ha'.2⟩)).order ≤ 0 := by
        unfold initialFlag230 rowFlag230; dsimp only; omega
      simp [bound230, ho]
    rw [hsum_eq]
    have hsplit : ∑ a ∈ range a_end, bval a =
        (∑ a ∈ range ac, bval a) + ∑ a ∈ range (a_end - ac), bval (ac + a) := by
      rw [← Finset.sum_range_add_sum_Ico _ hac_end]
      refine congrArg ((∑ a ∈ range ac, bval a) + ·) ?_
      refine Finset.sum_nbij (fun x => x - ac)
        (fun x hx => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hx; omega))
        (fun x₁ hx₁ x₂ hx₂ heq => by have := Finset.mem_Ico.mp hx₁; have := Finset.mem_Ico.mp hx₂; dsimp only at heq; omega)
        (fun y hy => ⟨ac + y, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hy; omega⟩, by dsimp only; omega⟩)
        (fun x hx => congrArg bval (by have := Finset.mem_Ico.mp hx; omega))
    rw [hsplit, mul_add]
    unfold frowCharge230; dsimp only
    apply add_le_add
    · -- Active part `a ∈ [0, ac)` (`ac ≤ 230`)
      have hle_act : ∀ a ∈ range ac, bval a ≤
          cumulative (min q 129 : ℕ) 129 - cumulative (min q 129 : ℕ) (128 - (a : ℤ)) := fun a ha => by
        have ha' := Finset.mem_range.mp ha
        have ha359 : a < 359 := by omega
        dsimp only [bval]; rw [dite_eq_left ha359]
        have hnn : 0 ≤ oldCount (activeFlag230 (⟨q, hq'⟩, ⟨a, ha359⟩)) := by
          rw [← K1_13_2_2_3.proof K1_13_2_2_2.proof]; positivity
        have hble : (bound230 (⟨q, hq'⟩, ⟨a, ha359⟩) : ℤ) ≤ oldCount (activeFlag230 (⟨q, hq'⟩, ⟨a, ha359⟩)) := by
          unfold bound230; dsimp only; split_ifs <;> omega
        refine hble.trans (le_of_eq ?_)
        rw [oldCount_eq]; unfold oldCountI activeFlag230 activeRowFlag230 rowFlag230; dsimp only
        have hmin1 : min (129 : ℤ) (358 - (a : ℤ)) = 129 := by omega
        have hmin2 : min (129 : ℤ) (129 - (a : ℤ) - 1) = 128 - (a : ℤ) := by omega
        rw [hmin1, hmin2, cappedCountI_eq_cum_230 _ _ (by omega), cappedCountI_eq_cum_230 _ _ (by omega)]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_act) (by decide)).trans (le_of_eq ?_)
      rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        fcumLead230_range, ← fcum_eq]
      unfold factiveRun230; dsimp only; ring
    · -- Target part `a ∈ [ac, a_end)`
      let d : ℤ := (min q 129 : ℕ)
      let bal : ℤ := 229 - (q : ℤ) + d
      have hle_tgt : ∀ a ∈ range (a_end - ac), bval (ac + a) ≤
          if bal < 0 then 0 else
            let rem := min d (bal / 4) + 1
            cumulative d (358 - (q : ℤ) - (ac : ℤ) - (a : ℤ)) -
              cumulative (d - rem) (358 - (q : ℤ) - (ac : ℤ) - 3 * rem - (a : ℤ)) -
              cumulative d (128 - (ac : ℤ) - (a : ℤ)) +
              cumulative (d - rem) (128 - (ac : ℤ) - (a : ℤ)) := fun a ha => by
        have ha' := Finset.mem_range.mp ha
        have ha359 : ac + a < 359 := by omega
        dsimp only [bval]; rw [dite_eq_left ha359]
        have ht_nn : 0 ≤ targetCount (initialFlag230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩)) := by
          rw [← K1_13_2_2_4.proof K1_13_2_2_2.proof]; positivity
        have hble : (bound230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩) : ℤ) ≤
            targetCount (initialFlag230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩)) := by
          unfold bound230; dsimp only
          split_ifs
          · exact ht_nn
          · have hK : kernelLower (initialFlag230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩)) =
                oldCount (initialFlag230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩)) -
                  targetCount (initialFlag230 (⟨q, hq'⟩, ⟨ac + a, ha359⟩)) := by
              unfold kernelLower initialFlag230 rowFlag230; dsimp only
              have h1 : ¬ ((min q 129 : ℕ) : ℤ) < 0 := by omega
              simp [h1]
            rw [hK]; omega
        refine hble.trans (le_of_eq ?_)
        rw [targetCount_eq]; unfold targetCountI initialFlag230 rowFlag230; dsimp only
        have hbal : (359 - (q : ℤ) - ((ac + a : ℕ) : ℤ) - 1) - (129 - ((ac + a : ℕ) : ℤ)) + d = bal := by
          dsimp [bal]; push_cast; ring
        rw [hbal]
        by_cases hb : bal < 0
        · simp [hb]
        · simp only [hb, ite_false, ← cumulative_eq]
          change cumulative d (359 - (q : ℤ) - ((ac + a : ℕ) : ℤ) - 1) -
              cumulative (d - (min d (bal / 4) + 1))
                (359 - (q : ℤ) - ((ac + a : ℕ) : ℤ) - 1 - 3 * (min d (bal / 4) + 1)) -
              cumulative d (129 - ((ac + a : ℕ) : ℤ) - 1) +
              cumulative (d - (min d (bal / 4) + 1)) (129 - ((ac + a : ℕ) : ℤ) - 1) = _
          have h1 : 359 - (q : ℤ) - ((ac + a : ℕ) : ℤ) - 1 = 358 - (q : ℤ) - (ac : ℤ) - (a : ℤ) := by push_cast; ring
          have h2 : 358 - (q : ℤ) - (ac : ℤ) - (a : ℤ) - 3 * (min d (bal / 4) + 1) =
              358 - (q : ℤ) - (ac : ℤ) - 3 * (min d (bal / 4) + 1) - (a : ℤ) := by ring
          have h3 : 129 - ((ac + a : ℕ) : ℤ) - 1 = 128 - (ac : ℤ) - (a : ℤ) := by push_cast; ring
          rw [h1, h2, h3]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_tgt) (by decide)).trans (le_of_eq ?_)
      change 24 * ∑ a ∈ range (a_end - ac), (if bal < 0 then 0 else
            let rem := min d (bal / 4) + 1
            cumulative d (358 - (q : ℤ) - (ac : ℤ) - (a : ℤ)) -
              cumulative (d - rem) (358 - (q : ℤ) - (ac : ℤ) - 3 * rem - (a : ℤ)) -
              cumulative d (128 - (ac : ℤ) - (a : ℤ)) +
              cumulative (d - rem) (128 - (ac : ℤ) - (a : ℤ))) =
        if bal < 0 then 0 else
          let rem := min d (bal / 4) + 1
          let u := 358 - (q : ℤ) - (ac : ℤ)
          let v := 128 - (ac : ℤ)
          fwin230 d u (a_end - ac) - fwin230 (d - rem) (u - 3 * rem) (a_end - ac) -
            fwin230 d v (a_end - ac) + fwin230 (d - rem) v (a_end - ac)
      by_cases hb : bal < 0
      · simp [hb]
      · simp only [hb, ite_false]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, fcumLead230_range]
  have h2 := h1.trans rank230_chk
  have hcast : ((∑ i : BlockIndex230, bound230 i : ℕ) : ℤ) = ∑ i : BlockIndex230, (bound230 i : ℤ) := by
    push_cast; rfl
  omega


/- A small subset of blocks has a stronger kernel bound after removing
   powers of the first factor. Keep the original uniform bound elsewhere. -/
open K1_13_2 (residualFlag factorFlag)

private def tuned230 (i : BlockIndex230) (p : ℕ) : ℕ :=
  let F := initialFlag230 i
  (oldCount F - kernelLower { F with degree := F.degree - p }).toNat

private def rank230 (i : BlockIndex230) := Module.finrank Geom (LinearMap.range (originBlock230 i))

private theorem rank230_le (i : BlockIndex230) (p : ℕ) : rank230 i ≤ tuned230 i p := by
  let F := initialFlag230 i
  let A := activeFlag230 i
  let power : Fin 11 → ℕ := fun j => if j = 0 then p else 0
  have hres : residualFlag F power = { F with degree := F.degree - p } := by
    simp [residualFlag, power, factorFlag]
  have hOrigin := origin_block_rank230 i
  change rank230 i ≤ Module.finrank Geom (LinearMap.range (flagContact A)) at hOrigin
  have hCols := K1_13_2_2_3.proof K1_13_2_2_2.proof
  have hRows := K1_13_2_2_4.proof K1_13_2_2_2.proof
  have hKernel1 := lower_le_kernel (residualFlag F power)
    (hCols (residualFlag F power)) (hRows (residualFlag F power))
  obtain ⟨f, hf⟩ := K1_13_2_2_5.proof F power
  have hInj := LinearMap.finrank_le_finrank_of_injective (f := f) hf
  have hsub : LinearMap.range (flagContact A) ≤ LinearMap.range (flagContact F) := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨u.1, fun e he => ?_⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := u.2 he
    exact ⟨h1, h2, h3.trans (min_le_left _ _), h4⟩
  have hRank := Submodule.finrank_mono hsub
  change Module.finrank Geom (LinearMap.range (flagContact A)) ≤
    Module.finrank Geom (LinearMap.range (flagContact F)) at hRank
  have hNullity := (flagContact F).finrank_range_add_finrank_ker
  rw [finrank_oldSpace] at hNullity
  have hFullCols := hCols F
  change rank230 i ≤ (oldCount F - kernelLower { F with degree := F.degree - p }).toNat
  rw [← hres]
  omega

private abbrev Saving230 := BlockIndex230 × ℕ × ℕ

private def selected230 : List Saving230 :=
  [((245, 21), 26, 644),
   ((247, 20), 28, 784),
   ((248, 20), 27, 712),
   ((249, 19), 30, 948),
   ((249, 20), 26, 644),
   ((250, 19), 29, 864),
   ((251, 18), 32, 1128),
   ((251, 19), 28, 784),
   ((252, 18), 31, 1036),
   ((252, 19), 27, 712),
   ((253, 17), 34, 1335),
   ((253, 18), 30, 948),
   ((253, 19), 26, 644),
   ((254, 17), 33, 1229),
   ((254, 18), 29, 864),
   ((255, 16), 36, 1560),
   ((255, 17), 32, 1128),
   ((255, 18), 28, 784),
   ((256, 16), 35, 1445),
   ((256, 17), 31, 1036),
   ((256, 18), 27, 712),
   ((257, 15), 38, 1815),
   ((257, 16), 34, 1335),
   ((257, 17), 30, 948),
   ((257, 18), 26, 644),
   ((258, 15), 37, 1685),
   ((258, 16), 33, 1229),
   ((258, 17), 29, 864),
   ((259, 14), 40, 2090),
   ((259, 15), 36, 1560),
   ((259, 16), 32, 1128),
   ((259, 17), 28, 784),
   ((260, 14), 39, 1950),
   ((260, 15), 35, 1445),
   ((260, 16), 31, 1036),
   ((260, 17), 27, 712),
   ((261, 13), 46, 2399),
   ((261, 14), 38, 1815),
   ((261, 15), 34, 1335),
   ((261, 16), 30, 948),
   ((261, 17), 26, 644),
   ((262, 13), 41, 2241),
   ((262, 14), 37, 1685),
   ((262, 15), 33, 1229),
   ((262, 16), 29, 864),
   ((263, 12), 48, 2219),
   ((263, 13), 40, 2090),
   ((263, 14), 36, 1560),
   ((263, 15), 32, 1128),
   ((263, 16), 28, 784),
   ((264, 12), 43, 2560),
   ((264, 13), 39, 1950),
   ((264, 14), 35, 1445),
   ((264, 15), 31, 1036),
   ((264, 16), 27, 712),
   ((265, 11), 50, 2031),
   ((265, 12), 42, 2398),
   ((265, 13), 38, 1815),
   ((265, 14), 34, 1335),
   ((265, 15), 30, 948),
   ((265, 16), 26, 644),
   ((266, 11), 49, 2427),
   ((266, 12), 41, 2241),
   ((266, 13), 37, 1685),
   ((266, 14), 33, 1229),
   ((266, 15), 29, 864),
   ((267, 10), 52, 1844),
   ((267, 11), 44, 2728),
   ((267, 12), 40, 2090),
   ((267, 13), 36, 1560),
   ((267, 14), 32, 1128),
   ((267, 15), 28, 784),
   ((268, 10), 51, 2205),
   ((268, 11), 43, 2560),
   ((268, 12), 39, 1950),
   ((268, 13), 35, 1445),
   ((268, 14), 31, 1036),
   ((268, 15), 27, 712),
   ((269, 9), 54, 1660),
   ((269, 10), 46, 2568),
   ((269, 11), 42, 2398),
   ((269, 12), 38, 1815),
   ((269, 13), 34, 1335),
   ((269, 14), 30, 948),
   ((269, 15), 26, 644),
   ((270, 8), 61, 1216),
   ((270, 9), 53, 1985),
   ((270, 10), 45, 2908),
   ((270, 11), 41, 2241),
   ((270, 12), 37, 1685),
   ((270, 13), 33, 1229),
   ((270, 14), 29, 864),
   ((271, 7), 64, 931),
   ((271, 8), 56, 1480),
   ((271, 9), 52, 2314),
   ((271, 10), 44, 2728),
   ((271, 11), 40, 2090),
   ((271, 12), 36, 1560),
   ((271, 13), 32, 1128),
   ((271, 14), 28, 784),
   ((272, 6), 67, 707),
   ((272, 7), 63, 1104),
   ((272, 8), 55, 1767),
   ((272, 9), 47, 2643),
   ((272, 10), 43, 2560),
   ((272, 11), 39, 1950),
   ((272, 12), 35, 1445),
   ((272, 13), 31, 1036),
   ((272, 14), 27, 712),
   ((273, 6), 66, 843),
   ((273, 7), 58, 1307),
   ((273, 8), 54, 2061),
   ((273, 9), 46, 2968),
   ((273, 10), 42, 2398),
   ((273, 11), 38, 1815),
   ((273, 12), 34, 1335),
   ((273, 13), 30, 948),
   ((273, 14), 26, 644),
   ((274, 6), 65, 989),
   ((274, 7), 57, 1555),
   ((274, 8), 49, 2357),
   ((274, 9), 45, 2908),
   ((274, 10), 41, 2241),
   ((274, 11), 37, 1685),
   ((274, 12), 33, 1229),
   ((274, 13), 29, 864),
   ((275, 5), 68, 731),
   ((275, 6), 64, 1146),
   ((275, 7), 56, 1812),
   ((275, 8), 48, 2652),
   ((275, 9), 44, 2728),
   ((275, 10), 40, 2090),
   ((275, 11), 36, 1560),
   ((275, 12), 32, 1128),
   ((275, 13), 28, 784),
   ((276, 5), 66, 855),
   ((276, 6), 59, 1349),
   ((276, 7), 55, 2074),
   ((276, 8), 47, 2942),
   ((276, 9), 43, 2560),
   ((276, 10), 39, 1950),
   ((276, 11), 35, 1445),
   ((276, 12), 31, 1036),
   ((276, 13), 27, 712),
   ((277, 5), 65, 988),
   ((277, 6), 58, 1568),
   ((277, 7), 50, 2337),
   ((277, 8), 46, 3094),
   ((277, 9), 42, 2398),
   ((277, 10), 38, 1815),
   ((277, 11), 34, 1335),
   ((277, 12), 30, 948),
   ((277, 13), 26, 644),
   ((278, 4), 65, 727),
   ((278, 5), 61, 1152),
   ((278, 6), 57, 1794),
   ((278, 7), 49, 2597),
   ((278, 8), 45, 2908),
   ((278, 9), 41, 2241),
   ((278, 10), 37, 1685),
   ((278, 11), 33, 1229),
   ((278, 12), 29, 864),
   ((279, 4), 64, 841),
   ((279, 5), 60, 1331),
   ((279, 6), 52, 2024),
   ((279, 7), 48, 2853),
   ((279, 8), 44, 2728),
   ((279, 9), 40, 2090),
   ((279, 10), 36, 1560),
   ((279, 11), 32, 1128),
   ((279, 12), 28, 784),
   ((280, 4), 63, 965),
   ((280, 5), 59, 1520),
   ((280, 6), 51, 2253),
   ((280, 7), 47, 3105),
   ((280, 8), 43, 2560),
   ((280, 9), 39, 1950),
   ((280, 10), 35, 1445),
   ((280, 11), 31, 1036),
   ((280, 12), 27, 712),
   ((281, 3), 66, 687),
   ((281, 4), 62, 1103),
   ((281, 5), 58, 1715),
   ((281, 6), 50, 2479),
   ((281, 7), 46, 3094),
   ((281, 8), 42, 2398),
   ((281, 9), 38, 1815),
   ((281, 10), 34, 1335),
   ((281, 11), 30, 948),
   ((281, 12), 26, 644),
   ((282, 3), 65, 783),
   ((282, 4), 61, 1253),
   ((282, 5), 53, 1912),
   ((282, 6), 49, 2701),
   ((282, 7), 45, 2908),
   ((282, 8), 41, 2241),
   ((282, 9), 37, 1685),
   ((282, 10), 33, 1229),
   ((282, 11), 29, 864),
   ((283, 3), 64, 885),
   ((283, 4), 60, 1412),
   ((283, 5), 52, 2107),
   ((283, 6), 48, 2920),
   ((283, 7), 44, 2728),
   ((283, 8), 40, 2090),
   ((283, 9), 36, 1560),
   ((283, 10), 32, 1128),
   ((283, 11), 28, 784),
   ((284, 3), 63, 996),
   ((284, 4), 55, 1575),
   ((284, 5), 51, 2299),
   ((284, 6), 47, 3135),
   ((284, 7), 43, 2560),
   ((284, 8), 39, 1950),
   ((284, 9), 35, 1445),
   ((284, 10), 31, 1036),
   ((284, 11), 27, 712),
   ((285, 2), 66, 666),
   ((285, 3), 62, 1117),
   ((285, 4), 54, 1739),
   ((285, 5), 50, 2488),
   ((285, 6), 46, 3094),
   ((285, 7), 42, 2398),
   ((285, 8), 38, 1815),
   ((285, 9), 34, 1335),
   ((285, 10), 30, 948),
   ((285, 11), 26, 644),
   ((286, 2), 65, 746),
   ((286, 3), 61, 1245),
   ((286, 4), 53, 1900),
   ((286, 5), 49, 2674),
   ((286, 6), 45, 2908),
   ((286, 7), 41, 2241),
   ((286, 8), 37, 1685),
   ((286, 9), 33, 1229),
   ((286, 10), 29, 864),
   ((287, 2), 64, 831),
   ((287, 3), 56, 1376),
   ((287, 4), 52, 2059),
   ((287, 5), 48, 2857),
   ((287, 6), 44, 2728),
   ((287, 7), 40, 2090),
   ((287, 8), 36, 1560),
   ((287, 9), 32, 1128),
   ((287, 10), 28, 784),
   ((288, 2), 63, 922),
   ((288, 3), 55, 1506),
   ((288, 4), 51, 2215),
   ((288, 5), 47, 3037),
   ((288, 6), 43, 2560),
   ((288, 7), 39, 1950),
   ((288, 8), 35, 1445),
   ((288, 9), 31, 1036),
   ((288, 10), 27, 712),
   ((289, 2), 58, 1019),
   ((289, 3), 54, 1634),
   ((289, 4), 50, 2369),
   ((289, 5), 46, 3094),
   ((289, 6), 42, 2398),
   ((289, 7), 38, 1815),
   ((289, 8), 34, 1335),
   ((289, 9), 30, 948),
   ((289, 10), 26, 644),
   ((290, 2), 57, 1117),
   ((290, 3), 53, 1760),
   ((290, 4), 49, 2520),
   ((290, 5), 45, 2908),
   ((290, 6), 41, 2241),
   ((290, 7), 37, 1685),
   ((290, 8), 33, 1229),
   ((290, 9), 29, 864),
   ((291, 1), 64, 671),
   ((291, 2), 56, 1214),
   ((291, 3), 52, 1884),
   ((291, 4), 48, 2669),
   ((291, 5), 44, 2728),
   ((291, 6), 40, 2090),
   ((291, 7), 36, 1560),
   ((291, 8), 32, 1128),
   ((291, 9), 28, 784),
   ((292, 1), 59, 736),
   ((292, 2), 55, 1309),
   ((292, 3), 51, 2006),
   ((292, 4), 47, 2815),
   ((292, 5), 43, 2560),
   ((292, 6), 39, 1950),
   ((292, 7), 35, 1445),
   ((292, 8), 31, 1036),
   ((292, 9), 27, 712),
   ((293, 1), 58, 801),
   ((293, 2), 54, 1403),
   ((293, 3), 50, 2126),
   ((293, 4), 46, 2959),
   ((293, 5), 42, 2398),
   ((293, 6), 38, 1815),
   ((293, 7), 34, 1335),
   ((293, 8), 30, 948),
   ((293, 9), 26, 644),
   ((294, 1), 57, 865),
   ((294, 2), 53, 1495),
   ((294, 3), 49, 2244),
   ((294, 4), 45, 2908),
   ((294, 5), 41, 2241),
   ((294, 6), 37, 1685),
   ((294, 7), 33, 1229),
   ((294, 8), 29, 864),
   ((295, 1), 56, 928),
   ((295, 2), 52, 1586),
   ((295, 3), 48, 2360),
   ((295, 4), 44, 2728),
   ((295, 5), 40, 2090),
   ((295, 6), 36, 1560),
   ((295, 7), 32, 1128),
   ((295, 8), 28, 784),
   ((296, 1), 55, 990),
   ((296, 2), 51, 1675),
   ((296, 3), 47, 2474),
   ((296, 4), 43, 2560),
   ((296, 5), 39, 1950),
   ((296, 6), 35, 1445),
   ((296, 7), 31, 1036),
   ((296, 8), 27, 712),
   ((297, 1), 54, 1051),
   ((297, 2), 50, 1763),
   ((297, 3), 46, 2586),
   ((297, 4), 42, 2398),
   ((297, 5), 38, 1815),
   ((297, 6), 34, 1335),
   ((297, 7), 30, 948),
   ((297, 8), 26, 644),
   ((298, 1), 53, 1111),
   ((298, 2), 49, 1849),
   ((298, 3), 45, 2696),
   ((298, 4), 41, 2241),
   ((298, 5), 37, 1685),
   ((298, 6), 33, 1229),
   ((298, 7), 29, 864),
   ((299, 1), 52, 1170),
   ((299, 2), 48, 1934),
   ((299, 3), 44, 2728),
   ((299, 4), 40, 2090),
   ((299, 5), 36, 1560),
   ((299, 6), 32, 1128),
   ((299, 7), 28, 784),
   ((300, 1), 51, 1228),
   ((300, 2), 47, 2017),
   ((300, 3), 43, 2560),
   ((300, 4), 39, 1950),
   ((300, 5), 35, 1445),
   ((300, 6), 31, 1036),
   ((300, 7), 27, 712),
   ((301, 1), 50, 1285),
   ((301, 2), 46, 2099),
   ((301, 3), 42, 2398),
   ((301, 4), 38, 1815),
   ((301, 5), 34, 1335),
   ((301, 6), 30, 948),
   ((302, 1), 49, 1341),
   ((302, 2), 45, 2179),
   ((302, 3), 41, 2241),
   ((302, 4), 37, 1685),
   ((302, 5), 33, 1229),
   ((302, 6), 29, 864),
   ((303, 1), 48, 1396),
   ((303, 2), 44, 2258),
   ((303, 3), 40, 2090),
   ((303, 4), 36, 1560),
   ((303, 5), 32, 1128),
   ((303, 6), 28, 784),
   ((304, 0), 51, 668),
   ((304, 1), 47, 1450),
   ((304, 2), 43, 2335),
   ((304, 3), 39, 1950),
   ((304, 4), 35, 1445),
   ((304, 5), 31, 1036),
   ((304, 6), 27, 712),
   ((305, 0), 50, 696),
   ((305, 1), 46, 1503),
   ((305, 2), 42, 2398),
   ((305, 3), 38, 1815),
   ((305, 4), 34, 1335),
   ((305, 5), 30, 948),
   ((306, 0), 49, 723),
   ((306, 1), 45, 1555),
   ((306, 2), 41, 2241),
   ((306, 3), 37, 1685),
   ((306, 4), 33, 1229),
   ((306, 5), 29, 864),
   ((307, 0), 48, 750),
   ((307, 1), 44, 1606),
   ((307, 2), 40, 2090),
   ((307, 3), 36, 1560),
   ((307, 4), 32, 1128),
   ((307, 5), 28, 784),
   ((308, 0), 47, 776),
   ((308, 1), 43, 1656),
   ((308, 2), 39, 1950),
   ((308, 3), 35, 1445),
   ((308, 4), 31, 1036),
   ((308, 5), 27, 712)]

private def savingOK230 (x : Saving230) : Bool :=
  decide (tuned230 x.1 x.2.1 + x.2.2 ≤ bound230 x.1)

private theorem selected230_nodup : (selected230.map Prod.fst).Nodup := by decide +kernel
private theorem selected230_ok : selected230.all savingOK230 = true := by decide +kernel
private theorem selected230_sum : (selected230.map (fun x => x.2.2)).sum = 630578 := by decide +kernel

private def gain230 (i : BlockIndex230) := bound230 i - rank230 i

private theorem sum_gain230 (xs : List Saving230) (h : xs.all savingOK230 = true) :
    (xs.map (fun x => x.2.2)).sum ≤ ((xs.map Prod.fst).map gain230).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ (ih h.2)
    have hx : tuned230 x.1 x.2.1 + x.2.2 ≤ bound230 x.1 := of_decide_eq_true h.1
    have := rank230_le x.1 x.2.1
    unfold gain230
    omega

private theorem charge230 : ∑ i : BlockIndex230, rank230 i ≤ 1040361347 := by
  have h := sum_gain230 selected230 selected230_ok
  rw [selected230_sum, ← List.sum_toFinset gain230 selected230_nodup] at h
  have h1 : 630578 ≤ ∑ i : BlockIndex230, gain230 i :=
    h.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have h2 : (∑ i : BlockIndex230, rank230 i) + (∑ i : BlockIndex230, gain230 i) ≤ 1040991925 := by
    rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum ?_) rankCharge230_le
    intro i _
    have hi : rank230 i ≤ bound230 i := origin_block_rank_bound230 i
    unfold gain230
    omega
  omega

private theorem local_rank230 (x y : Geom) :
    Module.finrank Geom (LinearMap.range ((localConstraintAt 230 x y).domRestrict space230)) ≤ 1040361347 := by
  let ranges (i : BlockIndex230) : Submodule Geom Local := LinearMap.range (originBlock230 i)
  have hfin_i : ∀ i : BlockIndex230, Module.Finite Geom (ranges i) := fun i => by
    dsimp only [ranges]; infer_instance
  have htr (Q : space230) : globalPointTranslation x y Q.1 ∈ space230 := by
    rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have preserve {w : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w ≤ n) :
        ∀ a ∈ (globalPointTranslation x y (monomial e (Q.1.coeff e))).support, a.weight w ≤ n :=
      mem_restrictWeightAtMost.mp
        (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
          x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
    intro a ha
    have he' := Q.2 he
    exact ⟨preserve he'.1 a ha, preserve he'.2.1 a ha, preserve he'.2.2 a ha⟩
  have hcover : LinearMap.range ((localConstraintAt 230 x y).domRestrict space230) ≤ Finset.univ.sup ranges := by
    rintro _ ⟨Q, rfl⟩
    change localConstraintAt 230 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space230 := htr Q
    change localConstraintAt 230 0 0 R ∈ _
    rw [congrArg (localConstraintAt 230 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 230
    · have he' := hR he
      let grade := e.weight jetDegreeWeight
      let idx := e.weight jetDerivativeWeight
      let i : BlockIndex230 := (⟨grade, by have := he'.1; omega⟩, ⟨e none + (129 - idx), by have := he'.2.1; omega⟩)
      have hw := weight_le_add_mul_totalJetDegree 133433 e
      change e.weight (differentialWeight 133433) ≤ e none + 133433 * grade at hw
      have hi : e ∈ blockExponents230 i := by
        refine ⟨⟨he'.1, he'.2.1, he'.2.2, ?_⟩, hx, rfl, ?_⟩
        · have := he'.1; unfold cutoff230; omega
        · change (e none : ℤ) - idx = ((e none + (129 - idx) : ℕ) : ℤ) - 129; have := he'.2.1; omega
      exact (Finset.le_sup (f := ranges) (Finset.mem_univ i))
        ⟨⟨monomial e (R.coeff e), (monomial_mem_restrictSupport Geom).mpr (Or.inl hi)⟩, rfl⟩
    · have h0 : localConstraintAt 230 0 0 (monomial e (R.coeff e)) = 0 := by
        change weightedTruncation (localContactWeight 3) 230
          (bind₁ (unscaledLocalImage 3 0 0) (monomial e (R.coeff e))) = 0
        apply (weightedTruncation_eq_zero_iff _ _ _).mpr
        refine bind₁_mem_restrictWeightedOrder (w := fun v : JetVariable 3 => v.elim 1 (fun _ => 0)) ?_ ?_
        · intro v; cases v with
          | none =>
            simpa only [unscaledLocalImage, map_zero, zero_add, Option.elim_none] using
              (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) (by rfl))
          | some j => simp
        · exact (monomial_mem_restrictWeightedOrder _ _ _ _).mpr
            (Or.inl (by simpa only [Finsupp.weight_elim_one_zero] using Nat.le_of_not_gt hx))
      rw [h0]; exact Submodule.zero_mem _
  have hfin_sup : ∀ s : Finset BlockIndex230, Module.Finite Geom ↥(s.sup ranges) ∧
      Module.finrank Geom ↥(s.sup ranges) ≤ ∑ i ∈ s, Module.finrank Geom (ranges i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.sum_empty]
      exact ⟨inferInstance, by simp⟩
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have _ := hfin_i a
      have _ := ih.1
      refine ⟨Submodule.finite_sup (ranges a) (s.sup ranges), ?_⟩
      exact (Submodule.finrank_add_le_finrank_add_finrank (ranges a) (s.sup ranges)).trans
        (Nat.add_le_add_left ih.2 _)
  have _ := (hfin_sup Finset.univ).1
  have h1 := Submodule.finrank_mono hcover
  have h2 := (hfin_sup Finset.univ).2
  exact h1.trans (h2.trans charge230)

private theorem finrank_source230_ge : 273215815266526 ≤ Module.finrank Geom Source230 := by
  -- Bijection from `eulerSpace5 230 179613 133433 308 129 0` into `Source230` (since `e (some 4) = 0`)!
  let drop4 (e : Option (Fin 5) →₀ ℕ) : SourceExponent :=
    Finsupp.equivFunOnFinite.symm (fun v => match v with
      | none => e none
      | some j => e (some j.castSucc))
  have hdrop_mem {e : Option (Fin 5) →₀ ℕ} (he : EulerEligible5 230 179613 133433 308 129 0 e) :
      drop4 e ∈ sourceExponents230 := by
    have h4 : e (some 4) = 0 := by have := he.1.2.2; omega
    have hdeg : (drop4 e).weight jetDegreeWeight = e.weight (jetDegreeWeight (d := 4)) := by
      rw [source_grade230, source_jetDegree5]
      simp [drop4, Fin.sum_univ_five, Fin.sum_univ_four, h4]
    have hidx : (drop4 e).weight jetDerivativeWeight = e.weight (jetDerivativeWeight (d := 4)) := by
      rw [source_index230, source_jetDerivative5]
      simp [drop4, Fin.sum_univ_five, Fin.sum_univ_four, h4]
    have htop : (drop4 e).weight topWeight ≤ 43 := by
      have h1 : (drop4 e).weight topWeight = (drop4 e) (some 3) := by
        simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul]
      rw [h1]; have hj := he.1.2.1; rw [← hidx, source_index230] at hj; omega
    have hdw : (drop4 e).weight (differentialWeight 133433) = e.weight (differentialWeight (d := 4) 133433) := by
      have h5 := differentialWeight5_add_idx (D := 133433) (by decide) e
      have h4' : (drop4 e).weight (differentialWeight (d := 3) 133433) + (drop4 e).weight jetDerivativeWeight =
          (drop4 e) none + 133433 * (drop4 e).weight jetDegreeWeight := by
        have hdw3 : differentialWeight (d := 3) 133433 = fun v => v.elim 1 (fun i => 133433 - i.val) := by
          ext v; cases v <;> simp [differentialWeight]
        rw [hdw3, source_grade230, source_index230]
        simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Option.elim_none,
          Option.elim_some, smul_eq_mul, mul_one]
        rw [Fin.sum_univ_four]
        have h0 : ((0 : Fin 4) : ℕ) = 0 := rfl
        have h1 : ((1 : Fin 4) : ℕ) = 1 := rfl
        have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
        have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
        rw [h0, h1, h2, h3]
        have h133 : (133433 - 0 = 133433) ∧ (133433 - 1 = 133432) ∧ (133433 - 2 = 133431) ∧ (133433 - 3 = 133430) := by
          omega
        rw [h133.1, h133.2.1, h133.2.2.1, h133.2.2.2]; ring
      have hnone : (drop4 e) none = e none := by simp [drop4]
      omega
    exact ⟨hdeg.symm ▸ he.1.1, hidx.symm ▸ he.1.2.1, htop, by unfold cutoff230; have := he.2; omega⟩
  let E5 := restrictSupport Geom {e | EulerEligible5 230 179613 133433 308 129 0 e}
  let φ : E5 →ₗ[Geom] Source230 :=
    (basisRestrictSupport Geom {e | EulerEligible5 230 179613 133433 308 129 0 e}).constr Geom fun e =>
      ⟨monomial (drop4 e.val) 1, (monomial_mem_restrictSupport Geom).mpr (Or.inl (hdrop_mem e.property))⟩
  have hφ_inj : Function.Injective φ := by
    have hdrop_inj : Set.InjOn drop4 {e | EulerEligible5 230 179613 133433 308 129 0 e} := by
      intro a ha b hb heq
      have ha4 : a (some 4) = 0 := by have := ha.1.2.2; omega
      have hb4 : b (some 4) = 0 := by have := hb.1.2.2; omega
      ext v; cases v with
      | none => exact congrArg (fun f : SourceExponent => f none) heq
      | some j =>
        fin_cases j
        · exact congrArg (fun f : SourceExponent => f (some 0)) heq
        · exact congrArg (fun f : SourceExponent => f (some 1)) heq
        · exact congrArg (fun f : SourceExponent => f (some 2)) heq
        · exact congrArg (fun f : SourceExponent => f (some 3)) heq
        · exact ha4.trans hb4.symm
    suffices h0 : ∀ z : E5, φ z = 0 → z = 0 by
      intro x y hxy; exact sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, hxy, sub_self]))
    intro z hz
    set B := basisRestrictSupport Geom {e | EulerEligible5 230 179613 133433 308 129 0 e}
    have hrep : ∑ e ∈ (B.repr z).support, (B.repr z) e • B e = z := by
      have := B.linearCombination_repr z
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at this
    rw [← hrep] at hz ⊢
    rw [map_sum] at hz
    have hcoeff0 : ∀ e ∈ (B.repr z).support, (B.repr z) e = 0 := by
      intro e he
      have hc := congrArg (fun p : Source230 => p.1.coeff (drop4 e.val)) hz
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, AddMonoidAlgebra.coeff_zero] at hc
      rw [Finset.sum_eq_single e] at hc
      · have hfe : (φ (B e)).1 = monomial (drop4 e.val) 1 :=
          congrArg Subtype.val (B.constr_basis Geom _ e)
        rw [hfe, MvPolynomial.coeff_monomial, if_pos rfl] at hc; simpa using hc
      · intro j _ hje
        have hfj : (φ (B j)).1 = monomial (drop4 j.val) 1 :=
          congrArg Subtype.val (B.constr_basis Geom _ j)
        have hne : drop4 j.val ≠ drop4 e.val := fun h => hje (Subtype.ext (hdrop_inj j.property e.property h))
        rw [hfj, MvPolynomial.coeff_monomial, ite_eq_right hne, smul_zero]
      · intro hne; exact (hne he).elim
    exact Finset.sum_eq_zero fun e he => by rw [hcoeff0 e he, zero_smul]
  have : Module.Finite Geom E5 :=
    eulerSpace5_finite 230 179613 133433 308 129 0 (by decide)
  have hle : Module.finrank Geom (eulerSpace5 230 179613 133433 308 129 0) ≤
      Module.finrank Geom Source230 := LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hge := finrank_eulerSpace5_ge 230 179613 133433 308 129 0 (by decide)
  have heq : fsum (fun s =>
        24 * ((230 * 179613 : ℤ) - 133433 * (s : ℤ)) * flayerCard5 s 129 0 + flayerIdx24 s 129 0) 0 309 =
      ∑ s ∈ range 309,
        (24 * ((230 * 179613 : ℤ) - 133433 * (s : ℤ)) * layerCard5 s 129 0 + layerIdx24 s 129 0) := by
    rw [fsum_zero_eq_sum_range]; simp only [flayerCard5_eq, flayerIdx24_eq]
  have h2 := (heq ▸ dim230_chk).trans hge
  omega

private def jetColumns230 : Finset JetExp :=
  (range 309).biUnion fun s => K1_13_2_2.cumulativeColumns (s : ℤ) 129

private theorem jetColumns230_card : jetColumns230.card = symCount230 := by
  have hdisj : Set.PairwiseDisjoint (↑(range 309) : Set ℕ)
      (fun s => K1_13_2_2.cumulativeColumns (s : ℤ) 129) := by
    intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e h1 h2
    rw [K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq] at h1 h2
    omega
  rw [jetColumns230, Finset.card_biUnion hdisj]
  have hcast : ((∑ s ∈ range 309, (K1_13_2_2.cumulativeColumns (s : ℤ) 129).card : ℕ) : ℤ) = (symCount230 : ℤ) := by
    rw [← symCount230_chk, fsum_zero_eq_sum_range, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [K1_13_2_2_2.proof, flayerCard5_eq]; unfold layerCard5; simp
  exact_mod_cast hcast

private theorem local_range_finite230 (x y : Geom) :
    Module.Finite Geom (LinearMap.range ((localConstraintAt 230 x y).domRestrict space230)) := by
  have hsub2 : LinearMap.range ((localConstraintAt 230 x y).domRestrict space230) ≤
      LinearMap.range ((localConstraintAt 230 0 0).domRestrict Source230) := by
    rintro _ ⟨Q, rfl⟩
    change localConstraintAt 230 x y Q.1 ∈ _
    rw [localConstraintAt_eq_zero_globalPointTranslation]
    let R := globalPointTranslation x y Q.1
    have hR : R ∈ space230 := by
      change globalPointTranslation x y Q.1 ∈ space230
      rw [congrArg (globalPointTranslation x y) Q.1.as_sum, map_sum]
      refine Submodule.sum_mem _ fun e he => ?_
      have preserve {w' : JetVariable 3 → ℕ} {n : ℕ} (h : e.weight w' ≤ n) :
          ∀ a ∈ (globalPointTranslation x y (monomial e (Q.1.coeff e))).support, a.weight w' ≤ n :=
        mem_restrictWeightAtMost.mp
          (globalPointTranslation_mem_restrictWeightAtMost (Nat.zero_le _) (Nat.zero_le _)
            x y ((monomial_mem_restrictWeightAtMost _ _ _ _).mpr (Or.inl h)))
      intro a ha; have he' := Q.2 he
      exact ⟨preserve he'.1 a ha, preserve he'.2.1 a ha, preserve he'.2.2 a ha⟩
    change localConstraintAt 230 0 0 R ∈ _
    rw [congrArg (localConstraintAt 230 0 0) R.as_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hx : e none < 230
    · have he' := hR he
      have hw := weight_le_add_mul_totalJetDegree 133433 e
      change e.weight (differentialWeight 133433) ≤ e none + 133433 * e.weight jetDegreeWeight at hw
      exact ⟨⟨monomial e (R.coeff e), (monomial_mem_restrictSupport Geom).mpr
        (Or.inl ⟨he'.1, he'.2.1, he'.2.2, by have := he'.1; unfold cutoff230; omega⟩)⟩, rfl⟩
    · have h0 : localConstraintAt 230 0 0 (monomial e (R.coeff e)) = 0 := by
        change weightedTruncation (localContactWeight 3) 230
          (bind₁ (unscaledLocalImage 3 0 0) (monomial e (R.coeff e))) = 0
        apply (weightedTruncation_eq_zero_iff _ _ _).mpr
        refine bind₁_mem_restrictWeightedOrder (w := fun v : JetVariable 3 => v.elim 1 (fun _ => 0)) ?_ ?_
        · intro v; cases v with
          | none =>
            simpa only [unscaledLocalImage, map_zero, zero_add, Option.elim_none] using
              (X_mem_restrictWeightedOrder (R := Geom) (localContactWeight 3) (localT 3) (m := 1) (by rfl))
          | some j => simp
        · exact (monomial_mem_restrictWeightedOrder _ _ _ _).mpr
            (Or.inl (by simpa only [Finsupp.weight_elim_one_zero] using Nat.le_of_not_gt hx))
      rw [h0]; exact Submodule.zero_mem _
  exact Module.Finite.of_injective (Submodule.inclusion hsub2) (Submodule.inclusion_injective hsub2)

private def nodeMap230 (x y : Geom) : Source230 →ₗ[Geom] Local :=
  (localConstraintAt 230 x y).domRestrict Source230

private def wordMap230 (w : I → K) : Source230 →ₗ[Geom] (I → Local) :=
  LinearMap.pi fun i : I => nodeMap230 (embed (node i)) (embed (w i))

private theorem node_rank230 (x y : Geom) :
    Module.finrank Geom (LinearMap.range (nodeMap230 x y)) ≤ 1040361347 := by
  have _ : Module.Finite Geom (LinearMap.range ((localConstraintAt 230 x y).domRestrict space230)) :=
    local_range_finite230 x y
  have hsub : LinearMap.range (nodeMap230 x y) ≤
      LinearMap.range ((localConstraintAt 230 x y).domRestrict space230) := by
    rintro _ ⟨Q, rfl⟩; exact ⟨⟨Q.1, fun e he => ⟨(Q.2 he).1, (Q.2 he).2.1, (Q.2 he).2.2.1⟩⟩, rfl⟩
  exact (Submodule.finrank_mono hsub).trans (local_rank230 x y)

private theorem sumConstant230 {ι : Type*} [Fintype ι] (c : ℕ) :
    (∑ _ : ι, c) = Fintype.card ι * c := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem word_rank230 (w : I → K) :
    Module.finrank Geom (LinearMap.range (wordMap230 w)) ≤ 262144 * 1040361347 := by
  let nmap (i : I) := nodeMap230 (embed (node i)) (embed (w i))
  let B (i : I) := LinearMap.range (nmap i)
  let f : Source230 →ₗ[Geom] (∀ i, B i) := LinearMap.pi fun i => (nmap i).rangeRestrict
  let g : (∀ i, B i) →ₗ[Geom] (I → Local) := LinearMap.pi fun i => (B i).subtype.comp (LinearMap.proj i)
  have hcomp : wordMap230 w = g.comp f := rfl
  rw [hcomp]
  calc _ ≤ Module.finrank Geom (LinearMap.range g) := Submodule.finrank_mono (LinearMap.range_comp_le_range f g)
    _ ≤ Module.finrank Geom (∀ i, B i) := g.finrank_range_le
    _ = ∑ i, Module.finrank Geom (B i) := Module.finrank_pi_fintype Geom
    _ ≤ ∑ _ : I, (1040361347 : ℕ) := Finset.sum_le_sum fun i _ => node_rank230 _ _
    _ = 262144 * 1040361347 := by
        have hc : Fintype.card I = 262144 := Fintype.card_fin _
        exact (sumConstant230 (ι := I) 1040361347).trans (congrArg (fun n : ℕ => n * 1040361347) hc)

private theorem row_bounds230 (Q : Source230) :
    let P : Row 4 := MvPolynomial.optionEquivRight Geom (Fin 4) Q.1
    InBox (shape P) primaryBox230 ∧
      (∀ m ∈ P.support, (P.coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ cutoff230) ∧
      P.support ⊆ jetColumns230 := by
  let toRow4 : SourcePolynomial ≃ₐ[Geom] Row 4 := MvPolynomial.optionEquivRight Geom (Fin 4)
  have hsupp (m : JetExp) (hm : m ∈ (toRow4 Q.1).support) :
      m.sum (fun _ a => a) ≤ 308 ∧ m.sum (fun i a => i.val * a) ≤ 129 ∧ m 3 ≤ 43 ∧
      ((toRow4 Q.1).coeff m).natDegree + m.sum (fun i a => (bankDegree6977 - i.val) * a) ≤ cutoff230 := by
    let n := ((toRow4 Q.1).coeff m).natDegree
    have hc : Q.1.coeff (m.optionElim n) ≠ 0 := by
      rw [← MvPolynomial.optionEquivRight_coeff_coeff]
      change ((toRow4 Q.1).coeff m).coeff n ≠ 0
      rw [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero]
      exact mem_support_iff.mp hm
    obtain ⟨hb, hj, ht, hw⟩ := Q.2 (mem_support_iff.mpr hc)
    have hG : (m.optionElim n).weight jetDegreeWeight = m.sum (fun _ a => a) := by
      rw [source_grade230, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; simp
    have hI : (m.optionElim n).weight jetDerivativeWeight = m.sum (fun i a => i.val * a) := by
      rw [source_index230, Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four]
      simp
    have hT : (m.optionElim n).weight topWeight = m 3 := by
      simp [Finsupp.weight_eq_sum, Fintype.sum_option, topWeight, Pi.single_apply, smul_eq_mul]
    have hW : (m.optionElim n).weight (differentialWeight 133433) =
        n + m.sum (fun i a => (bankDegree6977 - i.val) * a) := by
      have hdw : differentialWeight (d := 3) 133433 = fun v => v.elim 1 (fun i => 133433 - i.val) := by
        ext v; cases v <;> simp [differentialWeight]
      rw [hdw, Finsupp.weight_eq_sum, Fintype.sum_option,
        Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
      simp only [Option.elim_none, Option.elim_some, smul_eq_mul, mul_one,
        Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some, bankDegree6977]
      congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    exact ⟨hG ▸ hb, hI ▸ hj, hT ▸ ht, hW ▸ hw⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun m hm => (hsupp m hm).2.2.2, fun m hm => ?_⟩
  · exact Finset.sup_le fun m hm => (hsupp m hm).1
  · exact Finset.sup_le fun m hm => (hsupp m hm).2.1
  · unfold shape primaryBox230; dsimp only
    rw [MvPolynomial.degreeOf_eq_sup]; exact Finset.sup_le fun m hm => (hsupp m hm).2.2.1
  · simp only [jetColumns230, Finset.mem_biUnion, Finset.mem_range,
      K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq]
    have h1 := hsupp m hm
    have hs1 : m.weight gradeWeight = m.sum (fun _ a => a) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [gradeWeight]
    have hs2 : m.weight oldWeight = m.sum (fun i a => i.val * a) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
        Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _)]
      simp [oldWeight, mul_comm]
    exact ⟨m.sum (fun _ a => a), by omega, by omega, by omega⟩

theorem row4_230_primary_rank_77 (w : I → K) :
    ∃ e : Fin sourceRank230 → Row 4, LinearIndependent Geom e ∧
      ∀ i, GenBankRow77 w 230 primaryBox230 jetColumns230 cutoff230 (e i) := by
  let toRow4 : SourcePolynomial ≃ₐ[Geom] Row 4 := K1_13_2.toRow
  let lift : LinearMap.ker (wordMap230 w) →ₗ[Geom] Row 4 :=
    toRow4.toLinearMap.comp (Source230.subtype.comp (LinearMap.ker (wordMap230 w)).subtype)
  have hinj : Function.Injective lift := fun a b hab =>
    Subtype.ext (Subtype.ext (toRow4.injective hab))
  have hwr : Module.finrank Geom (LinearMap.range (wordMap230 w)) ≤ 262144 * 1040361347 := word_rank230 w
  have hdim := (wordMap230 w).finrank_range_add_finrank_ker
  have hsrc := finrank_source230_ge
  have hker : sourceRank230 ≤ Module.finrank Geom (LinearMap.ker (wordMap230 w)) := by
    have hnum : 262144 * 1040361347 + sourceRank230 = 273215815266526 := by
      unfold sourceRank230; rfl
    have hle : Module.finrank Geom (LinearMap.range (wordMap230 w)) + sourceRank230 ≤
        Module.finrank Geom (LinearMap.range (wordMap230 w)) +
        Module.finrank Geom (LinearMap.ker (wordMap230 w)) := by
      rw [hdim]
      exact (Nat.add_le_add_right hwr sourceRank230).trans (hnum.le.trans hsrc)
    exact Nat.le_of_add_le_add_left hle
  refine map_independent_family (V := LinearMap.ker (wordMap230 w)) (W := Row 4) (n := sourceRank230)
    lift hinj (GenBankRow77 w 230 primaryBox230 jetColumns230 cutoff230) ?_ hker
  intro Q
  obtain ⟨hbox, hwt, hjets⟩ := row_bounds230 Q.1
  refine ⟨hbox, hwt, hjets, fun i S hS => ?_⟩
  change (Polynomial.X - Polynomial.C (embed (node i))) ^ 230 ∣ atJet (K1_13_2.toRow Q.1.1) S
  rw [K1_13_2.atJet_toRow]
  have hi : SatisfiesLocalConstraints (d := 3) 230 (embed (node i)) (embed (w i)) Q.1.1 :=
    congrFun (LinearMap.mem_ker.mp Q.2) i
  exact pointContact (embed (node i)) (embed (w i)) Q.1.1 S hS hi

private theorem orderAt_C_mul230 (c : Polynomial Geom) (P : Row 4) (S : Polynomial Geom) {r : ℕ}
    (h : OrderAt P S r) : OrderAt (MvPolynomial.C c * P) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (MvPolynomial.C c * P) S = MvPolynomial.C c * K1_13.shiftJet P S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [hsh] at hm
  have hm' : m ∈ (K1_13.shiftJet P S).support := by
    apply MvPolynomial.mem_support_iff.mpr; intro h0
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero])
  exact h m hm'

private theorem orderAt_add230 {P Q : Row 4} {S : Polynomial Geom} {r : ℕ}
    (hP : OrderAt P S r) (hQ : OrderAt Q S r) : OrderAt (P + Q) S r := by
  intro m hm
  have hsh : K1_13.shiftJet (P + Q) S = K1_13.shiftJet P S + K1_13.shiftJet Q S := by
    simp [K1_13.shiftJet, MvPolynomial.eval₂_add]
  rw [hsh] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private theorem orderAt_sum230 {ι : Type*} (s : Finset ι) (f : ι → Row 4) (S : Polynomial Geom) {r : ℕ}
    (h : ∀ i ∈ s, OrderAt (f i) S r) : OrderAt (∑ i ∈ s, f i) S r := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp [K1_13.shiftJet] at hm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderAt_add230 (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Complete `Bank4Data` for **`U_230`** (`Box₄(308, 129, 43)`, arbitrary `shift < 894`,
    `symCount = 16,136,054`, `layerNeed = 10,544,360`). -/
def bank230_77 {w : I → K} {Γ : Finset K} {s : K → Polynomial K}
    (hm : Messages6977 w Γ s) (sh : ℕ) (hsh : sh < maxOrder230) : Bank4Data Γ s := by
  classical
  have h := generic_basis_layers_77 hm 230 (by decide) primaryBox230 jetColumns230
    sourceRank230 maxOrder230 layerNeed230 (by decide) (by decide) (row4_230_primary_rank_77 w)
  let d := h.choose
  let rowGen := h.choose_spec.choose
  have hspec := h.choose_spec.choose_spec
  let U : ℕ → Submodule GenericField GenJets := fun r =>
    Submodule.span GenericField (Set.range fun i : Fin (d r) => toGen (rowGen r i))
  refine
    { box := primaryBox230
      box_ch := by decide
      maxOrder := maxOrder230
      symCount := symCount230
      layerNeed := layerNeed230
      cols := jetColumns230
      hcols_box := fun m hm => by
        simp only [jetColumns230, Finset.mem_biUnion, Finset.mem_range,
          K1_13_2_2.mem_cumulativeColumns, K1_13_2_2.cumulativeExponents, Set.mem_ofPred_eq] at hm
        obtain ⟨s, hs, h1, h2⟩ := hm
        have hs1 : m.sum (fun _ a => a) = m.weight gradeWeight := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl),
            Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp [gradeWeight]
        have hs2 : m.sum (fun i a => i.val * a) = m.weight oldWeight := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _),
            Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp [oldWeight, mul_comm]
        have hm3 : 3 * m 3 ≤ m.weight oldWeight := by
          rw [← hs2, Finsupp.sum_fintype _ _ (fun _ => Nat.mul_zero _), Fin.sum_univ_four]
          change 3 * m 3 ≤ 0 * m 0 + 1 * m 1 + 2 * m 2 + 3 * m 3; omega
        change (m.sum fun _ a => a) ≤ 308 ∧ (m.sum fun i a => i.val * a) ≤ 129 ∧ m 3 ≤ 43
        omega
      d := d
      U := U
      hsum := hspec.1
      hd_le := fun r => by rw [← jetColumns230_card]; exact hspec.2.1 r
      hfin := fun r hr => by
        have hli := (hspec.2.2 r hr).1
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      hsupp := fun r hr P hP => by
        refine Submodule.span_induction (p := fun g _ => g.support ⊆ jetColumns230)
          (fun g hg => ?_) (by simp)
          (fun x y _ _ hx hy => MvPolynomial.support_add.trans (Finset.union_subset hx hy))
          (fun c x _ hx => MvPolynomial.support_smul.trans hx) hP
        obtain ⟨i, rfl⟩ := hg
        intro m hm
        have hm' : m ∈ (rowGen r i).support := by
          rw [MvPolynomial.mem_support_iff] at hm ⊢; intro hc; apply hm
          change (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (rowGen r i)).coeff m = 0
          rw [MvPolynomial.coeff_map, hc, map_zero]
        exact ((hspec.2.2 r hr).2.1 i).2.2.1 hm'
      hclear := fun r hr P hP hP0 => by
        rw [Submodule.mem_span_range_iff_exists_fun] at hP
        obtain ⟨a, rfl⟩ := hP
        have hex_frac (i : Fin (d r)) : ∃ num : Polynomial Geom, ∃ den : nonZeroDivisors (Polynomial Geom),
            a i = IsLocalization.mk' GenericField num den := by
          obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (a i)
          exact ⟨num, den, h.symm⟩
        choose num den hfrac using hex_frac
        let c : Polynomial Geom := ∏ i : Fin (d r), (den i).1
        have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
          mem_nonZeroDivisors_iff_ne_zero.mp (den i).2
        let b (i : Fin (d r)) : Polynomial Geom := num i * ∏ j ∈ Finset.univ.erase i, (den j).1
        have hcb (i : Fin (d r)) :
            algebraMap (Polynomial Geom) GenericField c * a i =
              algebraMap (Polynomial Geom) GenericField (b i) := by
          rw [hfrac i]
          have hc_eq : c = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 :=
            (Finset.mul_prod_erase Finset.univ (fun j => (den j).1) (Finset.mem_univ i)).symm
          rw [hc_eq, map_mul, mul_comm (algebraMap _ _ (den i).1), mul_assoc,
            IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]
          simp [b, mul_comm]
        let Q : Row 4 := ∑ i : Fin (d r), MvPolynomial.C (b i) * rowGen r i
        have hQgen : toGen Q = MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) *
            ∑ i : Fin (d r), a i • toGen (rowGen r i) := by
          unfold toGen Q
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, MvPolynomial.map_C, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, hcb i]
        have hcalg0 : algebraMap (Polynomial Geom) GenericField c ≠ 0 := by
          intro hz; exact hc0 (IsFractionRing.injective (Polynomial Geom) GenericField (hz.trans (map_zero _).symm))
        have hQ0 : Q ≠ 0 := fun hz => by
          rw [hz, map_zero] at hQgen
          have hC0 : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) ≠ (0 : GenJets) :=
            fun h => hcalg0 (MvPolynomial.C_eq_zero.mp h)
          exact (mul_eq_zero.mp hQgen.symm).elim hC0 hP0
        have hQsupp : Q.support = (∑ i : Fin (d r), a i • toGen (rowGen r i)).support := by
          ext m; rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
          have hcm : (toGen Q).coeff m = algebraMap (Polynomial Geom) GenericField (Q.coeff m) := by
            unfold toGen; exact MvPolynomial.coeff_map _ _ m
          have hcm2 : (toGen Q).coeff m = algebraMap (Polynomial Geom) GenericField c *
              (∑ i : Fin (d r), a i • toGen (rowGen r i)).coeff m := by
            rw [hQgen, MvPolynomial.coeff_C_mul]
          constructor
          · intro hq hp
            have : algebraMap (Polynomial Geom) GenericField (Q.coeff m) = 0 := by rw [← hcm, hcm2, hp, mul_zero]
            exact hq (IsFractionRing.injective (Polynomial Geom) GenericField (this.trans (map_zero _).symm))
          · intro hp hq
            have : algebraMap (Polynomial Geom) GenericField c *
                (∑ i : Fin (d r), a i • toGen (rowGen r i)).coeff m = 0 := by rw [← hcm2, hcm, hq, map_zero]
            exact (mul_eq_zero.mp this).elim hcalg0 hp
        exact ⟨Q, hQ0, hQsupp, ⟨c, hc0, hQgen⟩, fun γ hγ =>
          orderAt_sum230 Finset.univ _ _ fun i _ => orderAt_C_mul230 (b i) _ _ ((hspec.2.2 r hr).2.2 i γ hγ)⟩
      shift := sh
      hshift_lt := hsh }

end

end Koala6978.Jet4.Subcase2bBank230
