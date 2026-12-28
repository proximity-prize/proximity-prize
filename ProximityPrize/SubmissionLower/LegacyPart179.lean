import ProximityPrize.SubmissionLower.LegacyPart165
import ProximityPrize.SubmissionLower.LegacyPart169
import ArkLib.Data.MvPolynomial.WeightAtMost
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Nat.Choose.Sum

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Koala7000.StaticDiff
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5 ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
noncomputable local instance : CommRing Poly4 := inferInstance
abbrev n7000 : ℕ := 262144
abbrev b7000 : ℕ := 131071
def IsZFree (f : Poly4) : Prop := ∀ m ∈ f.support, m 3 = 0
lemma isZFree_of_hasCap4 {P : Cap4} {f : Poly4} (hf : HasCap4 f (P, 0)) : IsZFree f :=
  fun m hm => Nat.eq_zero_of_le_zero (hf m hm).1
lemma isZFree_zero : IsZFree 0 := by intro m hm; simp at hm
lemma isZFree_C (c : BaseField) : IsZFree (MvPolynomial.C c) := by
  intro m hm
  have := MvPolynomial.support_C_subset hm
  rw [Finset.mem_singleton] at this; subst this; rfl
lemma isZFree_add {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f + g) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hf m h
  · exact hg m h
lemma isZFree_neg {f : Poly4} (hf : IsZFree f) : IsZFree (-f) := by
  intro m hm; rw [MvPolynomial.support_neg] at hm; exact hf m hm
lemma isZFree_sub {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f - g) := by
  rw [sub_eq_add_neg]; exact isZFree_add hf (isZFree_neg hg)
lemma isZFree_mul {f g : Poly4} (hf : IsZFree f) (hg : IsZFree g) : IsZFree (f * g) := by
  intro m hm
  obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  simp [hf m1 hm1, hg m2 hm2]
lemma isZFree_pow {f : Poly4} (hf : IsZFree f) (r : ℕ) : IsZFree (f ^ r) := by
  induction r with
  | zero => simpa using isZFree_C 1
  | succ r ih => rw [pow_succ]; exact isZFree_mul ih hf
lemma isZFree_pderiv {f : Poly4} (hf : IsZFree f) (j : Fin 4) :
    IsZFree (MvPolynomial.pderiv j f) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h0; exact hm (by simp [h0])
  have h3 := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply] at h3
  omega
lemma natCast_ne_zero_baseField {r : ℕ} (hpos : 0 < r) (hlt : r < p7000) :
    (r : BaseField) ≠ 0 := by
  have : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  have : CharP (Polynomial L) K1.p := charP_of_injective_ringHom Polynomial.C_injective K1.p
  have : CharP BaseField K1.p :=
    charP_of_injective_ringHom (IsFractionRing.injective (Polynomial L) BaseField) K1.p
  intro h0
  have hdvd : K1.p ∣ r := (CharP.cast_eq_zero_iff BaseField K1.p r).mp h0
  have hp : K1.p = p7000 := rfl
  have hle := Nat.le_of_dvd hpos hdvd
  omega
lemma two_ne_zero_baseField : (2 : BaseField) ≠ 0 := by
  simpa using natCast_ne_zero_baseField (r := 2) (by decide) (by unfold p7000; omega)
lemma factorial_ne_zero_baseField {r : ℕ} (hlt : r < p7000) :
    ((r.factorial : ℕ) : BaseField) ≠ 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (natCast_ne_zero_baseField (Nat.succ_pos r) hlt) (ih (by omega))
def dX (x : BaseField) : BaseField :=
  Localization.liftOn x (fun (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) =>
    (algebraMap (Polynomial L) BaseField a.derivative * algebraMap (Polynomial L) BaseField b.1 -
     algebraMap (Polynomial L) BaseField a * algebraMap (Polynomial L) BaseField b.1.derivative) /
    (algebraMap (Polynomial L) BaseField b.1) ^ 2) <| by
    intro a1 a2 b1 b2 heq
    have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
      simp [nonZeroDivisors.ne_zero b1.2]
    have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
      simp [nonZeroDivisors.ne_zero b2.2]
    have hcross : a1 * b2.1 = a2 * b1.1 := by
      have h1 := Localization.r_iff_exists.mp heq
      obtain ⟨c, hc⟩ := h1
      have hc0 : (c : Polynomial L) ≠ 0 := nonZeroDivisors.ne_zero c.2
      exact mul_left_cancel₀ hc0 (by linear_combination hc)
    have hder := congrArg Polynomial.derivative hcross
    simp only [Polynomial.derivative_mul] at hder
    have hderF := congrArg (algebraMap (Polynomial L) BaseField) hder
    have hcrossF := congrArg (algebraMap (Polynomial L) BaseField) hcross
    simp only [map_add, map_mul] at hderF hcrossF
    rw [div_eq_div_iff (pow_ne_zero 2 hb1) (pow_ne_zero 2 hb2)]
    linear_combination
      algebraMap (Polynomial L) BaseField b1.1 * algebraMap (Polynomial L) BaseField b2.1 * hderF -
      (algebraMap (Polynomial L) BaseField b1.1 * algebraMap (Polynomial L) BaseField b2.1.derivative +
       algebraMap (Polynomial L) BaseField b2.1 * algebraMap (Polynomial L) BaseField b1.1.derivative) * hcrossF
lemma dX_mk (a : Polynomial L) (b : nonZeroDivisors (Polynomial L)) :
    dX (Localization.mk a b) =
      (algebraMap (Polynomial L) BaseField a.derivative * algebraMap (Polynomial L) BaseField b.1 -
       algebraMap (Polynomial L) BaseField a * algebraMap (Polynomial L) BaseField b.1.derivative) /
      (algebraMap (Polynomial L) BaseField b.1) ^ 2 :=
  Localization.liftOn_mk _ _ a b
lemma dX_algebraMap (a : Polynomial L) :
    dX (algebraMap (Polynomial L) BaseField a) = algebraMap (Polynomial L) BaseField a.derivative := by
  have hmk : algebraMap (Polynomial L) BaseField a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  rw [hmk, dX_mk]
  simp
lemma dX_zero : dX 0 = 0 := by
  simpa using dX_algebraMap 0
lemma dX_one : dX 1 = 0 := by
  simpa using dX_algebraMap 1
lemma dX_C (c : L) : dX (algebraMap (Polynomial L) BaseField (Polynomial.C c)) = 0 := by
  rw [dX_algebraMap, Polynomial.derivative_C, map_zero]
lemma dX_add (x y : BaseField) : dX (x + y) = dX x + dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.add_mk, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b1.2]
  have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b2.2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul,
    map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_mul (x y : BaseField) : dX (x * y) = dX x * y + x * dX y := by
  refine Localization.induction_on₂ x y (fun ⟨a1, b1⟩ ⟨a2, b2⟩ => ?_)
  rw [Localization.mk_mul, dX_mk, dX_mk, dX_mk]
  have hb1 : algebraMap (Polynomial L) BaseField b1.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b1.2]
  have hb2 : algebraMap (Polynomial L) BaseField b2.1 ≠ 0 := by
    simp [nonZeroDivisors.ne_zero b2.2]
  have hmk1 : Localization.mk a1 b1 = algebraMap (Polynomial L) BaseField a1 / algebraMap (Polynomial L) BaseField b1.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  have hmk2 : Localization.mk a2 b2 = algebraMap (Polynomial L) BaseField a2 / algebraMap (Polynomial L) BaseField b2.1 := by
    rw [Localization.mk_eq_mk', IsFractionRing.mk'_eq_div]
  rw [hmk1, hmk2]
  simp only [Submonoid.coe_mul, Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hb1, hb2]
  ring
lemma dX_pow (x : BaseField) (n : ℕ) : dX (x ^ n) = (n : BaseField) * x ^ (n - 1) * dX x := by
  induction n with
  | zero => simp [dX_one]
  | succ n ih =>
    rw [pow_succ, dX_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ x m]
      ring
def pderivX (f : Poly4) : Poly4 :=
  ∑ m ∈ f.support, MvPolynomial.monomial m (dX (f.coeff m))
lemma coeff_pderivX (f : Poly4) (m : Fin 4 →₀ ℕ) :
    (pderivX f).coeff m = dX (f.coeff m) := by
  classical
  unfold pderivX
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact (h hm).elim
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, dX_zero]
    · intro b hb; simp [show b ≠ m from fun h => hm (h ▸ hb)]
lemma support_pderivX_subset (f : Poly4) : (pderivX f).support ⊆ f.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_pderivX] at hm
  rw [MvPolynomial.mem_support_iff]
  intro h0; exact hm (by rw [h0, dX_zero])
lemma pderivX_C (c : BaseField) : pderivX (MvPolynomial.C c) = MvPolynomial.C (dX c) := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp [dX_zero]
lemma pderivX_X (i : Fin 4) : pderivX (MvPolynomial.X i) = 0 := by
  ext m; rw [coeff_pderivX, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero]
  split_ifs <;> simp [dX_one, dX_zero]
lemma pderivX_add (f g : Poly4) : pderivX (f + g) = pderivX f + pderivX g := by
  ext m; simp [coeff_pderivX, dX_add]
lemma pderivX_mul (f g : Poly4) : pderivX (f * g) = pderivX f * g + f * pderivX g := by
  ext m
  rw [coeff_pderivX]
  change dX ((f * g).coeff m) = (pderivX f * g).coeff m + (f * pderivX g).coeff m
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hdSum : ∀ (s : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ))) (h : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) → BaseField),
      dX (∑ x ∈ s, h x) = ∑ x ∈ s, dX (h x) := by
    intro s h
    induction s using Finset.induction_on with
    | empty => simp [dX_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, dX_add, ih, Finset.sum_insert ha]
  rw [hdSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [dX_mul, coeff_pderivX, coeff_pderivX]
lemma hasCap4_pderivX {c : Class4} {f : Poly4} (hf : HasCap4 f c) : HasCap4 (pderivX f) c :=
  fun m hm => hf m (support_pderivX_subset f hm)
lemma isZFree_pderivX {f : Poly4} (hf : IsZFree f) : IsZFree (pderivX f) :=
  fun m hm => hf m (support_pderivX_subset f hm)
lemma dX_eval (x : Fin 4 → BaseField) (f : Poly4) :
    dX (MvPolynomial.eval x f) =
      MvPolynomial.eval x (pderivX f) +
        ∑ i : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv i f) * dX (x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pderivX_C]
  | add p q hp hq =>
    rw [map_add, dX_add, hp, hq, pderivX_add, map_add]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X, dX_mul, hp, pderivX_mul, pderivX_X, mul_zero, add_zero,
      map_mul, MvPolynomial.eval_X]
    have hpi : ∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
        MvPolynomial.eval x p * dX (x i) +
        (∑ j : Fin 4, MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j)) * x i := by
      rw [Finset.sum_mul]
      have hsplit : ∀ j : Fin 4,
          MvPolynomial.eval x (MvPolynomial.pderiv j (p * MvPolynomial.X i)) * dX (x j) =
          MvPolynomial.eval x p * MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.X i)) * dX (x j) +
            MvPolynomial.eval x (MvPolynomial.pderiv j p) * dX (x j) * x i := fun j => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hji
        rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hji), map_zero, mul_zero, zero_mul]
      · simp
    rw [hpi]; ring
lemma two_mul_hasse2 (g : Polynomial L) :
    (2 : Polynomial L) * hasse2 g = g.derivative.derivative := by
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
  have h2 : ((2 : Polynomial L) * hasse2 g).coeff m = (2 : L) * (hasse2 g).coeff m := by
    rw [show (2 : Polynomial L) = Polynomial.C (2 : L) from (Polynomial.C_ofNat 2).symm, Polynomial.coeff_C_mul]
  rw [h2]
  have hhasse : (hasse2 g).coeff m = (((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2) := by
    change (Polynomial.hasseDeriv 2 g).coeff m = _
    rw [Polynomial.hasseDeriv_coeff]
  rw [hhasse]
  have hch : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have h1 := Nat.choose_two_right (m + 2)
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub] at h1
    have h2dvd : 2 ∣ (m + 2) * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    rw [h1, Nat.mul_div_cancel' h2dvd, Nat.mul_comm]
  have hchL : (2 : L) * (((m + 2).choose 2 : ℕ) : L) = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) := by
    have := congrArg (Nat.cast (R := L)) hch
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  calc (2 : L) * ((((m + 2).choose 2 : ℕ) : L) * g.coeff (m + 2))
      = ((2 : L) * (((m + 2).choose 2 : ℕ) : L)) * g.coeff (m + 2) := by ring
    _ = ((m + 1 : ℕ) : L) * ((m + 2 : ℕ) : L) * g.coeff (m + 2) := by rw [hchL]
    _ = g.coeff (m + 1 + 1) * (↑(m + 1) + 1) * (↑m + 1) := by
        rw [show m + 1 + 1 = m + 2 by omega]; push_cast; ring
def polyJetPoint (g : Polynomial L) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  ![ι g, ι g.derivative, ι (hasse2 g), 0]
lemma dX_polyJetPoint_0 (g : Polynomial L) :
    dX (polyJetPoint g 0) = polyJetPoint g 1 := by
  simp [polyJetPoint, dX_algebraMap]
lemma dX_polyJetPoint_1 (g : Polynomial L) :
    dX (polyJetPoint g 1) = 2 * polyJetPoint g 2 := by
  simp only [polyJetPoint, Matrix.cons_val_one, Matrix.cons_val_zero, dX_algebraMap]
  have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
  simpa [map_mul, map_ofNat] using h.symm
lemma dX_polyJetPoint_2 (g : Polynomial L) :
    2 * dX (polyJetPoint g 2) = algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
  have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
  simp only [map_mul, map_ofNat] at h
  have hd := congrArg dX h
  have hd2 : dX (2 : BaseField) = 0 := by
    have h2 : (2 : BaseField) = algebraMap (Polynomial L) BaseField (Polynomial.C (2 : L)) := by
      rw [Polynomial.C_ofNat, map_ofNat]
    rw [h2, dX_C]
  rw [dX_mul, hd2, zero_mul, zero_add] at hd
  conv_rhs at hd => rw [dX_algebraMap]
  simpa [polyJetPoint, Function.iterate_succ_apply'] using hd
def D1 (f : Poly4) : Poly4 :=
  pderivX f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f
def D2 (f : Poly4) : Poly4 :=
  pderivX f + MvPolynomial.X 1 * MvPolynomial.pderiv 0 f +
    2 * MvPolynomial.X 2 * MvPolynomial.pderiv 1 f
def Dh (h : ℕ) (f : Poly4) : Poly4 :=
  if h = 1 then D1 f else D2 f
def sepH (h : ℕ) (R : Poly4) : Poly4 :=
  if h = 1 then MvPolynomial.pderiv 1 R else MvPolynomial.C (2 : BaseField)⁻¹ * MvPolynomial.pderiv 2 R
def B1H (h : ℕ) (R : Poly4) : Poly4 := -Dh h R
def flowH (h : ℕ) (R f : Poly4) : Poly4 :=
  sepH h R * Dh h f + B1H h R * sepH h f
def numH (h : ℕ) (R : Poly4) : ℕ → Poly4
  | 0 => MvPolynomial.C 1
  | 1 => B1H h R
  | j + 2 => sepH h R * flowH h R (numH h R (j + 1)) -
      MvPolynomial.C ((2 * (j + 1) - 1 : ℕ) : BaseField) * numH h R (j + 1) * flowH h R (sepH h R)
lemma isZFree_Dh (h : ℕ) {f : Poly4} (hf : IsZFree f) : IsZFree (Dh h f) := by
  unfold Dh D1 D2
  have hX1 : IsZFree (MvPolynomial.X 1) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX2 : IsZFree (MvPolynomial.X 2) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  split_ifs
  · exact isZFree_add (isZFree_pderivX hf) (isZFree_mul hX1 (isZFree_pderiv hf 0))
  · exact isZFree_add (isZFree_add (isZFree_pderivX hf) (isZFree_mul hX1 (isZFree_pderiv hf 0)))
      (isZFree_mul (isZFree_mul (isZFree_C 2) hX2) (isZFree_pderiv hf 1))
lemma isZFree_sepH (h : ℕ) {f : Poly4} (hf : IsZFree f) : IsZFree (sepH h f) := by
  unfold sepH; split_ifs
  · exact isZFree_pderiv hf 1
  · exact isZFree_mul (isZFree_C _) (isZFree_pderiv hf 2)
lemma isZFree_flowH (h : ℕ) {R f : Poly4} (hR : IsZFree R) (hf : IsZFree f) :
    IsZFree (flowH h R f) :=
  isZFree_add (isZFree_mul (isZFree_sepH h hR) (isZFree_Dh h hf))
    (isZFree_mul (isZFree_neg (isZFree_Dh h hR)) (isZFree_sepH h hf))
lemma isZFree_numH (h : ℕ) {R : Poly4} (hR : IsZFree R) : ∀ j, IsZFree (numH h R j)
  | 0 => isZFree_C 1
  | 1 => isZFree_neg (isZFree_Dh h hR)
  | j + 2 =>
    isZFree_sub
      (isZFree_mul (isZFree_sepH h hR) (isZFree_flowH h hR (isZFree_numH h hR (j + 1))))
      (isZFree_mul (isZFree_mul (isZFree_C _) (isZFree_numH h hR (j + 1)))
        (isZFree_flowH h hR (isZFree_sepH h hR)))
lemma dX_eval_polyJetPoint_h1 (g : Polynomial L) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    dX (MvPolynomial.eval (polyJetPoint g) f) =
      MvPolynomial.eval (polyJetPoint g) (D1 f) +
        MvPolynomial.eval (polyJetPoint g) (sepH 1 f) *
          algebraMap (Polynomial L) BaseField (derivative^[2] g) := by
  rw [dX_eval, Fin.sum_univ_four]
  have hp2 : MvPolynomial.pderiv 2 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 2 1 ∈ f.support
    · have := hE _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  have hp3 : MvPolynomial.pderiv 3 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
    · have := hZ _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  rw [hp2, hp3]
  simp only [map_zero, zero_mul, add_zero, dX_polyJetPoint_0, dX_polyJetPoint_1]
  have h2g : 2 * polyJetPoint g 2 = algebraMap (Polynomial L) BaseField (derivative^[2] g) := by
    have h := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
    simpa [polyJetPoint, map_mul, map_ofNat, Function.iterate_succ_apply'] using h
  rw [h2g]
  simp only [D1, sepH, ↓reduceIte, map_add, map_mul, MvPolynomial.eval_X]
  ring
lemma dX_eval_polyJetPoint_h2 (g : Polynomial L) {f : Poly4} (hZ : IsZFree f) :
    dX (MvPolynomial.eval (polyJetPoint g) f) =
      MvPolynomial.eval (polyJetPoint g) (D2 f) +
        MvPolynomial.eval (polyJetPoint g) (sepH 2 f) *
          algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
  rw [dX_eval, Fin.sum_univ_four]
  have hp3 : MvPolynomial.pderiv 3 f = 0 := by
    ext m; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    by_cases hmem : m + Finsupp.single 3 1 ∈ f.support
    · have := hZ _ hmem; simp at this
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; simp
  rw [hp3, map_zero, zero_mul, add_zero, dX_polyJetPoint_0, dX_polyJetPoint_1]
  have h2 := dX_polyJetPoint_2 g
  have h2inv : dX (polyJetPoint g 2) = (2 : BaseField)⁻¹ *
      algebraMap (Polynomial L) BaseField (derivative^[3] g) := by
    rw [← h2, ← mul_assoc, inv_mul_cancel₀ two_ne_zero_baseField, one_mul]
  rw [h2inv]
  simp only [D2, sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_ofNat,
    MvPolynomial.eval_X, MvPolynomial.eval_C]
  ring
lemma eval_flowH_eq (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (g : Polynomial L)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0)
    {f : Poly4} (hfZ : IsZFree f) (hfE : h = 1 → ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (polyJetPoint g) (flowH h R f) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) * dX (MvPolynomial.eval (polyJetPoint g) f) := by
  rcases hh with rfl | rfl
  · have hRder := dX_eval_polyJetPoint_h1 g hRZ (hRE rfl)
    rw [hR0, dX_zero] at hRder
    have hfder := dX_eval_polyJetPoint_h1 g hfZ (hfE rfl)
    unfold flowH B1H Dh
    simp only [↓reduceIte, map_add, map_mul, map_neg]
    linear_combination MvPolynomial.eval (polyJetPoint g) (sepH 1 f) * hRder -
      MvPolynomial.eval (polyJetPoint g) (sepH 1 R) * hfder
  · have hRder := dX_eval_polyJetPoint_h2 g hRZ
    rw [hR0, dX_zero] at hRder
    have hfder := dX_eval_polyJetPoint_h2 g hfZ
    unfold flowH B1H Dh
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_add, map_mul, map_neg]
    linear_combination MvPolynomial.eval (polyJetPoint g) (sepH 2 f) * hRder -
      MvPolynomial.eval (polyJetPoint g) (sepH 2 R) * hfder
lemma EFree_pderiv {f : Poly4} (hE : ∀ m ∈ f.support, m 2 = 0) (j : Fin 4) :
    ∀ m ∈ (MvPolynomial.pderiv j f).support, m 2 = 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single j 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h2 := hE _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Finsupp.add_apply] at h2; omega
lemma EFree_D1 {f : Poly4} (hE : ∀ m ∈ f.support, m 2 = 0) :
    ∀ m ∈ (D1 f).support, m 2 = 0 := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hE m (support_pderivX_subset f h1)
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hm1; subst hm1
    simp [EFree_pderiv hE 0 m2 hm2]
lemma EFree_flow1 {R f : Poly4} (hR : ∀ m ∈ R.support, m 2 = 0) (hf : ∀ m ∈ f.support, m 2 = 0) :
    ∀ m ∈ (flowH 1 R f).support, m 2 = 0 := by
  intro m hm
  unfold flowH B1H Dh sepH at hm
  simp only [↓reduceIte] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
    simp [EFree_pderiv hR 1 m1 hm1, EFree_D1 hf m2 hm2]
  · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
    rw [MvPolynomial.support_neg] at hm1
    simp [EFree_D1 hR m1 hm1, EFree_pderiv hf 1 m2 hm2]
lemma EFree_num1 {R : Poly4} (hR : ∀ m ∈ R.support, m 2 = 0) :
    ∀ j, ∀ m ∈ (numH 1 R j).support, m 2 = 0
  | 0 => fun m hm => by
      have := MvPolynomial.support_C_subset hm
      rw [Finset.mem_singleton] at this; subst this; rfl
  | 1 => fun m hm => by
      unfold numH B1H Dh at hm; simp only [↓reduceIte, MvPolynomial.support_neg] at hm
      exact EFree_D1 hR m hm
  | j + 2 => fun m hm => by
      unfold numH at hm
      rw [sub_eq_add_neg] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h1)
        simp only [sepH, ↓reduceIte] at hm1
        simp [EFree_pderiv hR 1 m1 hm1, EFree_flow1 hR (EFree_num1 hR (j + 1)) m2 hm2]
      · rw [MvPolynomial.support_neg] at h2
        obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2)
        obtain ⟨m1a, hm1a, m1b, hm1b, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm1)
        have h1a := MvPolynomial.support_C_subset hm1a
        rw [Finset.mem_singleton] at h1a; subst h1a
        have hsep : ∀ n ∈ (sepH 1 R).support, n 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hR 1
        simp [EFree_num1 hR (j + 1) m1b hm1b, EFree_flow1 hR hsep m2 hm2]
theorem eval_numH_eq (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (g : Polynomial L)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    ∀ j : ℕ, 1 ≤ j →
      MvPolynomial.eval (polyJetPoint g) (numH h R j) =
        MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * j - 1) *
          algebraMap (Polynomial L) BaseField (derivative^[h + j] g) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, pow_one, numH, B1H]
      rcases hh with rfl | rfl
      · have hder := dX_eval_polyJetPoint_h1 g hRZ (hRE rfl)
        rw [hR0, dX_zero] at hder
        simp only [Dh, ↓reduceIte, map_neg, show 1 + 1 = 2 by decide]
        linear_combination hder
      · have hder := dX_eval_polyJetPoint_h2 g hRZ
        rw [hR0, dX_zero] at hder
        simp only [Dh, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, map_neg, show 2 + 1 = 3 by decide]
        linear_combination hder
    | succ j =>
      have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
      have hprev := ih hj1
      have hnumZ := isZFree_numH h hRZ (j + 1)
      have hnumE : h = 1 → ∀ m ∈ (numH h R (j + 1)).support, m 2 = 0 := fun h1 => by
        subst h1; exact EFree_num1 (hRE rfl) (j + 1)
      have hsepZ := isZFree_sepH h hRZ
      have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
        subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
      have hfl_num := eval_flowH_eq h hh hRZ hRE g hR0 hnumZ hnumE
      have hfl_sep := eval_flowH_eq h hh hRZ hRE g hR0 hsepZ hsepE
      rw [numH, map_sub, map_mul, map_mul, map_mul, MvPolynomial.eval_C, hfl_num, hfl_sep, hprev]
      rw [dX_mul, dX_pow, dX_algebraMap]
      have hiter : (derivative^[h + (j + 1)] g).derivative = derivative^[h + (j + 2)] g := by
        rw [show h + (j + 2) = (h + (j + 1)) + 1 by omega, Function.iterate_succ_apply']
      rw [hiter]
      set S := MvPolynomial.eval (polyJetPoint g) (sepH h R)
      set dS := dX S
      set G := algebraMap (Polynomial L) BaseField (derivative^[h + (j + 1)] g)
      set G' := algebraMap (Polynomial L) BaseField (derivative^[h + (j + 2)] g)
      have hexp1 : 2 * (j + 2) - 1 = (2 * (j + 1) - 1) + 2 := by omega
      have hexp2 : 2 * (j + 1) - 1 = (2 * (j + 1) - 1 - 1) + 1 := by omega
      rw [hexp1, pow_add, pow_two]
      have hpow_eq : S ^ (2 * (j + 1) - 1) = S ^ (2 * (j + 1) - 1 - 1) * S := by
        conv_lhs => rw [hexp2, pow_succ]
      rw [hpow_eq]
      ring
lemma hasCap4_pderiv_0 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 0 f) ((d - 1, t, u, w), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 0 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h ⊢
  omega
lemma hasCap4_pderiv_1 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 1 f) ((d - 1, t - 1, u, w - 1), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 1 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h ⊢
  omega
lemma hasCap4_pderiv_2 {d t u w a : ℕ} {f : Poly4} (hf : HasCap4 f ((d, t, u, w), a)) :
    HasCap4 (MvPolynomial.pderiv 2 f) ((d - 1, t - 1, u - 1, w - 2), a) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : f.coeff (m + Finsupp.single 2 1) ≠ 0 := fun h0 => hm (by simp [h0])
  have h := hf _ (MvPolynomial.mem_support_iff.mpr hne)
  simp only [Support4Cap, Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at h ⊢
  omega
lemma hasCap4_sepH_1 {d t u w : ℕ} {R : Poly4} (hR : HasCap4 R ((d, t, u, w), 0)) :
    HasCap4 (sepH 1 R) ((d - 1, t - 1, u, w - 1), 0) := by
  simp only [sepH, ↓reduceIte]; exact hasCap4_pderiv_1 hR
lemma hasCap4_sepH_2 {d t u w : ℕ} {R : Poly4} (hR : HasCap4 R ((d, t, u, w), 0)) :
    HasCap4 (sepH 2 R) ((d - 1, t - 1, u - 1, w - 2), 0) := by
  simp only [sepH, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  exact hasCap4_C_mul _ (hasCap4_pderiv_2 hR)
lemma leClass4_mk {d1 t1 u1 w1 a1 d2 t2 u2 w2 a2 : ℕ}
    (h1 : d1 ≤ d2) (h2 : t1 ≤ t2) (h3 : u1 ≤ u2) (h4 : w1 ≤ w2) (h5 : a1 ≤ a2) :
    leClass4 ((d1, t1, u1, w1), a1) ((d2, t2, u2, w2), a2) :=
  ⟨⟨h1, h2, h3, h4⟩, h5⟩
lemma hasCap4_D1 {d t u w : ℕ} {f : Poly4} (hd : 1 ≤ d) (hf : HasCap4 f ((d, t, u, w), 0)) :
    HasCap4 (D1 f) ((d, t + 1, u, w + 1), 0) := by
  unfold D1
  refine hasCap4_add (hasCap4_mono (leClass4_mk le_rfl (by omega) le_rfl (by omega) le_rfl) (hasCap4_pderivX hf)) ?_
  have hm := hasCap4_mul hasCap4_X_1 (hasCap4_pderiv_0 hf)
  exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, ray2]; omega, by simp [addClass4, addCap4, ray2]; omega,
    by simp [addClass4, addCap4, ray2], by simp [addClass4, addCap4, ray2]; omega⟩, by simp [addClass4]⟩ hm
lemma hasCap4_D2 {d t u w : ℕ} {f : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (hf : HasCap4 f ((d, t, u, w), 0)) :
    HasCap4 (D2 f) ((d, t + 1, u + 1, w + 1), 0) := by
  unfold D2
  refine hasCap4_add (hasCap4_add
    (hasCap4_mono (leClass4_mk le_rfl (by omega) (by omega) (by omega) le_rfl) (hasCap4_pderivX hf)) ?_) ?_
  · have hm := hasCap4_mul hasCap4_X_1 (hasCap4_pderiv_0 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, ray2]; omega, by simp [addClass4, addCap4, ray2]; omega,
      by simp [addClass4, addCap4, ray2], by simp [addClass4, addCap4, ray2]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_C_mul 2 hasCap4_X_2) (hasCap4_pderiv_1 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4, J0Class4]; omega, by simp [addClass4, addCap4, J0Class4]; omega,
      by simp [addClass4, addCap4, J0Class4]; omega, by simp [addClass4, addCap4, J0Class4]; omega⟩, by simp [addClass4, J0Class4]⟩ hm
lemma hasCap4_flowH_1 {d t u w df tf uf wf : ℕ} {R f : Poly4}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w) (hdf : 1 ≤ df) (htf : 1 ≤ tf) (hwf : 1 ≤ wf)
    (hR : HasCap4 R ((d, t, u, w), 0)) (hf : HasCap4 f ((df, tf, uf, wf), 0)) :
    HasCap4 (flowH 1 R f) ((df + d - 1, tf + t, uf + u, wf + w), 0) := by
  unfold flowH B1H Dh
  simp only [↓reduceIte]
  refine hasCap4_add ?_ ?_
  · have hm := hasCap4_mul (hasCap4_sepH_1 hR) (hasCap4_D1 hdf hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_neg (hasCap4_D1 hd hR)) (hasCap4_sepH_1 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
lemma hasCap4_flowH_2 {d t u w df tf uf wf : ℕ} {R f : Poly4}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hdf : 1 ≤ df) (htf : 1 ≤ tf) (huf : 1 ≤ uf) (hwf : 1 ≤ wf)
    (hR : HasCap4 R ((d, t, u, w), 0)) (hf : HasCap4 f ((df, tf, uf, wf), 0)) :
    HasCap4 (flowH 2 R f) ((df + d - 1, tf + t, uf + u, wf + w), 0) := by
  unfold flowH B1H Dh
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  refine hasCap4_add ?_ ?_
  · have hm := hasCap4_mul (hasCap4_sepH_2 hR) (hasCap4_D2 hdf htf hwf hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
  · have hm := hasCap4_mul (hasCap4_neg (hasCap4_D2 hd ht hw hR)) (hasCap4_sepH_2 hf)
    exact hasCap4_mono ⟨⟨by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega,
      by simp [addClass4, addCap4]; omega, by simp [addClass4, addCap4]; omega⟩, by simp [addClass4]⟩ hm
lemma hasCap4_numH_1 {d t u w : ℕ} {R : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hw : 1 ≤ w)
    (hR : HasCap4 R ((d, t, u, w), 0)) :
    ∀ j : ℕ, 1 ≤ j →
      HasCap4 (numH 1 R j) (((2 * j - 1) * d, (2 * j - 1) * t + 1, (2 * j - 1) * u, (2 * j - 1) * w + 1), 0) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, one_mul, numH, B1H, Dh,
        ↓reduceIte]
      exact hasCap4_neg (hasCap4_D1 hd hR)
    | succ j =>
      have hprev := ih (Nat.succ_pos j)
      have h1d : 1 ≤ (2 * (j + 1) - 1) * d := Nat.mul_pos (by omega) hd
      have h1t : 1 ≤ (2 * (j + 1) - 1) * t + 1 := by omega
      have h1w : 1 ≤ (2 * (j + 1) - 1) * w + 1 := by omega
      have hfl := hasCap4_flowH_1 hd ht hw h1d h1t h1w hR hprev
      have hsep := hasCap4_sepH_1 hR
      have hflS : HasCap4 (flowH 1 R (sepH 1 R)) ((2 * d - 1, 2 * t, 2 * u, 2 * w), 0) := by
        have hsep' : HasCap4 (sepH 1 R) ((d, t, u, w), 0) :=
          hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) hsep
        have h1 := hasCap4_flowH_1 hd ht hw hd ht hw hR hsep'
        exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) h1
      have hmul_eq : ∀ x : ℕ, (2 * (j + 1) - 1) * x + 2 * x = (2 * (j + 1 + 1) - 1) * x := fun x => by
        have : 2 * (j + 1 + 1) - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      rw [numH]
      refine hasCap4_sub ?_ ?_
      · have hm := hasCap4_mul hsep hfl
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
      · have hm := hasCap4_mul (hasCap4_C_mul ((2 * (j + 1) - 1 : ℕ) : BaseField) hprev) hflS
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
lemma hasCap4_numH_2 {d t u w : ℕ} {R : Poly4} (hd : 1 ≤ d) (ht : 1 ≤ t) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (hR : HasCap4 R ((d, t, u, w), 0)) :
    ∀ j : ℕ, 1 ≤ j →
      HasCap4 (numH 2 R j) (((2 * j - 1) * d, (2 * j - 1) * t + 1, (2 * j - 1) * u + 1, (2 * j - 1) * w + 1), 0) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, show 2 - 1 = 1 by decide, one_mul, numH, B1H, Dh,
        show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact hasCap4_neg (hasCap4_D2 hd ht hw hR)
    | succ j =>
      have hprev := ih (Nat.succ_pos j)
      have h1d : 1 ≤ (2 * (j + 1) - 1) * d := Nat.mul_pos (by omega) hd
      have h1t : 1 ≤ (2 * (j + 1) - 1) * t + 1 := by omega
      have h1u : 1 ≤ (2 * (j + 1) - 1) * u + 1 := by omega
      have h1w : 1 ≤ (2 * (j + 1) - 1) * w + 1 := by omega
      have hfl := hasCap4_flowH_2 hd ht hu hw h1d h1t h1u h1w hR hprev
      have hsep := hasCap4_sepH_2 hR
      have hflS : HasCap4 (flowH 2 R (sepH 2 R)) ((2 * d - 1, 2 * t, 2 * u, 2 * w), 0) := by
        have hsep' : HasCap4 (sepH 2 R) ((d, t, u, w), 0) :=
          hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) hsep
        have h1 := hasCap4_flowH_2 hd ht hu hw hd ht hu hw hR hsep'
        exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) h1
      have hmul_eq : ∀ x : ℕ, (2 * (j + 1) - 1) * x + 2 * x = (2 * (j + 1 + 1) - 1) * x := fun x => by
        have : 2 * (j + 1 + 1) - 1 = (2 * (j + 1) - 1) + 2 := by omega
        rw [this, Nat.add_mul]
      rw [numH]
      refine hasCap4_sub ?_ ?_
      · have hm := hasCap4_mul hsep hfl
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
      · have hm := hasCap4_mul (hasCap4_C_mul ((2 * (j + 1) - 1 : ℕ) : BaseField) hprev) hflS
        refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4]⟩ hm
        all_goals simp only [addClass4, addCap4]
        · have := hmul_eq d; omega
        · have := hmul_eq t; omega
        · have := hmul_eq u; omega
        · have := hmul_eq w; omega
def clearedDeriv (h : ℕ) (R : Poly4) (k r : ℕ) : Poly4 :=
  let N := 2 * (k - h) - 1
  if r = 0 then sepH h R ^ N * MvPolynomial.X 0
  else if r = 1 then sepH h R ^ N * MvPolynomial.X 1
  else if r = 2 ∧ h = 2 then sepH h R ^ N * (2 * MvPolynomial.X 2)
  else sepH h R ^ (N - (2 * (r - h) - 1)) * numH h R (r - h)
lemma isZFree_clearedDeriv (h : ℕ) {R : Poly4} (hRZ : IsZFree R) (k r : ℕ) :
    IsZFree (clearedDeriv h R k r) := by
  unfold clearedDeriv
  have hX0 : IsZFree (MvPolynomial.X 0) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX1 : IsZFree (MvPolynomial.X 1) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  have hX2 : IsZFree (MvPolynomial.X 2) := by
    intro m hm; rw [MvPolynomial.support_X, Finset.mem_singleton] at hm; subst hm
    exact Finsupp.single_eq_of_ne (by decide)
  split_ifs
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) hX0
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) hX1
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) (isZFree_mul (isZFree_C 2) hX2)
  · exact isZFree_mul (isZFree_pow (isZFree_sepH h hRZ) _) (isZFree_numH h hRZ _)
lemma eval_clearedDeriv (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) (k r : ℕ) (hk : h + 1 ≤ k) (hr : r ≤ k)
    (g : Polynomial L) (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    MvPolynomial.eval (polyJetPoint g) (clearedDeriv h R k r) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (derivative^[r] g) := by
  unfold clearedDeriv
  split_ifs with hr0 hr1 hr2
  · subst hr0; simp [polyJetPoint]
  · subst hr1; simp [polyJetPoint]
  · rcases hr2 with ⟨rfl, rfl⟩
    have h2g := congrArg (algebraMap (Polynomial L) BaseField) (two_mul_hasse2 g)
    simp only [map_mul, map_ofNat] at h2g
    simp only [map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, polyJetPoint,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    rw [h2g]
  · have hrgt : h < r := by omega
    have hnum := eval_numH_eq h hh hRZ hRE g hR0 (r - h) (by omega)
    rw [show h + (r - h) = r by omega] at hnum
    rw [map_mul, map_pow, hnum, ← mul_assoc, ← pow_add]
    congr 2
    omega
lemma hasCap4_clearedDeriv {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hR : HasCap4 R (P, 0)) (k r : ℕ) (hk : 3 ≤ k) (hr : r ≤ k) :
    HasCap4 (clearedDeriv h R k r) (scaleClass4 (2 * k) (P, 0)) := by
  rcases P with ⟨d, t, u, w⟩
  have htu : u ≤ t := hCh.1
  have htd : t ≤ d := hCh.2.1
  have htw : t ≤ w := le_trans (le_max_left _ _) hCh.2.2.1
  have h2uw : 2 * u ≤ w := le_trans (le_max_right _ _) hCh.2.2.1
  have ht1 : 1 ≤ t := by rcases hh with rfl | rfl <;> [exact hact.1 rfl; exact le_trans (hact.2 rfl) htu]
  have hd1 : 1 ≤ d := le_trans ht1 htd
  have hw1 : 1 ≤ w := le_trans ht1 htw
  have hsep : HasCap4 (sepH h R) ((d - 1, t - 1, u, w - 1), 0) := by
    rcases hh with rfl | rfl
    · exact hasCap4_sepH_1 hR
    · exact hasCap4_mono (leClass4_mk le_rfl le_rfl (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hR)
  have hsep2 : h = 2 → HasCap4 (sepH h R) ((d - 1, t - 1, u - 1, w - 2), 0) := by
    intro h2; subst h2; exact hasCap4_sepH_2 hR
  have hbound_sub : ∀ (A x : ℕ), A ≤ 2 * k - 1 → 1 ≤ x → A * (x - 1) + 1 ≤ 2 * k * x := fun A x hA hx => by
    have h1 : A * (x - 1) ≤ (2 * k - 1) * x := Nat.mul_le_mul hA (by omega)
    have h2 : (2 * k - 1) * x + x = 2 * k * x := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hbound_sub2 : ∀ (A x : ℕ), A ≤ 2 * k - 1 → 2 ≤ x → A * (x - 2) + 2 ≤ 2 * k * x := fun A x hA hx => by
    have h1 : A * (x - 2) ≤ (2 * k - 1) * x := Nat.mul_le_mul hA (by omega)
    have h2 : (2 * k - 1) * x + x = 2 * k * x := by
      have : 2 * k = (2 * k - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hbound_0 : ∀ (A x : ℕ), A ≤ 2 * k → A * x ≤ 2 * k * x := fun A x hA => Nat.mul_le_mul_right x hA
  unfold clearedDeriv
  split_ifs with hr0 hr1 hr2
  · have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hm := hasCap4_mul hp hasCap4_X_0
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, Y0Class4]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, Y0Class4]
    · exact hbound_sub _ d (by omega) hd1
    · rw [Nat.add_zero]; exact le_trans (Nat.mul_le_mul (by omega) (by omega)) le_rfl
    · rw [Nat.add_zero]; exact hbound_0 _ u (by omega)
    · rw [Nat.add_zero]; exact le_trans (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  · have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hm := hasCap4_mul hp hasCap4_X_1
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, ray2]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, ray2]
    · exact hbound_sub _ d (by omega) hd1
    · exact hbound_sub _ t (by omega) ht1
    · rw [Nat.add_zero]; exact hbound_0 _ u (by omega)
    · exact hbound_sub _ w (by omega) hw1
  · rcases hr2 with ⟨rfl, rfl⟩
    have hu1 : 1 ≤ u := hact.2 rfl
    have hw2 : 2 ≤ w := by omega
    have hp := hasCap4_pow (hsep2 rfl) (2 * (k - 2) - 1)
    have hm := hasCap4_mul hp (hasCap4_C_mul 2 hasCap4_X_2)
    refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4, J0Class4]⟩ hm
    all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4, J0Class4]
    · exact hbound_sub _ d (by omega) hd1
    · exact hbound_sub _ t (by omega) ht1
    · exact hbound_sub _ u (by omega) hu1
    · exact hbound_sub2 _ w (by omega) hw2
  · have hrgt : h < r := by omega
    rcases hh with rfl | rfl
    · have hp := hasCap4_pow hsep (2 * (k - 1) - 1 - (2 * (r - 1) - 1))
      have hn := hasCap4_numH_1 hd1 ht1 hw1 hR (r - 1) (by omega)
      have hm := hasCap4_mul hp hn
      have haddN : 2 * (k - 1) - 1 - (2 * (r - 1) - 1) + (2 * (r - 1) - 1) = 2 * (k - 1) - 1 := by omega
      refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4]⟩ hm
      all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4]
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (d - 1) + (2 * (r - 1) - 1) * d
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * d + (2 * (r - 1) - 1) * d :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
          _ = (2 * (k - 1) - 1) * d := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (t - 1) + ((2 * (r - 1) - 1) * t + 1)
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * t + (2 * (r - 1) - 1) * t + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) (show t - 1 ≤ t by omega)
              omega
          _ = (2 * (k - 1) - 1) * t + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * t + t := Nat.add_le_add (Nat.mul_le_mul_right t (by omega)) ht1
          _ = 2 * k * t := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * u + (2 * (r - 1) - 1) * u
            = (2 * (k - 1) - 1) * u := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * u := Nat.mul_le_mul_right u (by omega)
      · calc (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * (w - 1) + ((2 * (r - 1) - 1) * w + 1)
            ≤ (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) * w + (2 * (r - 1) - 1) * w + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 1) - 1 - (2 * (r - 1) - 1)) (show w - 1 ≤ w by omega)
              omega
          _ = (2 * (k - 1) - 1) * w + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * w + w := Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) hw1
          _ = 2 * k * w := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
    · have hu1 : 1 ≤ u := hact.2 rfl
      have hp := hasCap4_pow (hsep2 rfl) (2 * (k - 2) - 1 - (2 * (r - 2) - 1))
      have hn := hasCap4_numH_2 hd1 ht1 hu1 hw1 hR (r - 2) (by omega)
      have hm := hasCap4_mul hp hn
      have haddN : 2 * (k - 2) - 1 - (2 * (r - 2) - 1) + (2 * (r - 2) - 1) = 2 * (k - 2) - 1 := by omega
      refine hasCap4_mono ⟨⟨?_, ?_, ?_, ?_⟩, by simp [addClass4, scaleClass4]⟩ hm
      all_goals simp only [addClass4, addCap4, scaleClass4, scaleCap4]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (d - 1) + (2 * (r - 2) - 1) * d
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * d + (2 * (r - 2) - 1) * d :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
          _ = (2 * (k - 2) - 1) * d := by rw [← Nat.add_mul, haddN]
          _ ≤ 2 * k * d := Nat.mul_le_mul_right d (by omega)
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (t - 1) + ((2 * (r - 2) - 1) * t + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * t + (2 * (r - 2) - 1) * t + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show t - 1 ≤ t by omega)
              omega
          _ = (2 * (k - 2) - 1) * t + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * t + t := Nat.add_le_add (Nat.mul_le_mul_right t (by omega)) ht1
          _ = 2 * k * t := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (u - 1) + ((2 * (r - 2) - 1) * u + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * u + (2 * (r - 2) - 1) * u + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show u - 1 ≤ u by omega)
              omega
          _ = (2 * (k - 2) - 1) * u + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * u + u := Nat.add_le_add (Nat.mul_le_mul_right u (by omega)) hu1
          _ = 2 * k * u := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
      · calc (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * (w - 2) + ((2 * (r - 2) - 1) * w + 1)
            ≤ (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) * w + (2 * (r - 2) - 1) * w + 1 := by
              have := Nat.mul_le_mul_left (2 * (k - 2) - 1 - (2 * (r - 2) - 1)) (show w - 2 ≤ w by omega)
              omega
          _ = (2 * (k - 2) - 1) * w + 1 := by rw [← Nat.add_mul, haddN]
          _ ≤ (2 * k - 1) * w + w := Nat.add_le_add (Nat.mul_le_mul_right w (by omega)) hw1
          _ = 2 * k * w := by
              have : 2 * k = (2 * k - 1) + 1 := by omega
              conv_rhs => rw [this, Nat.add_mul, one_mul]
def taylorCut (h : ℕ) (R : Poly4) (k : ℕ) (x w : L) : Poly4 :=
  let ι := algebraMap (Polynomial L) BaseField
  let dx : BaseField := ι (Polynomial.C x - Polynomial.X)
  (∑ r ∈ Finset.range (k + 1),
      MvPolynomial.C (dx ^ r * ((r.factorial : ℕ) : BaseField)⁻¹) * clearedDeriv h R k r) -
    MvPolynomial.C (ι (Polynomial.C w)) * sepH h R ^ (2 * (k - h) - 1)
lemma isZFree_taylorCut (h : ℕ) {R : Poly4} (hRZ : IsZFree R) (k : ℕ) (x w : L) :
    IsZFree (taylorCut h R k x w) := by
  unfold taylorCut
  refine isZFree_sub ?_ (isZFree_mul (isZFree_C _) (isZFree_pow (isZFree_sepH h hRZ) _))
  intro m hm
  have hmem : ∀ s : Finset ℕ, ∀ f : ℕ → Poly4, (∀ r ∈ s, IsZFree (f r)) → IsZFree (∑ r ∈ s, f r) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isZFree_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isZFree_add (hf a (Finset.mem_insert_self a s)) (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))
  exact hmem _ _ (fun r _ => isZFree_mul (isZFree_C _) (isZFree_clearedDeriv h hRZ k r)) m hm
lemma hasCap4_taylorCut {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hR : HasCap4 R (P, 0)) (k : ℕ) (hk : 3 ≤ k) (x w : L) :
    HasCap4 (taylorCut h R k x w) (scaleClass4 (2 * k) (P, 0)) := by
  unfold taylorCut
  refine hasCap4_sub ?_ ?_
  · refine hasCap4_sum _ _ fun r hr => ?_
    exact hasCap4_C_mul _ (hasCap4_clearedDeriv hCh h hh hact hR k r hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
  · have hsep : HasCap4 (sepH h R) (P, 0) := by
      rcases P with ⟨d, t, u, w0⟩
      rcases hh with rfl | rfl
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hR)
      · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hR)
    have hp := hasCap4_pow hsep (2 * (k - h) - 1)
    have hle : leClass4 (scaleClass4 (2 * (k - h) - 1) (P, 0)) (scaleClass4 (2 * k) (P, 0)) := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp only [scaleClass4, scaleCap4]
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · simp
    exact hasCap4_C_mul _ (hasCap4_mono hle hp)
lemma poly_taylor_eval (g : Polynomial L) {k : ℕ} (hdeg : g.natDegree ≤ k) (hk : k < p7000) (x : L) :
    let ι := algebraMap (Polynomial L) BaseField
    ∑ r ∈ Finset.range (k + 1),
      (ι (Polynomial.C x - Polynomial.X)) ^ r * ((r.factorial : ℕ) : BaseField)⁻¹ *
        ι (derivative^[r] g) =
      ι (Polynomial.C (g.eval x)) := by
  intro ι
  have htay : ∑ r ∈ Finset.range (k + 1),
      (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r g = Polynomial.C (g.eval x) := by
    have hmon : ∀ (m : ℕ) (c : L), m ≤ k →
        ∑ r ∈ Finset.range (k + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) =
          Polynomial.C (c * x ^ m) := by
      intro m c hm
      have hsub : ∑ r ∈ Finset.range (k + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) =
          ∑ r ∈ Finset.range (m + 1),
          (Polynomial.C x - Polynomial.X) ^ r * Polynomial.hasseDeriv r (Polynomial.monomial m c) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
        rw [Finset.mem_range] at hr
        rw [Polynomial.hasseDeriv_monomial, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [hsub]
      have hbin := add_pow (Polynomial.C x - Polynomial.X) (Polynomial.X : Polynomial L) m
      rw [sub_add_cancel, ← map_pow] at hbin
      rw [map_mul, hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.hasseDeriv_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast]
      ring
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hdeg)]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := g) (Nat.lt_succ_of_le hdeg)]
    simp_rw [Polynomial.C_mul_X_pow_eq_monomial, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hev : (∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (g.coeff i)).eval x =
        ∑ i ∈ Finset.range (k + 1), g.coeff i * x ^ i := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ => Polynomial.eval_monomial
    rw [hev, map_sum]
    refine Finset.sum_congr rfl fun i hi => hmon i (g.coeff i) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hmap := congrArg ι htay
  rw [map_sum] at hmap
  rw [← hmap]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrk : r < p7000 := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hk
  have hfac : (r.factorial : ℕ) • Polynomial.hasseDeriv r g = derivative^[r] g :=
    congrFun (Polynomial.factorial_smul_hasseDeriv (R := L) r) g
  have hfacF := congrArg ι hfac
  simp only [nsmul_eq_mul, map_mul, map_natCast, map_pow] at hfacF ⊢
  have hfnz := factorial_ne_zero_baseField hrk
  have hhd : ι (Polynomial.hasseDeriv r g) =
      ((r.factorial : ℕ) : BaseField)⁻¹ * ι (derivative^[r] g) := by
    rw [← hfacF, ← mul_assoc, inv_mul_cancel₀ hfnz, one_mul]
  rw [hhd]; ring
theorem eval_taylorCut (h : ℕ) (hh : h = 1 ∨ h = 2) {R : Poly4} (hRZ : IsZFree R)
    (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0) {k : ℕ} (hk1 : h + 1 ≤ k) (hk2 : k < p7000)
    (x w : L) (g : Polynomial L) (hdeg : g.natDegree ≤ k)
    (hR0 : MvPolynomial.eval (polyJetPoint g) R = 0) :
    MvPolynomial.eval (polyJetPoint g) (taylorCut h R k x w) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (g.eval x - w)) := by
  unfold taylorCut
  rw [map_sub, map_sum, map_mul, MvPolynomial.eval_C, map_pow]
  have hsum : ∑ r ∈ Finset.range (k + 1),
      MvPolynomial.eval (polyJetPoint g)
        (MvPolynomial.C ((algebraMap (Polynomial L) BaseField (Polynomial.C x - Polynomial.X)) ^ r *
            ((r.factorial : ℕ) : BaseField)⁻¹) *
          clearedDeriv h R k r) =
      MvPolynomial.eval (polyJetPoint g) (sepH h R) ^ (2 * (k - h) - 1) *
        algebraMap (Polynomial L) BaseField (Polynomial.C (g.eval x)) := by
    rw [← poly_taylor_eval g hdeg hk2 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [map_mul, MvPolynomial.eval_C,
      eval_clearedDeriv h hh hRZ hRE k r hk1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) g hR0]
    ring
  rw [hsum, Polynomial.C_sub, map_sub]
  ring
private lemma affineHilbertPolynomial_comap_congr {I : Ideal K1_13_6_2.GeoJets5}
    {S1 S2 : Set K1_13_6_2_4.Exponent} [Finite S1] [Finite S2] (h : S1 = S2) :
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S1)) =
    MvPolynomial.affineHilbertPolynomial (I.comap (MvPolynomial.monomialMap GeoField S2)) := by
  subst h; congr!
theorem mixedDeg4_comp_equiv (e : Fin 4 ≃ Fin 4) (cs : Fin 4 → Class4) (I : Ideal Poly4)
    (S : Finset (Fin 4)) :
    mixedDeg4 (cs ∘ e) I (S.map e.symm.toEmbedding) = mixedDeg4 cs I S := by
  classical
  let e5 : Fin 5 ≃ Fin 5 :=
    { toFun := Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
      invFun := Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
      left_inv := fun x => by
        refine Fin.lastCases ?_ ?_ x
        · change Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc) (Fin.last 4)) = Fin.last 4
          rw [Fin.lastCases_last, Fin.lastCases_last]
        · intro i
          change Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc) i.castSucc) = i.castSucc
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, e.symm_apply_apply]
      right_inv := fun x => by
        refine Fin.lastCases ?_ ?_ x
        · change Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc) (Fin.last 4)) = Fin.last 4
          rw [Fin.lastCases_last, Fin.lastCases_last]
        · intro i
          change Fin.lastCases (Fin.last 4) (fun i => (e i).castSucc)
              (Fin.lastCases (Fin.last 4) (fun i => (e.symm i).castSucc) i.castSucc) = i.castSucc
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, e.apply_symm_apply] }
  have he5_cast : ∀ i : Fin 4, e5 i.castSucc = (e i).castSucc := fun i => by
    change Fin.lastCases (Fin.last 4) (fun j => (e j).castSucc) i.castSucc = (e i).castSucc
    exact Fin.lastCases_castSucc i
  have he5_last : e5 (Fin.last 4) = Fin.last 4 := by
    change Fin.lastCases (Fin.last 4) (fun j => (e j).castSucc) (Fin.last 4) = Fin.last 4
    exact Fin.lastCases_last
  have hfam : ∀ j : Fin 5, family4 (cs ∘ e) j = family4 cs (e5 j) := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · rw [he5_last]; rfl
    · intro i; rw [he5_cast]; simp only [family4, Fin.lastCases_castSucc, Function.comp_apply]
  have hdiag : ∀ J : Finset (Fin 5),
      Low48BentCycle.diagonalExponents (family4 (cs ∘ e))
        (K1_13_6_2_4_1.positiveDiagonal J) =
      Low48BentCycle.diagonalExponents (family4 cs)
        (K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding)) := by
    intro J
    have hpos : ∀ j : Fin 5,
        K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding) (e5 j) =
        K1_13_6_2_4_1.positiveDiagonal J j := fun j => by
      simp [K1_13_6_2_4_1.positiveDiagonal]
    have hpos_symm : ∀ j : Fin 5,
        K1_13_6_2_4_1.positiveDiagonal (J.map e5.toEmbedding) j =
        K1_13_6_2_4_1.positiveDiagonal J (e5.symm j) := fun j => by
      simpa using hpos (e5.symm j)
    ext m
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun j k => u (e5.symm j) (Fin.cast (hpos_symm j) k), fun j k => ?_, ?_⟩
      · have h1 := hu (e5.symm j) (Fin.cast (hpos_symm j) k)
        have h2 : family4 (cs ∘ e) (e5.symm j) = family4 cs j := by rw [hfam, e5.apply_symm_apply]
        rwa [h2] at h1
      · rw [← Equiv.sum_comp e5.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (finCongr (hpos_symm j)) (u (e5.symm j))).symm
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun j k => u (e5 j) (Fin.cast (hpos j).symm k), fun j k => ?_, ?_⟩
      · have h1 := hu (e5 j) (Fin.cast (hpos j).symm k)
        rwa [hfam j]
      · rw [← Equiv.sum_comp e5]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Equiv.sum_comp (finCongr (hpos j).symm) (u (e5 j))).symm
  unfold mixedDeg4 Low48BentCycle.mixedDegree
  have himg_eq : ((S.map e.symm.toEmbedding).image Fin.castSucc).map e5.toEmbedding =
      S.image Fin.castSucc := by
    ext x
    simp only [Finset.mem_map, Finset.mem_image, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨y, ⟨i, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, hj, by rw [he5_cast, e.apply_symm_apply]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e.symm j).castSucc, ⟨e.symm j, ⟨j, hj, rfl⟩, rfl⟩, by rw [he5_cast, e.apply_symm_apply]⟩
  have hcard : ((S.map e.symm.toEmbedding).image Fin.castSucc).card = (S.image Fin.castSucc).card := by
    rw [← himg_eq, Finset.card_map]
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun J _ => J.map e5.toEmbedding) ?_ ?_ ?_ ?_
  · intro J hJ
    rw [Finset.mem_powerset] at hJ ⊢
    rw [← himg_eq]
    exact Finset.map_subset_map.mpr hJ
  · intro J1 _ J2 _ hEq
    exact Finset.map_injective e5.toEmbedding hEq
  · intro K hK
    rw [Finset.mem_powerset] at hK
    refine ⟨K.map e5.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      have hy' := hK hy
      rw [← himg_eq] at hy'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy'
      simpa using hz
    · ext x; simp
  · intro J _
    rw [Finset.card_map]
    congr 1
    exact congrArg (fun p : Polynomial ℚ => p.coeff (S.image Fin.castSucc).card)
      (affineHilbertPolynomial_comap_congr (hdiag J))
theorem incidence_bound {k T : ℕ} (hkT : k < T) (w : I → K) {Γ : Finset K}
    (s : K → Polynomial K)
    (hinj : Set.InjOn s (Γ : Set K))
    (hdeg : ∀ γ ∈ Γ, (s γ).natDegree ≤ k)
    (hhits : ∀ γ ∈ Γ, T ≤ (Finset.univ.filter fun i : I => (s γ).eval (node i) = w i).card)
    (d : ℕ)
    (hfib : ∀ i : I, (∃ γ ∈ Γ, (s γ).eval (node i) ≠ w i) →
      (Γ.filter fun γ => (s γ).eval (node i) = w i).card ≤ d) :
    (T - k) * (Γ.card - 1) ≤ (n7000 - T) * d := by
  classical
  rcases Finset.eq_empty_or_nonempty Γ with rfl | ⟨γ0, hγ0⟩
  · simp
  let hits (γ : K) : Finset I := Finset.univ.filter fun i : I => (s γ).eval (node i) = w i
  let misses : Finset I := Finset.univ \ hits γ0
  have hmiss_card : misses.card ≤ n7000 - T := by
    dsimp only [misses, hits, n7000]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ProximityPrize.Benchmark.IRSProfile.card_index]
    have := hhits γ0 hγ0
    omega
  have hrow : ∀ γ ∈ Γ.erase γ0, T - k ≤ (misses.filter fun i => i ∈ hits γ).card := by
    intro γ hγ
    have hγΓ := Finset.mem_of_mem_erase hγ
    have hne : γ ≠ γ0 := Finset.ne_of_mem_erase hγ
    have hsne : s γ - s γ0 ≠ 0 := sub_ne_zero.mpr (fun heq => hne (hinj hγΓ hγ0 heq))
    have hover : (hits γ ∩ hits γ0).card ≤ k := by
      have hsub : (hits γ ∩ hits γ0).image node ⊆ (s γ - s γ0).roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsne, Polynomial.IsRoot, Polynomial.eval_sub]
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
        rw [h1, h2, sub_self]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ node.injective] at hcard
      have hroots := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (s γ - s γ0))
      have hdsub : (s γ - s γ0).natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg γ hγΓ) (hdeg γ0 hγ0))
      omega
    have heq : misses.filter (fun i => i ∈ hits γ) = hits γ \ hits γ0 := by
      ext i; simp [misses, and_comm]
    rw [heq]
    have hsplit := Finset.card_sdiff_add_card_inter (hits γ) (hits γ0)
    have hh : T ≤ (hits γ).card := hhits γ hγΓ
    omega
  have hcol : ∀ i ∈ misses, ((Γ.erase γ0).filter fun γ => i ∈ hits γ).card ≤ d := by
    intro i hi
    have hmiss : (s γ0).eval (node i) ≠ w i :=
      fun heq => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    refine (Finset.card_le_card ?_).trans (hfib i ⟨γ0, hγ0, hmiss⟩)
    intro γ hγ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h1, (Finset.mem_filter.mp h2).2⟩
  calc (T - k) * (Γ.card - 1)
      = ∑ _γ ∈ Γ.erase γ0, (T - k) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hγ0, mul_comm]
    _ ≤ ∑ γ ∈ Γ.erase γ0, (misses.filter fun i => i ∈ hits γ).card := Finset.sum_le_sum hrow
    _ = ∑ i ∈ misses, ((Γ.erase γ0).filter fun γ => i ∈ hits γ).card := by
        simp only [Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _i ∈ misses, d := Finset.sum_le_sum hcol
    _ = misses.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n7000 - T) * d := Nat.mul_le_mul_right d hmiss_card
lemma dimLE4_pointKer4 (pt : Fin 4 → BaseField) : DimLE4 (pointKer4 pt) 0 := by
  let x5 : Fin 5 → GeoField := Fin.lastCases 0 (fun i => algebraMap BaseField GeoField (pt i))
  have hle_pt : ext5 (pointKer4 pt) ≤ RingHom.ker (MvPolynomial.eval x5) := by
    rw [ext5]; refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]; intro f hf
      change MvPolynomial.eval x5 (toGeo5 f) = 0
      have hev : ∀ g : Poly4, MvPolynomial.eval x5 (toGeo5 g) =
          algebraMap BaseField GeoField (MvPolynomial.eval pt g) := by
        intro g; induction g using MvPolynomial.induction_on with
        | C c => simp [toGeo5]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, map_mul, hp]
          congr 1
          simp [toGeo5, x5, Fin.lastCases_castSucc]
      rw [hev f, RingHom.mem_ker.mp hf, map_zero]
    · rw [Ideal.span_singleton_le_iff_mem]
      change MvPolynomial.eval x5 (MvPolynomial.X (Fin.last 4)) = 0
      simp only [x5, MvPolynomial.eval_X, Fin.lastCases_last]
  have hsurj5 : Function.Surjective (Algebra.linearMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) := by
    intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨MvPolynomial.eval x5 g, ?_⟩
    change Ideal.Quotient.mk (ext5 (pointKer4 pt)) (MvPolynomial.C (MvPolynomial.eval x5 g)) =
      Ideal.Quotient.mk (ext5 (pointKer4 pt)) g
    rw [eq_comm, Ideal.Quotient.eq]
    induction g using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, show p + q - (MvPolynomial.C (MvPolynomial.eval x5 p) +
        MvPolynomial.C (MvPolynomial.eval x5 q)) =
        (p - MvPolynomial.C (MvPolynomial.eval x5 p)) +
        (q - MvPolynomial.C (MvPolynomial.eval x5 q)) by ring]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.eval_X, map_mul,
        show p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval x5 p) * MvPolynomial.C (x5 i) =
          (p - MvPolynomial.C (MvPolynomial.eval x5 p)) * MvPolynomial.X i +
          MvPolynomial.C (MvPolynomial.eval x5 p) * (MvPolynomial.X i - MvPolynomial.C (x5 i)) by ring]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
      refine Fin.lastCases ?_ ?_ i
      · simp only [x5, Fin.lastCases_last, map_zero, sub_zero]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      · intro j
        have hmem : MvPolynomial.X j - MvPolynomial.C (pt j) ∈ pointKer4 pt := by
          simp [pointKer4, RingHom.mem_ker]
        have hm : toGeo5 (MvPolynomial.X j - MvPolynomial.C (pt j)) ∈ ext5 (pointKer4 pt) :=
          Ideal.mem_sup_left (Ideal.mem_map_of_mem toGeo5 hmem)
        simpa [toGeo5, x5, Fin.lastCases_castSucc] using hm
  have hnt : Nontrivial (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    intro htop
    have h1 : (1 : K1_13_6_2.GeoJets5) ∈ RingHom.ker (MvPolynomial.eval x5) := hle_pt (htop ▸ trivial)
    simp [RingHom.mem_ker] at h1
  have hinj : Function.Injective (algebraMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) :=
    RingHom.injective _
  let e : GeoField ≃+* (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) :=
    RingEquiv.ofBijective (algebraMap GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt))) ⟨hinj, hsurj5⟩
  unfold DimLE4 K1_13_6_2_4.DimLE
  have hkr : ringKrullDim (K1_13_6_2.GeoJets5 ⧸ ext5 (pointKer4 pt)) = ringKrullDim GeoField :=
    Order.krullDim_eq_of_orderIso (PrimeSpectrum.comapEquiv e).symm
  rw [hkr, ringKrullDim_eq_zero_of_field]
  simp
private lemma affineHilbertFunction_comap_eq_finrank {k σ R : Type*} [Field k] [Finite σ]
    [CommRing R] [Algebra k R] (φ : MvPolynomial σ k →ₐ[k] R) (J : Ideal R) (N : ℕ) :
    MvPolynomial.affineHilbertFunction (J.comap φ) N =
      Module.finrank k ((MvPolynomial.restrictTotalDegree σ k N).map
        ((Ideal.Quotient.mkₐ k J).comp φ).toLinearMap) := by
  let ψ : MvPolynomial σ k →ₐ[k] R ⧸ J := (Ideal.Quotient.mkₐ k J).comp φ
  have hker : RingHom.ker ψ.toRingHom = J.comap φ := by
    ext f; simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let lift : (MvPolynomial σ k ⧸ J.comap φ) →ₐ[k] (R ⧸ J) :=
    Ideal.Quotient.liftₐ (J.comap φ) ψ fun a ha => by
      have : a ∈ RingHom.ker ψ.toRingHom := hker.symm ▸ ha
      exact RingHom.mem_ker.mp this
  have hlift_inj : Function.Injective lift.toLinearMap := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hsub : ψ (a - b) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    have hmem : a - b ∈ J.comap φ := hker ▸ RingHom.mem_ker.mpr hsub
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hmap : ((MvPolynomial.restrictTotalDegree σ k N).map
      (Ideal.Quotient.mkₐ k (J.comap φ)).toLinearMap).map lift.toLinearMap =
      (MvPolynomial.restrictTotalDegree σ k N).map ψ.toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  change Module.finrank k ((MvPolynomial.restrictTotalDegree σ k N).map
      (Ideal.Quotient.mkₐ k (J.comap φ)).toLinearMap) = _
  rw [← hmap]
  exact (Submodule.equivMapOfInjective lift.toLinearMap hlift_inj _).finrank_eq
private lemma totalDegree_prod_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
theorem affineHilbertPolynomial_ext5_direct_eq (I : Ideal Poly4) :
    MvPolynomial.affineHilbertPolynomial (ext5 I) = MvPolynomial.affineHilbertPolynomial I := by
  let S1 : Set (Fin 4 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1, Finsupp.single 3 1}
  have hS1_fin : S1.Finite := by simp [S1]
  have : Finite S1 := hS1_fin.to_subtype
  have h0S1 : (0 : Fin 4 →₀ ℕ) ∈ S1 := by simp [S1]
  have hfun_eq : ∀ N : ℕ,
      MvPolynomial.affineHilbertFunction (ext5 I) N = MvPolynomial.affineHilbertFunction I N := by
    intro N
    have h4 : MvPolynomial.affineHilbertFunction (I.comap (MvPolynomial.monomialMap BaseField S1)) N =
        MvPolynomial.affineHilbertFunction I N := by
      rw [affineHilbertFunction_comap_eq_finrank (MvPolynomial.monomialMap BaseField S1) I N]
      change Module.finrank BaseField ((MvPolynomial.restrictTotalDegree S1 BaseField N).map
          ((Ideal.Quotient.mkₐ BaseField I).comp (MvPolynomial.monomialMap BaseField S1)).toLinearMap) =
        Module.finrank BaseField ((MvPolynomial.restrictTotalDegree (Fin 4) BaseField N).map
          (Ideal.Quotient.mkₐ BaseField I).toLinearMap)
      apply congrArg (fun M : Submodule BaseField (Poly4 ⧸ I) => Module.finrank BaseField M)
      rw [AlgHom.comp_toLinearMap, Submodule.map_comp]
      congr 1
      apply le_antisymm
      · rintro _ ⟨q, hq, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hq
        rw [MvPolynomial.mem_restrictTotalDegree]
        refine le_trans ?_ hq
        change (MvPolynomial.monomialMap BaseField S1 q).totalDegree ≤ q.totalDegree
        rw [MvPolynomial.monomialMap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
        refine (totalDegree_prod_le _ _).trans ?_
        calc ∑ s : S1, ((MvPolynomial.monomial (s : Fin 4 →₀ ℕ) (1 : BaseField)) ^ m s).totalDegree
            ≤ ∑ s : S1, m s * (MvPolynomial.monomial (s : Fin 4 →₀ ℕ) (1 : BaseField)).totalDegree :=
              Finset.sum_le_sum fun s _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ s : S1, m s * 1 := by
              apply Finset.sum_le_sum; intro s _
              apply Nat.mul_le_mul_left
              have hs : s.1 ∈ S1 := s.2
              simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
              rcases hs with h | h | h | h | h <;> rw [h] <;> simp [MvPolynomial.totalDegree_monomial]
          _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
          _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
      · intro p hp
        rw [MvPolynomial.mem_restrictTotalDegree] at hp
        have hsum := p.support_sum_monomial_coeff
        rw [← hsum]
        refine Submodule.sum_mem _ fun m hm => ?_
        have hm_le : m.sum (fun _ k => k) ≤ N := (MvPolynomial.le_totalDegree hm).trans hp
        have hej (j : Fin 4) : Finsupp.single j 1 ∈ S1 := by fin_cases j <;> simp [S1]
        let qm : MvPolynomial S1 BaseField :=
          MvPolynomial.C (p.coeff m) * ∏ j : Fin 4, MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ ^ m j
        refine ⟨qm, ?_, ?_⟩
        · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
          refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine (totalDegree_prod_le _ _).trans ?_
          calc ∑ j : Fin 4, (MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ ^ m j : MvPolynomial S1 BaseField).totalDegree
              ≤ ∑ j : Fin 4, m j * (MvPolynomial.X ⟨Finsupp.single j 1, hej j⟩ : MvPolynomial S1 BaseField).totalDegree :=
                Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
            _ = ∑ j : Fin 4, m j := by simp
            _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            _ ≤ N := hm_le
        · change MvPolynomial.monomialMap BaseField S1 qm = MvPolynomial.monomial m (p.coeff m)
          dsimp only [qm]
          rw [map_mul, show MvPolynomial.monomialMap BaseField S1 (MvPolynomial.C (p.coeff m)) =
              MvPolynomial.C (p.coeff m) from AlgHom.commutes _ _, map_prod, MvPolynomial.monomial_eq]
          congr 1
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow, MvPolynomial.monomialMap_X]
          dsimp only
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_single_index (by simp), pow_one]
    have h5 : MvPolynomial.affineHilbertFunction
        ((ext5 I).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))) N =
        MvPolynomial.affineHilbertFunction (ext5 I) N := by
      rw [affineHilbertFunction_comap_eq_finrank (MvPolynomial.monomialMap GeoField (emb45Exp '' S1)) (ext5 I) N]
      change Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (emb45Exp '' S1) GeoField N).map
          ((Ideal.Quotient.mkₐ GeoField (ext5 I)).comp (MvPolynomial.monomialMap GeoField (emb45Exp '' S1))).toLinearMap) =
        Module.finrank GeoField ((MvPolynomial.restrictTotalDegree (Fin 5) GeoField N).map
          (Ideal.Quotient.mkₐ GeoField (ext5 I)).toLinearMap)
      apply congrArg (fun M : Submodule GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 I) => Module.finrank GeoField M)
      apply le_antisymm
      · rintro _ ⟨q, hq, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hq
        refine ⟨MvPolynomial.monomialMap GeoField (emb45Exp '' S1) q, ?_, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
        refine le_trans ?_ hq
        rw [MvPolynomial.monomialMap, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
        refine (totalDegree_prod_le _ _).trans ?_
        calc ∑ s : ↑(emb45Exp '' S1), ((MvPolynomial.monomial (s : Fin 5 →₀ ℕ) (1 : GeoField)) ^ m s).totalDegree
            ≤ ∑ s : ↑(emb45Exp '' S1), m s * (MvPolynomial.monomial (s : Fin 5 →₀ ℕ) (1 : GeoField)).totalDegree :=
              Finset.sum_le_sum fun s _ => MvPolynomial.totalDegree_pow _ _
          _ ≤ ∑ s : ↑(emb45Exp '' S1), m s * 1 := by
              apply Finset.sum_le_sum; intro s _
              apply Nat.mul_le_mul_left
              obtain ⟨s4, hs4, heq⟩ := s.2
              rw [← heq]
              simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at hs4
              rcases hs4 with h | h | h | h | h <;> rw [h]
              · simp [emb45Exp_zero]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
              · simp [emb45Exp_single, MvPolynomial.totalDegree_monomial]
          _ = m.sum (fun _ k => k) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; simp
          _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hm
      · rintro _ ⟨p, hp, rfl⟩
        rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree] at hp
        have hsum := p.support_sum_monomial_coeff
        change Ideal.Quotient.mk (ext5 I) p ∈ _
        rw [← hsum, map_sum]
        refine Submodule.sum_mem _ fun m hm => ?_
        by_cases hm4 : m (Fin.last 4) = 0
        · have hm_le : m.sum (fun _ k => k) ≤ N := (MvPolynomial.le_totalDegree hm).trans hp
          have hej (j : Fin 4) : emb45Exp (Finsupp.single j 1) ∈ emb45Exp '' S1 :=
            ⟨Finsupp.single j 1, by fin_cases j <;> simp [S1], rfl⟩
          let qm : MvPolynomial (emb45Exp '' S1) GeoField :=
            MvPolynomial.C (p.coeff m) * ∏ j : Fin 4, MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ ^ m j.castSucc
          refine ⟨qm, ?_, ?_⟩
          · rw [SetLike.mem_coe, MvPolynomial.mem_restrictTotalDegree]
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            refine (totalDegree_prod_le _ _).trans ?_
            calc ∑ j : Fin 4, (MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ ^ m j.castSucc :
                    MvPolynomial (emb45Exp '' S1) GeoField).totalDegree
                ≤ ∑ j : Fin 4, m j.castSucc * (MvPolynomial.X ⟨emb45Exp (Finsupp.single j 1), hej j⟩ :
                    MvPolynomial (emb45Exp '' S1) GeoField).totalDegree :=
                  Finset.sum_le_sum fun j _ => MvPolynomial.totalDegree_pow _ _
              _ = ∑ j : Fin 4, m j.castSucc := by simp
              _ ≤ m.sum (fun _ k => k) := by
                  conv_rhs => rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc, hm4, add_zero]
              _ ≤ N := hm_le
          · change Ideal.Quotient.mk (ext5 I) (MvPolynomial.monomialMap GeoField (emb45Exp '' S1) qm) =
              Ideal.Quotient.mk (ext5 I) (MvPolynomial.monomial m (p.coeff m))
            congr 1
            dsimp only [qm]
            rw [map_mul, show MvPolynomial.monomialMap GeoField (emb45Exp '' S1) (MvPolynomial.C (p.coeff m)) =
                MvPolynomial.C (p.coeff m) from AlgHom.commutes _ _, map_prod, MvPolynomial.monomial_eq]
            congr 1
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            conv_rhs => rw [Fin.prod_univ_castSucc, hm4, pow_zero, mul_one]
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [map_pow, MvPolynomial.monomialMap_X]
            dsimp only
            rw [emb45Exp_single, MvPolynomial.monomial_eq, map_one, one_mul,
              Finsupp.prod_single_index (by simp), pow_one]
        · have hmem : MvPolynomial.monomial m (p.coeff m) ∈ ext5 I := by
            rw [MvPolynomial.monomial_eq]
            have hfac : MvPolynomial.X (Fin.last 4) ∣ (m.prod fun i e => (MvPolynomial.X i : K1_13_6_2.GeoJets5) ^ e) := by
              rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
                Fin.prod_univ_castSucc]
              exact dvd_mul_of_dvd_right (dvd_pow_self _ hm4) _
            obtain ⟨r, hr⟩ := hfac
            rw [hr, mul_left_comm]
            exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
          exact Submodule.zero_mem _
    rw [← h5, ← h4]
    exact affineHilbertFunction_ext5_eq I S1 h0S1 N
  obtain ⟨N0, hN0⟩ := MvPolynomial.exists_eval_affineHilbertPolynomial I
  symm
  refine MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0) fun N hN => ?_
  rw [hN0 N hN, ← hfun_eq N]
theorem natDegree_affineHilbertPolynomial_ext5_eq (I : Ideal Poly4) :
    (MvPolynomial.affineHilbertPolynomial (ext5 I)).natDegree =
      (MvPolynomial.affineHilbertPolynomial I).natDegree :=
  congrArg Polynomial.natDegree (affineHilbertPolynomial_ext5_direct_eq I)
lemma dimLE4_iff_hilbert_le {P : Ideal Poly4} (hP : P ≠ ⊤) (d : ℕ) :
    DimLE4 P d ↔ (MvPolynomial.affineHilbertPolynomial (ext5 P)).natDegree ≤ d := by
  constructor
  · exact K1_13_6_2_4_2.hilbert_degree_le
  · intro hdeg
    have hP5 : ext5 P ≠ ⊤ := by
      intro htop
      let S0 : Set (Fin 4 →₀ ℕ) := {0}
      have h0S0 : (0 : Fin 4 →₀ ℕ) ∈ S0 := Set.mem_singleton 0
      have hhf := affineHilbertFunction_ext5_eq P S0 h0S0 0
      rw [htop] at hhf
      have hLHS : MvPolynomial.affineHilbertFunction
          ((⊤ : Ideal K1_13_6_2.GeoJets5).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S0))) 0 = 0 := by
        have htop' : (⊤ : Ideal K1_13_6_2.GeoJets5).comap (MvPolynomial.monomialMap GeoField (emb45Exp '' S0)) = ⊤ :=
          Ideal.comap_top
        rw [htop']
        have : Subsingleton (MvPolynomial (emb45Exp '' S0) GeoField ⧸ (⊤ : Ideal _)) :=
          Ideal.Quotient.subsingleton_iff.mpr rfl
        exact Submodule.finrank_eq_zero.mpr (Subsingleton.eq_zero _)
      have hRHS_pos : 0 < MvPolynomial.affineHilbertFunction
          (P.comap (MvPolynomial.monomialMap BaseField S0)) 0 := by
        let J0 := P.comap (MvPolynomial.monomialMap BaseField S0)
        have h1not : (1 : MvPolynomial S0 BaseField) ∉ J0 := by
          intro h1
          have : (1 : Poly4) ∈ P := by simpa [J0] using h1
          exact hP (Ideal.eq_top_of_isUnit_mem P this isUnit_one)
        have hmem1 : (1 : MvPolynomial S0 BaseField) ∈ MvPolynomial.restrictTotalDegree S0 BaseField 0 := by
          rw [MvPolynomial.mem_restrictTotalDegree]; simp
        have hne : Ideal.Quotient.mk J0 (1 : MvPolynomial S0 BaseField) ≠ 0 :=
          mt Ideal.Quotient.eq_zero_iff_mem.mp h1not
        change 0 < Module.finrank BaseField ((MvPolynomial.restrictTotalDegree S0 BaseField 0).map
            (Ideal.Quotient.mkₐ BaseField J0).toLinearMap)
        have : Nontrivial ((MvPolynomial.restrictTotalDegree S0 BaseField 0).map
            (Ideal.Quotient.mkₐ BaseField J0).toLinearMap) :=
          ⟨⟨⟨Ideal.Quotient.mk J0 1, ⟨1, hmem1, rfl⟩⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      omega
    have := Ideal.Quotient.nontrivial_iff.mpr hP5
    obtain ⟨s, g, hg_inj, hg_fin⟩ :=
      exists_finite_inj_algHom_of_fg GeoField (K1_13_6_2.GeoJets5 ⧸ ext5 P)
    have hdeg_s := MvPolynomial.natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective
      g hg_fin hg_inj
    rw [Nat.card_fin] at hdeg_s
    let _ : Algebra (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) := g.toRingHom.toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) := hg_fin
    have : Algebra.IsIntegral (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P) :=
      Algebra.IsIntegral.of_finite _ _
    have hle_s : ringKrullDim (K1_13_6_2.GeoJets5 ⧸ ext5 P) ≤
        ringKrullDim (MvPolynomial (Fin s) GeoField) := by
      apply Order.krullDim_le_of_strictMono
        (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin s) GeoField) (K1_13_6_2.GeoJets5 ⧸ ext5 P)))
      intro a b hab
      exact Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin s) GeoField)
        (show a.asIdeal < b.asIdeal from hab)
    have hs_dim : ringKrullDim (MvPolynomial (Fin s) GeoField) = ((s : ℕ∞) : WithBot ℕ∞) := by
      simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    unfold DimLE4 K1_13_6_2_4.DimLE
    refine hle_s.trans ?_
    rw [hs_dim]
    have hsd : s ≤ d := by omega
    exact_mod_cast hsd
lemma natDegree_ext5_principalCut {S C : Ideal Poly4} (hP : S.IsPrime) {D : Poly4}
    (hprop : D ∉ S) (hmin : (S ⊔ Ideal.span {D}).IsMinimalPrime C) :
    (MvPolynomial.affineHilbertPolynomial (ext5 C)).natDegree + 1 =
      (MvPolynomial.affineHilbertPolynomial (ext5 S)).natDegree := by
  have := hP
  rw [natDegree_affineHilbertPolynomial_ext5_eq C, natDegree_affineHilbertPolynomial_ext5_eq S]
  exact MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hprop hmin
lemma one_le_curveDeg4_J0_of_vertical {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    (hnd0 : ¬ DimLE4 C 0) {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    (hvert : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∈ C) :
    1 ≤ curveDeg4 C J0Class4 := by
  have hne : C ≠ pointKer4 pt := fun heq => hnd0 (heq ▸ dimLE4_pointKer4 pt)
  have hex_i : ∃ i : Fin 4, MvPolynomial.X i - MvPolynomial.C (pt i) ∉ C := by
    by_contra! hall
    apply hne
    apply le_antisymm hon
    have hsub : ∀ f : Poly4, f - MvPolynomial.C (MvPolynomial.eval pt f) ∈ C := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (MvPolynomial.C (MvPolynomial.eval pt p) +
          MvPolynomial.C (MvPolynomial.eval pt q)) =
          (p - MvPolynomial.C (MvPolynomial.eval pt p)) +
          (q - MvPolynomial.C (MvPolynomial.eval pt q)) by ring]
        exact Ideal.add_mem C hp hq
      | mul_X p i hp =>
        rw [map_mul, MvPolynomial.eval_X, map_mul,
          show p * MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval pt p) * MvPolynomial.C (pt i) =
            (p - MvPolynomial.C (MvPolynomial.eval pt p)) * MvPolynomial.X i +
            MvPolynomial.C (MvPolynomial.eval pt p) * (MvPolynomial.X i - MvPolynomial.C (pt i)) by ring]
        exact Ideal.add_mem C (Ideal.mul_mem_right _ C hp) (Ideal.mul_mem_left C _ (hall i))
    intro f hf
    have := hsub f
    rwa [RingHom.mem_ker.mp hf, map_zero, sub_zero] at this
  obtain ⟨i, hi⟩ := hex_i
  have hi3 : i ≠ 3 := fun h => hi (h ▸ hvert)
  have hcap : HasCap4 (MvPolynomial.X i - MvPolynomial.C (pt i)) J0Class4 := by
    refine hasCap4_sub ?_ (hasCap4_C _ _)
    match i with
    | ⟨0, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0
    | ⟨1, _⟩ => exact hasCap4_mono (leClass4_mk le_rfl le_rfl (Nat.zero_le _) (by decide) le_rfl) hasCap4_X_1
    | ⟨2, _⟩ => exact hasCap4_X_2
    | ⟨3, _⟩ => exact (hi3 rfl).elim
  let cs : Fin 4 → Class4 := ![J0Class4, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim)
    (MvPolynomial.X i - MvPolynomial.C (pt i)) (by simpa [cs] using hcap) hi
    ({pt} : Finset (Fin 4 → BaseField)) pointKer4 (fun _ => 1)
    (fun _ _ _ _ heq => pointKer4_injective heq)
    (fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact point_component4_poly4 hP hdim hon hi (by simp))
  have hsum : ∑ x ∈ ({pt} : Finset (Fin 4 → BaseField)), ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 x) ∅ = 1 := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
lemma one_le_curveDeg4_U_of_domZ {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {pt : Fin 4 → BaseField} (hon : C ≤ pointKer4 pt)
    (hdom : MvPolynomial.X 3 - MvPolynomial.C (pt 3) ∉ C) :
    1 ≤ curveDeg4 C UClass4 := by
  have hcap : HasCap4 (MvPolynomial.X 3 - MvPolynomial.C (pt 3)) UClass4 :=
    hasCap4_sub hasCap4_X_3 (hasCap4_C _ _)
  let cs : Fin 4 → Class4 := ![UClass4, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim)
    (MvPolynomial.X 3 - MvPolynomial.C (pt 3)) (by simpa [cs] using hcap) hdom
    ({pt} : Finset (Fin 4 → BaseField)) pointKer4 (fun _ => 1)
    (fun _ _ _ _ heq => pointKer4_injective heq)
    (fun x hx => by
      rw [Finset.mem_singleton.mp hx]
      exact point_component4_poly4 hP hdim hon hdom (by simp))
  have hsum : ∑ x ∈ ({pt} : Finset (Fin 4 → BaseField)), ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 x) ∅ = 1 := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def zCoeff (r : ℕ) (f : Poly4) : Poly4 :=
  ∑ m ∈ f.support.filter (fun m => m 3 = r),
    MvPolynomial.monomial (m - Finsupp.single 3 r) (f.coeff m)
lemma sum_zCoeff_eq (f : Poly4) :
    ∑ r ∈ Finset.range (f.degreeOf 3 + 1), zCoeff r f * MvPolynomial.X 3 ^ r = f := by
  classical
  have hterm : ∀ r : ℕ,
      zCoeff r f * MvPolynomial.X 3 ^ r =
        ∑ m ∈ f.support.filter (fun m => m 3 = r), MvPolynomial.monomial m (f.coeff m) := by
    intro r
    rw [zCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm3 := (Finset.mem_filter.mp hm).2
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun e => MvPolynomial.monomial e (f.coeff m)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hi : 3 = i
    · subst hi; simp [hm3]
    · simp [hi]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion]
  · conv_rhs => rw [← f.support_sum_monomial_coeff]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hm, _⟩; exact hm
    · intro hm
      refine ⟨m 3, Nat.lt_succ_of_le ?_, hm, rfl⟩
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s 3) hm
  · intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    exact hne ((Finset.mem_filter.mp hm1).2.symm.trans (Finset.mem_filter.mp hm2).2)
theorem finrank_le_curveDeg4_var (v : Fin 4) (Dv : Class4)
    (hDv_ch : Chamber4 Dv.1) (hX : HasCap4 (MvPolynomial.X v) Dv)
    {C : Ideal Poly4} (_hP : C.IsPrime) (hdim : DimLE4 C 1)
    {m : ℕ} (b : Fin m → Poly4)
    (hli : ∀ c : Fin m → Polynomial BaseField,
      (∑ j, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j) * b j) ∈ C →
      ∀ j, c j = 0) :
    (m : ℚ) ≤ curveDeg4 C Dv := by
  classical
  let cs : Fin 4 → Class4 := ![Dv, unitClass4, unitClass4, unitClass4]
  let B : Low48BentCycle.Family := family4 cs
  have h0B : ∀ i : Fin 5, (0 : Fin 5 →₀ ℕ) ∈ B i := zero_mem_family4 cs

  obtain ⟨p, _, hp, _, _⟩ := K1_13_6_2_4_1.forms_of_counts K1_13_6_2_4_1_1.proof
    (Low48BentCycle.Generator B) (Low48BentCycle.slot B)
    (Low48BentCycle.gradedIdeal B (ext5 C)) (Low48BentCycle.gradedIdeal B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C))
    (Low48BentCycle.gradedIdeal_homogeneous B (ext5 C)) le_rfl
  obtain ⟨N0, hN0⟩ := hp
  have hdiag (t : K1_13_6_2_4_1.Grade) (_ : ∀ j, 0 < t j) (n : ℕ) :=
    Low48BentCycle.diagonal_hilbert B h0B (ext5 C) t n
  have hdeg_p : p.totalDegree ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsup : ∃ α ∈ p.support, 2 ≤ α.sum (fun _ k => k) := by
      rw [MvPolynomial.totalDegree] at hgt
      by_contra! hall
      have hle : p.support.sup (fun s => s.sum (fun _ k => k)) ≤ 1 := Finset.sup_le fun α hα => by
        have := hall α hα; omega
      omega





    let d := p.totalDegree
    have hd2 : 2 ≤ d := hgt
    let pd : MvPolynomial (Fin 5) ℚ := MvPolynomial.homogeneousComponent d p
    have hpd_ne : pd ≠ 0 := by
      obtain ⟨α, hα, hαd⟩ : ∃ α ∈ p.support, α.sum (fun _ k => k) = d := by
        have hne_s : p.support.Nonempty := by
          obtain ⟨α, hα, _⟩ := hsup; exact ⟨α, hα⟩
        obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hne_s (fun s : Fin 5 →₀ ℕ => s.sum (fun _ k => k))
        exact ⟨α, hα, by rw [Finset.sup'_eq_sup] at hmax; exact hmax.symm⟩
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 5) ℚ => q.coeff α) h0
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left (show Finsupp.degree α = d from hαd)] at hc
      exact MvPolynomial.mem_support_iff.mp hα hc

    have hex_t : ∃ t : Fin 5 → ℕ, (∀ i, 1 ≤ t i) ∧ MvPolynomial.eval (fun i => (t i : ℚ)) pd ≠ 0 := by

      have hgen : ∀ (k : ℕ) (q : MvPolynomial (Fin k) ℚ), q ≠ 0 →
          ∃ t : Fin k → ℕ, (∀ i, 1 ≤ t i) ∧ MvPolynomial.eval (fun i => (t i : ℚ)) q ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro q hq
          refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
          have hqeq : q = MvPolynomial.C (MvPolynomial.eval (fun i => ((Fin.elim0 i : ℕ) : ℚ)) q) := by
            apply MvPolynomial.ext; intro m
            have hm0 : m = 0 := by ext i; exact i.elim0
            subst hm0
            rw [MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.eval_eq']
            by_cases h0s : (0 : Fin 0 →₀ ℕ) ∈ q.support
            · have hsub : q.support = {0} := by
                ext s; simp only [Finset.mem_singleton]
                constructor
                · intro _; ext i; exact i.elim0
                · rintro rfl; exact h0s
              rw [hsub, Finset.sum_singleton]; simp
            · rw [MvPolynomial.notMem_support_iff.mp h0s]
              symm; apply Finset.sum_eq_zero; intro s hs
              have hs0 : s = 0 := by ext i; exact i.elim0
              exact (h0s (hs0 ▸ hs)).elim
          intro h0; rw [h0, map_zero] at hqeq; exact hq hqeq
        | succ k ihk =>
          intro q hq
          let q' : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k q
          have hq'ne : q' ≠ 0 := fun h0 => hq ((MvPolynomial.finSuccEquiv ℚ k).injective (by simp [q', h0]))
          have hlc_ne : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'ne
          obtain ⟨t', ht'1, ht'ne⟩ := ihk q'.leadingCoeff hlc_ne
          let u : Polynomial ℚ := q'.map (MvPolynomial.eval (fun i => (t' i : ℚ)))
          have hu_ne : u ≠ 0 := by
            intro h0
            have hcoeff : u.coeff q'.natDegree = 0 := by rw [h0, Polynomial.coeff_zero]
            rw [Polynomial.coeff_map] at hcoeff
            exact ht'ne hcoeff

          have hex_a : ∃ a : ℕ, 1 ≤ a ∧ u.eval (a : ℚ) ≠ 0 := by
            by_contra! hall
            have hsub : ((Finset.Icc 1 (u.natDegree + 1)).image (fun a : ℕ => (a : ℚ))) ⊆ u.roots.toFinset := by
              intro x hx
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hu_ne, Polynomial.IsRoot]
              exact hall a (Finset.mem_Icc.mp ha).1
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at hcard
            have hroots := (Multiset.toFinset_card_le u.roots).trans (Polynomial.card_roots' u)
            omega
          obtain ⟨a, ha1, hane⟩ := hex_a
          let t : Fin (k + 1) → ℕ := Fin.cons a t'
          refine ⟨t, fun i => Fin.cases ha1 ht'1 i, ?_⟩
          have heval : MvPolynomial.eval (fun i => (t i : ℚ)) q = u.eval (a : ℚ) := by
            have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i => (t' i : ℚ)) (y := (a : ℚ)) q
            have hfun : Fin.cons (a : ℚ) (fun i => (t' i : ℚ)) = fun i => (t i : ℚ) := by
              ext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [← hfun, h1]
          rw [heval]; exact hane
      exact hgen 5 pd hpd_ne
    obtain ⟨t, ht1, htne⟩ := hex_t
    let tG : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm t

    let qn : Polynomial ℚ :=
      ∑ α ∈ p.support, Polynomial.C (p.coeff α * ∏ i : Fin 5, (t i : ℚ) ^ α i) *
        Polynomial.X ^ (α.sum fun _ k => k)
    have hqn_eval : ∀ n : ℕ, qn.eval (n : ℚ) = p.eval (fun i => ((n * t i : ℕ) : ℚ)) := by
      intro n
      dsimp only [qn]
      rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Nat.cast_mul, mul_pow, Finset.prod_mul_distrib]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.prod_pow_eq_pow_sum]
      ring
    have hqn_coeff_d : qn.coeff d = MvPolynomial.eval (fun i => (t i : ℚ)) pd := by
      dsimp only [qn, pd]
      rw [← Polynomial.lcoeff_apply, map_sum, MvPolynomial.eval_eq']
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [MvPolynomial.homogeneousComponent_apply]
      have hsup_sub : (MvPolynomial.homogeneousComponent d p).support ⊆ p.support := by
        intro α hα
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        split_ifs at hα
        · exact MvPolynomial.mem_support_iff.mpr hα
        · exact (hα rfl).elim
      rw [← MvPolynomial.homogeneousComponent_apply,
        Finset.sum_subset hsup_sub (fun α _ hnot => by
          rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [MvPolynomial.coeff_homogeneousComponent]
      have hdeg_eq : (Finsupp.degree α = d) ↔ (d = α.sum fun _ k => k) := by
        change (α.sum fun _ k => k) = d ↔ _; exact eq_comm
      by_cases hαd : Finsupp.degree α = d
      · rw [ite_eq_left hαd, ite_eq_left (hdeg_eq.mp hαd), mul_one]
      · rw [ite_eq_right hαd, ite_eq_right (mt hdeg_eq.mpr hαd), mul_zero, zero_mul]
    have hqn_deg : d ≤ qn.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      rw [hqn_coeff_d]; exact htne
    have hqn_eq : qn = MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG) := by
      apply MvPolynomial.eq_affineHilbertPolynomial_of_eval_eq (N₀ := N0)
      intro n hn
      have hnt_ge : ∀ i : Fin 5, N0 ≤ (n • tG) i := fun i => by
        change N0 ≤ n * t i
        have := ht1 i; nlinarith
      have hnt_eval : p.eval (fun i => ((n * t i : ℕ) : ℚ)) = p.eval (fun i => (((n • tG) i : ℕ) : ℚ)) := rfl
      rw [hqn_eval n, hnt_eval, hN0 (n • tG) hnt_ge]
      exact congrArg (Nat.cast (R := ℚ)) (Low48BentCycle.diagonal_hilbert B h0B (ext5 C) tG n)

    have hdiag_dim : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).natDegree ≤ 1 := by
      have hle_ext : (MvPolynomial.affineHilbertPolynomial (Low48BentCycle.diagonalIdeal B (ext5 C) tG)).natDegree ≤
          (MvPolynomial.affineHilbertPolynomial (ext5 C)).natDegree := by
        let φ := MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B tG)
        let ψ : (MvPolynomial (Low48BentCycle.diagonalExponents B tG) GeoField ⧸
            Low48BentCycle.diagonalIdeal B (ext5 C) tG) →ₐ[GeoField] (K1_13_6_2.GeoJets5 ⧸ ext5 C) :=
          Ideal.quotientMapₐ (ext5 C) φ le_rfl
        have hψ_inj : Function.Injective ψ := Ideal.quotientMap_injective' (H := le_rfl) le_rfl
        exact MvPolynomial.natDegree_affineHilbertPolynomial_le_of_injective ψ hψ_inj
      exact hle_ext.trans (K1_13_6_2_4_2.hilbert_degree_le hdim)
    rw [hqn_eq] at hqn_deg
    omega

  have hlin : ∀ t : Fin 5 → ℚ, p.eval t = p.coeff 0 + ∑ i : Fin 5, p.coeff (Finsupp.single i 1) * t i := by
    intro t
    rw [MvPolynomial.eval_eq']
    let Slin : Finset (Fin 5 →₀ ℕ) := insert 0 (Finset.univ.image fun i : Fin 5 => Finsupp.single i 1)
    have hsub : p.support ⊆ Slin := by
      intro α hα
      have hle : α.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hdeg_p
      by_cases h0 : α = 0
      · subst h0; exact Finset.mem_insert_self _ _
      · have hex : ∃ i : Fin 5, α i ≠ 0 := by
          by_contra! hall; exact h0 (Finsupp.ext hall)
        obtain ⟨i, hi⟩ := hex
        have hsum_eq : ∑ j : Fin 5, α j ≤ 1 := by
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
        have hsingle : α = Finsupp.single i 1 := by
          ext j
          by_cases hij : j = i
          · subst hij
            have hle1 : α j ≤ ∑ k : Fin 5, α k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            simp; omega
          · have h2 : α i + α j ≤ ∑ k : Fin 5, α k := by
              have hpair := Finset.sum_le_sum_of_subset (f := fun k => α k) (Finset.subset_univ {i, j})
              rw [Finset.sum_pair (Ne.symm hij)] at hpair; exact hpair
            simp [Ne.symm hij]; omega
        rw [hsingle]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.sum_subset hsub (fun α _ hnot => by rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul])]
    have h0not : (0 : Fin 5 →₀ ℕ) ∉ Finset.univ.image (fun i : Fin 5 => Finsupp.single i 1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg (fun s : Fin 5 →₀ ℕ => s i) hi
      simp at this
    rw [Finset.sum_insert h0not]
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.sum_image (fun i _ j _ heq => by
      by_contra hne
      have := congrArg (fun s : Fin 5 →₀ ℕ => s i) heq
      simp [hne] at this)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Finset.prod_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (fun h => (h (Finset.mem_univ i)).elim)]
    simp

  have hcur_eq : curveDeg4 C Dv = p.coeff (Finsupp.single 0 1) / 2 := by
    have hm0 := Low48BentCycle.mixedDegree_eq B (ext5 C) {0} ⟨N0, hN0⟩ hdiag
    have hsq : K1_13_6_2_4_1.squarefree ({0} : Finset (Fin 5)) = Finsupp.single 0 1 := by
      ext j; fin_cases j <;> simp [K1_13_6_2_4_1.squarefree, K1_13_6_2_4_1.unitGrade]
    rw [hsq, Finset.card_singleton, pow_one] at hm0
    have himg : ({0} : Finset (Fin 4)).image Fin.castSucc = ({0} : Finset (Fin 5)) := by decide
    change Low48BentCycle.mixedDegree B (ext5 C) (({0} : Finset (Fin 4)).image Fin.castSucc) = _
    rw [himg, hm0]

  let r : ℕ := Finset.univ.sup (fun j : Fin m => (b j).totalDegree)
  let N1 : ℕ := max (max N0 r) 1

  have hbound : ∀ N : ℕ, max N0 1 ≤ N →
      ((m * (2 * N + 1) : ℕ) : ℚ) ≤
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
    intro N hN
    let t : K1_13_6_2_4_1.Grade := Finsupp.equivFunOnFinite.symm (fun i => if i = 0 then N else N1)
    have ht_apply : ∀ i : Fin 5, t i = if i = 0 then N else N1 := fun i => rfl
    have ht_ge : ∀ i : Fin 5, N0 ≤ t i := fun i => by
      rw [ht_apply]; split_ifs <;> omega
    have hfin_eq : (Module.finrank GeoField
        ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
          (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) : ℚ) =
        p.coeff 0 + p.coeff (Finsupp.single 0 1) * (N : ℚ) +
        (∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)) := by
      have h1 := Low48BentCycle.diagonal_hilbert B h0B (ext5 C) t 1
      rw [one_smul] at h1
      have haff := K1_13_6_2_4_1_2.quotient_image_finrank
        (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1)
        (Low48BentCycle.diagonalIdeal B (ext5 C) t) (ext5 C)
        (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B t))
        le_rfl (fun _ _ h => h)
      have hzero_diag : (0 : (Fin 5 →₀ ℕ)) ∈ Low48BentCycle.diagonalExponents B t :=
        ⟨fun _ _ => 0, fun i _ => h0B i, by simp⟩
      have himg := K1_13_6_2_4_1_2.affine_image (Low48BentCycle.diagonalExponents B t) hzero_diag 1
      have himg' : (MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1).map
          (MvPolynomial.monomialMap GeoField (Low48BentCycle.diagonalExponents B t)).toLinearMap =
          MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t) := by
        simpa only [one_smul] using himg
      have hq : K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B)
          (Low48BentCycle.gradedIdeal B (ext5 C)) t =
          Module.finrank GeoField
            ((MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
              (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap) := by
        rw [h1]
        change Module.finrank GeoField
            ((MvPolynomial.restrictTotalDegree (Low48BentCycle.diagonalExponents B t) GeoField 1).map
              (Ideal.Quotient.mkₐ GeoField (Low48BentCycle.diagonalIdeal B (ext5 C) t)).toLinearMap) = _
        rw [haff, himg']
      have hN0t : MvPolynomial.eval (fun j => (t j : ℚ)) p =
          (K1_13_6_2_4_1.gradedHilbert (Low48BentCycle.slot B) (Low48BentCycle.gradedIdeal B (ext5 C)) t : ℚ) :=
        hN0 t ht_ge
      rw [← hq, ← hN0t, hlin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
      have ht0 : (t 0 : ℚ) = (N : ℚ) := by simp [ht_apply]
      rw [ht0, ← add_assoc]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [ht_apply, hi0])
    rw [← hfin_eq]
    norm_cast

    let ι := Fin m × Fin (2 * N + 1)
    let f4 : ι → Poly4 := fun x => MvPolynomial.X v ^ (x.2 : ℕ) * b x.1

    have hsupp : ∀ x : ι, toGeo5 (f4 x) ∈
        MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t) := by
      intro ⟨j, k⟩
      rw [MvPolynomial.mem_restrictSupport_iff]
      intro s hs
      have hmul_cap : HasCap4 (f4 (j, k)) (addClass4 (scaleClass4 (2 * N) Dv) (scaleClass4 r unitClass4)) := by
        refine hasCap4_mul ?_ ?_
        · have hpow : HasCap4 (MvPolynomial.X v ^ (k : ℕ)) (scaleClass4 (k : ℕ) Dv) := hasCap4_pow hX k
          have hk_le : (k : ℕ) ≤ 2 * N := Nat.lt_succ_iff.mp k.2
          exact hasCap4_mono
            (leClass4_mk (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le)
              (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le) (Nat.mul_le_mul_right _ hk_le)) hpow
        · intro u hu
          have htd : u.sum (fun _ e => e) ≤ r :=
            (MvPolynomial.le_totalDegree hu).trans (Finset.le_sup (f := fun i => (b i).totalDegree) (Finset.mem_univ j))
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at htd
          simp only [Support4Cap, Set.mem_ofPred_eq, scaleClass4, scaleCap4, unitClass4, unitCap4, mul_one]
          omega

      have hto : toGeo5 (f4 (j, k)) = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.map (algebraMap BaseField GeoField) (f4 (j, k))) := by
        unfold toGeo5
        induction (f4 (j, k)) using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp]; simp
      rw [hto, MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
      have hu4 : u ∈ (f4 (j, k)).support := MvPolynomial.support_map_subset _ _ hu
      have hu_mem : emb45Exp u ∈ Support4Cap5 (addClass4 (scaleClass4 (2 * N) Dv) (scaleClass4 r unitClass4)) := by
        rw [support4Cap5_eq_image]
        exact ⟨u, hmul_cap u hu4, rfl⟩
      rw [← support4Cap5_add (chamber4_scale hDv_ch (2 * N)) (chamber4_scale chamber4_unit r)] at hu_mem
      obtain ⟨s0, hs0, s1, hs1, hseq⟩ := Set.mem_add.mp hu_mem
      have hs0' : s0 ∈ N • B 0 := by
        have hB0 : B 0 = Support4Cap5 (scaleClass4 2 Dv) := family4_castSucc cs 0
        rw [hB0, support4Cap5_nsmul (c := scaleClass4 2 Dv) (chamber4_scale hDv_ch 2)]
        have hsc : scaleClass4 N (scaleClass4 2 Dv) = scaleClass4 (2 * N) Dv := by
          simp only [scaleClass4, scaleCap4]; ext <;> ring
        simpa [hsc] using hs0
      have hs1' : s1 ∈ N1 • B 1 := by
        have hB1 : B 1 = Support4Cap5 (scaleClass4 2 unitClass4) := family4_castSucc cs 1
        rw [hB1, support4Cap5_nsmul (c := scaleClass4 2 unitClass4) (chamber4_scale chamber4_unit 2)]
        have hle : leClass4 (scaleClass4 r unitClass4) (scaleClass4 N1 (scaleClass4 2 unitClass4)) := by
          simp only [leClass4, leCap4, scaleClass4, scaleCap4, unitClass4, unitCap4]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        exact support4Cap5_mono hle hs1

      have ht_sum : emb45Exp u = s0 + s1 := hseq.symm
      change emb45Exp u ∈ Low48BentCycle.diagonalExponents B t
      rw [ht_sum]

      have h0_smul : ∀ i : Fin 5, (0 : (Fin 5 →₀ ℕ)) ∈ t i • B i := fun i => by
        induction (t i) with
        | zero => simp
        | succ q ih => rw [succ_nsmul]; simpa using Set.add_mem_add ih (h0B i)


      have hmem_nsmul : ∀ (q : ℕ) (S : Set (Fin 5 →₀ ℕ)) (w : (Fin 5 →₀ ℕ)),
          w ∈ q • S → ∃ g : Fin q → (Fin 5 →₀ ℕ), (∀ a, g a ∈ S) ∧ ∑ a : Fin q, g a = w := by
        intro q S
        induction q with
        | zero =>
          intro w hw; simp at hw; exact ⟨Fin.elim0, fun a => a.elim0, by simp [hw]⟩
        | succ q ih =>
          intro w hw
          rw [succ_nsmul] at hw
          obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Set.mem_add.mp hw
          obtain ⟨g, hg, hsum⟩ := ih w1 hw1
          refine ⟨Fin.snoc g w2, fun a => Fin.lastCases (by simpa [Fin.snoc_last] using hw2)
            (fun j => by simpa [Fin.snoc_castSucc] using hg j) a, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last, hsum]
      obtain ⟨g0, hg0, hsum0⟩ := hmem_nsmul N (B 0) s0 hs0'
      obtain ⟨g1, hg1, hsum1⟩ := hmem_nsmul N1 (B 1) s1 hs1'
      refine ⟨fun i =>
          if h0 : i = 0 then (fun a => g0 (a.cast (by simp [t, h0])))
          else if h1 : i = 1 then (fun a => g1 (a.cast (by simp [t, h1])))
          else fun _ => 0, ?_, ?_⟩
      · intro i a
        dsimp only
        by_cases h0 : i = 0
        · rw [dite_eq_left h0]; subst h0; exact hg0 _
        · rw [dite_eq_right h0]
          by_cases h1 : i = 1
          · rw [dite_eq_left h1]; subst h1; exact hg1 _
          · rw [dite_eq_right h1]; exact h0B i
      · rw [Fin.sum_univ_five]
        have hs0_eq : (∑ a : Fin (t 0), g0 (a.cast (by simp [t]))) = s0 := by
          have : t 0 = N := by simp [t]
          rw [← hsum0]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        have hs1_eq : (∑ a : Fin (t 1), g1 (a.cast (by simp [t]))) = s1 := by
          have : t 1 = N1 := by simp [t]
          rw [← hsum1]
          exact Finset.sum_bij (fun a _ => a.cast this) (fun _ _ => Finset.mem_univ _)
            (fun a1 _ a2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨b.cast this.symm, Finset.mem_univ _, by ext; simp⟩) (fun _ _ => rfl)
        simp [hs0_eq, hs1_eq]

    have hli4 : LinearIndependent BaseField (fun x : ι => Ideal.Quotient.mk C (f4 x)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmemC : (∑ x : ι, MvPolynomial.C (g x) * f4 x) ∈ C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact Submodule.Quotient.mk_smul C (g x) (f4 x)
      let c : Fin m → Polynomial BaseField :=
        fun j => ∑ k : Fin (2 * N + 1), Polynomial.monomial (k : ℕ) (g (j, k))
      have hsum_eq : ∑ j : Fin m, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X v) (c j) * b j =
          ∑ x : ι, MvPolynomial.C (g x) * f4 x := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c]
        rw [← Polynomial.coe_eval₂RingHom, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_assoc]
      have hc0 := hli c (hsum_eq.symm ▸ hmemC)
      intro ⟨j, k⟩
      have hck := congrArg (fun q : Polynomial BaseField => q.coeff (k : ℕ)) (hc0 j)
      rw [Polynomial.coeff_zero] at hck
      dsimp only [c] at hck
      rw [← Polynomial.lcoeff_apply, map_sum] at hck
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hck
      rw [Finset.sum_eq_single k (fun l _ hlk => ite_eq_right (fun h => hlk (Fin.ext h)))
        (fun h => (h (Finset.mem_univ k)).elim), ite_eq_left rfl] at hck
      exact hck

    have hli5 : LinearIndependent GeoField (fun x : ι => Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x))) := by


      let ιBG := algebraMap BaseField GeoField
      let coord (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField) : Poly4 :=
        ∑ u ∈ q.support, MvPolynomial.monomial u (φ (q.coeff u))
      have hcoord_coeff : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q : MvPolynomial (Fin 4) GeoField)
          (u : Fin 4 →₀ ℕ), (coord φ q).coeff u = φ (q.coeff u) := by
        intro φ q u
        dsimp only [coord]
        rw [MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq']
        by_cases hu : u ∈ q.support
        · rw [ite_eq_left hu]
        · rw [ite_eq_right hu, MvPolynomial.notMem_support_iff.mp hu, map_zero]
      have hcoord_add : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (q1 q2 : MvPolynomial (Fin 4) GeoField),
          coord φ (q1 + q2) = coord φ q1 + coord φ q2 := by
        intro φ q1 q2; ext u
        simp [hcoord_coeff]
      have hcoord_zero : ∀ (φ : GeoField →ₗ[BaseField] BaseField), coord φ 0 = 0 := by
        intro φ; ext u; rw [hcoord_coeff]; simp
      have hcoord_mul_map : ∀ (φ : GeoField →ₗ[BaseField] BaseField)
          (q : MvPolynomial (Fin 4) GeoField) (a : Poly4),
          coord φ (q * MvPolynomial.map ιBG a) = coord φ q * a := by
        intro φ q a; ext u
        rw [hcoord_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
        refine Finset.sum_congr rfl fun xy _ => ?_
        rw [MvPolynomial.coeff_map, mul_comm (q.coeff xy.1), ← Algebra.smul_def, map_smul,
          smul_eq_mul, mul_comm, hcoord_coeff]
      have hcoord_monomial_mul : ∀ (φ : GeoField →ₗ[BaseField] BaseField) (k : Fin 4 →₀ ℕ) (c : GeoField)
          (a : MvPolynomial (Fin 4) GeoField),
          coord φ (MvPolynomial.monomial k c * a) =
            MvPolynomial.monomial k (1 : BaseField) * coord (φ.comp (LinearMap.mulLeft BaseField c)) a := by
        intro φ k c a; ext u
        rw [hcoord_coeff, MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul', one_mul]
        by_cases hku : k ≤ u
        · rw [ite_eq_left hku, ite_eq_left hku, hcoord_coeff]; rfl
        · rw [ite_eq_right hku, ite_eq_right hku, map_zero]
      let coordHom (φ : GeoField →ₗ[BaseField] BaseField) : MvPolynomial (Fin 4) GeoField →+ Poly4 :=
        { toFun := coord φ
          map_zero' := hcoord_zero φ
          map_add' := hcoord_add φ }
      have hcoord_mem : ∀ q : MvPolynomial (Fin 4) GeoField,
          q ∈ C.map (MvPolynomial.map ιBG) → ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ C := by
        let J : Ideal (MvPolynomial (Fin 4) GeoField) :=
          { carrier := {q | ∀ φ : GeoField →ₗ[BaseField] BaseField, coord φ q ∈ C}
            zero_mem' := fun φ => by rw [hcoord_zero]; exact Ideal.zero_mem C
            add_mem' := fun hx hy φ => by rw [hcoord_add]; exact Ideal.add_mem C (hx φ) (hy φ)
            smul_mem' := fun r a ha φ => by
              change coordHom φ (r * a) ∈ C
              have hmul : r * a = ∑ k ∈ r.support, MvPolynomial.monomial k (r.coeff k) * a := by
                rw [← Finset.sum_mul, r.support_sum_monomial_coeff]
              rw [hmul, map_sum]
              refine Ideal.sum_mem C fun k _ => ?_
              change coord φ (MvPolynomial.monomial k (r.coeff k) * a) ∈ C
              rw [hcoord_monomial_mul]
              exact Ideal.mul_mem_left C _ (ha _) }
        have hle : C.map (MvPolynomial.map ιBG) ≤ J := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha φ
          change coord φ (MvPolynomial.map ιBG a) ∈ C
          have h1 : MvPolynomial.map ιBG a = 1 * MvPolynomial.map ιBG a := (one_mul _).symm
          rw [h1, hcoord_mul_map]
          exact Ideal.mul_mem_left C _ ha
        exact fun q hq => hle hq
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmem5 : (∑ x : ι, MvPolynomial.C (g x) * toGeo5 (f4 x)) ∈ ext5 C := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact Submodule.Quotient.mk_smul (ext5 C) (g x) (toGeo5 (f4 x))
      have hmem4 : (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ C.map (MvPolynomial.map ιBG) := by
        have hp := (mem_ext5_iff C _).mp hmem5
        rw [map_sum] at hp
        convert hp using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_mul proj54, proj54_toGeo5]
        congr 1
        symm
        change proj54 (algebraMap GeoField K1_13_6_2.GeoJets5 (g x)) =
          algebraMap GeoField (MvPolynomial (Fin 4) GeoField) (g x)
        exact AlgHom.commutes proj54 (g x)
      let bG := Module.Basis.ofVectorSpace BaseField GeoField
      intro y
      apply bG.repr.injective
      ext α
      rw [map_zero, Finsupp.zero_apply]
      let φ : GeoField →ₗ[BaseField] BaseField := (Finsupp.lapply α).comp bG.repr.toLinearMap
      have hC_φ : (∑ x : ι, MvPolynomial.C (φ (g x)) * f4 x) ∈ C := by
        have h1 : coordHom φ (∑ x : ι, MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x)) ∈ C :=
          hcoord_mem _ hmem4 φ
        rw [map_sum] at h1
        convert h1 using 1
        refine Finset.sum_congr rfl fun x _ => ?_
        change MvPolynomial.C (φ (g x)) * f4 x = coord φ (MvPolynomial.C (g x) * MvPolynomial.map ιBG (f4 x))
        rw [hcoord_mul_map]
        congr 1
        ext u
        rw [hcoord_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
        by_cases hu : 0 = u
        · rw [ite_eq_left hu, ite_eq_left hu]
        · rw [ite_eq_right hu, ite_eq_right hu, map_zero]
      have hq0 : ∑ x : ι, (φ (g x)) • Ideal.Quotient.mk C (f4 x) = 0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hC_φ
        rw [← hC_φ, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← MvPolynomial.smul_eq_C_mul]
        exact (Submodule.Quotient.mk_smul C (φ (g x)) (f4 x)).symm
      exact Fintype.linearIndependent_iff.mp hli4 (fun x => φ (g x)) hq0 y

    let W := (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)).map
      (Ideal.Quotient.mkₐ GeoField (ext5 C)).toLinearMap
    have hfinW : Module.Finite GeoField W := by
      have : Module.Finite GeoField (MvPolynomial.restrictSupport GeoField (Low48BentCycle.diagonalExponents B t)) :=
        Module.Finite.of_basis (MvPolynomial.basisRestrictSupport GeoField _)
      exact Module.Finite.map _ _
    let vec : ι → W := fun x =>
      ⟨Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x)), ⟨toGeo5 (f4 x), hsupp x, rfl⟩⟩
    have hliW : LinearIndependent GeoField vec := by
      have hcomp : (W.subtype ∘ vec) = fun x : ι => Ideal.Quotient.mk (ext5 C) (toGeo5 (f4 x)) := rfl
      exact LinearIndependent.of_comp W.subtype (hcomp.symm ▸ hli5)
    have hcard_le := hliW.fintype_card_le_finrank
    simpa [ι, Fintype.card_prod, Fintype.card_fin] using hcard_le

  rw [hcur_eq]
  by_contra hlt
  push Not at hlt
  let Kconst : ℚ := p.coeff 0 + ∑ i ∈ (Finset.univ.erase (0 : Fin 5)), p.coeff (Finsupp.single i 1) * (N1 : ℚ)
  have hδ : 0 < (m : ℚ) - p.coeff (Finsupp.single 0 1) / 2 := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (N0 : ℚ) 1) (|Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) + 1))
  have hN_ge : max N0 1 ≤ N := by
    have h1 : (max (N0 : ℚ) 1) < (N : ℚ) := (le_max_left _ _).trans_lt hN
    have hN0 : N0 < N := by exact_mod_cast (le_max_left _ _).trans_lt h1
    have h1' : 1 < N := by exact_mod_cast (le_max_right _ _).trans_lt h1
    omega
  have hN_big : |Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) < (N : ℚ) := by
    have h2 : |Kconst| / (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) + 1 < (N : ℚ) :=
      (le_max_right _ _).trans_lt hN
    linarith
  have hmul : |Kconst| < (N : ℚ) * (2 * ((m : ℚ) - p.coeff (Finsupp.single 0 1) / 2)) :=
    (div_lt_iff₀ (by linarith)).mp hN_big
  have hb := hbound N hN_ge
  have hK_le : Kconst ≤ |Kconst| := le_abs_self Kconst
  have hb' : (m : ℚ) * (2 * (N : ℚ) + 1) ≤ p.coeff (Finsupp.single 0 1) * (N : ℚ) + Kconst := by
    have : ((m * (2 * N + 1) : ℕ) : ℚ) = (m : ℚ) * (2 * (N : ℚ) + 1) := by push_cast; ring
    rw [← this]
    linarith [hb]
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  nlinarith
end
end Koala7000.StaticDiff
end
