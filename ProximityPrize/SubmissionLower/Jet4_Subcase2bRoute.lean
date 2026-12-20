import ProximityPrize.SubmissionLower.Jet4_Subcase2bCore
import ProximityPrize.SubmissionLower.Jet4_Bezout5D
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.KrullDimension.LocalRing
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.Smooth.Field
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.LinearCombination

/-! Native orders and geometric transfer at height two. Extracts from
Jet4_Subcase2bGeom and Jet4_Subcase2bRoute at 26c6d07. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
namespace Koala6978.Jet4.Subcase2b

noncomputable section
open Polynomial MvPolynomial Finset
open K1_13 (Geom Row)
open K1_13_6 (GenericField GeoField GeoJets)
open Koala6978.Jet4.Subcase2bCore (MemSymbolicPower)
open Koala6978.Jet4.AlgGeo (exists_generators_maximalIdeal_of_height_le)
open scoped BigOperators

/-! ## Section 1: `GenJets = MvPolynomial (Fin 4) GenericField` & `orderAtPrimeGen` -/

section OrderAtPrimeGen

/-- Four-variable jet polynomial ring over `GenericField = FractionRing (Polynomial Geom)`. -/
abbrev GenJets : Type := MvPolynomial (Fin 4) GenericField

/-- Canonical map `Row 4 →+* GenJets`. -/
def toGen : Row 4 →+* GenJets :=
  MvPolynomial.map (algebraMap (Polynomial Geom) GenericField)

/-- Canonical base-change map `GenJets →+* GeoJets`. -/
def genToGeo : GenJets →+* GeoJets :=
  MvPolynomial.map (algebraMap GenericField GeoField)

theorem toGen_injective : Function.Injective toGen :=
  MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)
section PolyField

variable {kF : Type*} [Field kF]

/-- Krull intersection in `Localization.AtPrime P` for any prime `P` of `MvPolynomial (Fin 4) kF`. -/
private theorem exists_not_mem_maxPow_mv
    (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF} (hf : f ≠ 0) :
    ∃ n : ℕ, algebraMap (MvPolynomial (Fin 4) kF) (Localization.AtPrime P) f ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ (n + 1) := by
  by_contra hno; push_neg at hno
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing
    (IsLocalRing.maximalIdeal (Localization.AtPrime P)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have hmem : algebraMap (MvPolynomial (Fin 4) kF) (Localization.AtPrime P) f ∈
      ⨅ n : ℕ, (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ n := by
    rw [Ideal.mem_iInf]; intro n
    cases n with
    | zero => simp [Ideal.one_eq_top]
    | succ m => exact hno m
  rw [hbot, Ideal.mem_bot] at hmem
  exact hf (IsLocalization.injective (Localization.AtPrime P)
    (fun s hs => mem_nonZeroDivisors_of_ne_zero fun h0 => (Ideal.mem_primeCompl_iff.mp hs) (h0 ▸ P.zero_mem))
    (hmem.trans (map_zero _).symm))

/-- `m`-adic order of `f ∈ MvPolynomial (Fin 4) kF` at a prime `P : Ideal (MvPolynomial (Fin 4) kF)`. -/
def orderAtPrimeMV (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] (f : MvPolynomial (Fin 4) kF) : ℕ := by
  classical
  exact if hf : f = 0 then 0 else Nat.find (exists_not_mem_maxPow_mv P hf)

theorem mem_maxPow_orderAtPrimeMV (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF} (hf : f ≠ 0) :
    algebraMap (MvPolynomial (Fin 4) kF) (Localization.AtPrime P) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ (orderAtPrimeMV P f) := by
  classical
  unfold orderAtPrimeMV; rw [dif_neg hf]
  cases hv : Nat.find (exists_not_mem_maxPow_mv P hf) with
  | zero => simp [Ideal.one_eq_top]
  | succ m =>
    have hlt : m < Nat.find (exists_not_mem_maxPow_mv P hf) := by omega
    have hnot := Nat.find_min (exists_not_mem_maxPow_mv P hf) hlt
    push_neg at hnot; exact hnot

theorem not_mem_maxPow_orderAtPrimeMV_succ (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF} (hf : f ≠ 0) :
    algebraMap (MvPolynomial (Fin 4) kF) (Localization.AtPrime P) f ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ (orderAtPrimeMV P f + 1) := by
  classical
  unfold orderAtPrimeMV; rw [dif_neg hf]
  exact Nat.find_spec (exists_not_mem_maxPow_mv P hf)

theorem le_orderAtPrimeMV_of_mem_maxPow (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF} (hf : f ≠ 0)
    {v : ℕ} (hmem : algebraMap (MvPolynomial (Fin 4) kF) (Localization.AtPrime P) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ v) :
    v ≤ orderAtPrimeMV P f := by
  by_contra hlt
  exact not_mem_maxPow_orderAtPrimeMV_succ P hf (Ideal.pow_le_pow_right (by omega) hmem)

theorem orderAtPrimeMV_zero_of_not_mem (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF} (hf : f ∉ P) :
    orderAtPrimeMV P f = 0 := by
  by_cases hf0 : f = 0
  · subst hf0; simp [orderAtPrimeMV]
  by_contra hne
  have h1 : 1 ≤ orderAtPrimeMV P f := Nat.pos_of_ne_zero hne
  have hm := Ideal.pow_le_pow_right h1 (mem_maxPow_orderAtPrimeMV P hf0)
  rw [pow_one] at hm
  exact hf ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f).mp hm)

theorem orderAtPrimeMV_pos_of_mem (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] {f : MvPolynomial (Fin 4) kF}
    (hfP : f ∈ P) (hf0 : f ≠ 0) : 1 ≤ orderAtPrimeMV P f := by
  apply le_orderAtPrimeMV_of_mem_maxPow P hf0
  rw [pow_one]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P f).mpr hfP
theorem orderAtPrimeMV_ge_of_mem_symPow (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] (r : ℕ) (f : MvPolynomial (Fin 4) kF)
    (hf0 : f ≠ 0) (hm : @MemSymbolicPower 4 kF _ P ‹P.IsPrime› r f) :
    r ≤ orderAtPrimeMV P f :=
  le_orderAtPrimeMV_of_mem_maxPow P hf0 hm


private theorem span_two_pow_decomp_gen {R : Type*} [CommRing R] (x y : R) :
    ∀ d : ℕ, ∀ z ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1),
      ∃ u ∈ (Ideal.span ({x, y} : Set R)) ^ d, ∃ r : R, z = x * u + r * y ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro z hz; rw [pow_one, Ideal.mem_span_pair] at hz
    obtain ⟨a, b, rfl⟩ := hz; exact ⟨a, by simp, b, by ring⟩
  | succ d ih =>
    intro z hz; rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro w hw t ht
      rw [Ideal.mem_span_pair] at ht; obtain ⟨a, b, rfl⟩ := ht
      obtain ⟨u, hu, r, rfl⟩ := ih w hw
      refine ⟨(a * x + b * y) * u + a * r * y ^ (d + 1), ?_, b * r, by ring⟩
      apply Ideal.add_mem
      · rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩) hu
      · exact Ideal.mul_mem_left _ (a * r) (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1))
    · rintro _ _ ⟨u1, hu1, r1, rfl⟩ ⟨u2, hu2, r2, rfl⟩
      exact ⟨u1 + u2, Ideal.add_mem _ hu1 hu2, r1 + r2, by ring⟩

private theorem reg_seq_homog_vanish_gen {R : Type*} [CommRing R] [IsDomain R]
    {x y : R} (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a) :
    ∀ (d : ℕ) (c : Fin (d + 1) → R),
      (∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val) ∈
        (Ideal.span ({x, y} : Set R)) ^ (d + 1) →
      ∀ i : Fin (d + 1), c i ∈ Ideal.span ({x, y} : Set R) := by
  have hreg_pow : ∀ (k : ℕ) (a : R), x ∣ y ^ k * a → x ∣ a := by
    intro k; induction k with
    | zero => intro a h; simpa using h
    | succ k ih => intro a h; apply ih; apply hreg; rwa [pow_succ', mul_assoc] at h
  intro d; induction d with
  | zero => intro c hc i; rw [Fin.eq_zero i]; simpa [pow_one] using hc
  | succ d ih =>
    intro c hc
    obtain ⟨u, hu, r, hdecomp⟩ := span_two_pow_decomp_gen x y (d + 1) _ hc
    rw [Fin.sum_univ_castSucc] at hdecomp
    simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_castSucc] at hdecomp
    let w : R := ∑ i : Fin (d + 1), c i.castSucc * x ^ (d - i.val) * y ^ i.val
    have hw : ∑ i : Fin (d + 1), c i.castSucc * x ^ (d + 1 - i.val) * y ^ i.val = x * w := by
      dsimp only [w]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      rw [show d + 1 - i.val = (d - i.val) + 1 by omega, pow_succ]; ring
    have hdvd_last : x ∣ y ^ (d + 1) * (c (Fin.last (d + 1)) - r * y) := by
      refine ⟨u - w, ?_⟩
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      rw [pow_succ y (d + 1)] at h1; linear_combination h1
    obtain ⟨p, hp⟩ := hreg_pow (d + 1) _ hdvd_last
    have hclast_eq : c (Fin.last (d + 1)) = x * p + r * y := by linear_combination hp
    have hclast_mem : c (Fin.last (d + 1)) ∈ Ideal.span ({x, y} : Set R) :=
      hclast_eq ▸ Ideal.mem_span_pair.mpr ⟨p, r, by ring⟩
    have hw_eq : w = u - p * y ^ (d + 1) := by
      apply mul_left_cancel₀ hx
      have h1 : x * w + c (Fin.last (d + 1)) * y ^ (d + 1) = x * u + r * y ^ (d + 2) := hw ▸ hdecomp
      rw [hclast_eq, pow_succ y (d + 1)] at h1; linear_combination h1
    have hw_mem : w ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1) :=
      hw_eq ▸ Ideal.sub_mem _ hu (Ideal.mul_mem_left _ p (Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) (d + 1)))
    have hih := ih (fun i => c i.castSucc) hw_mem
    intro i; exact Fin.lastCases hclast_mem (fun j => hih j) i

private theorem mem_span_two_pow_iff_gen {R : Type*} [CommRing R] (x y : R) :
    ∀ (d : ℕ) (z : R), z ∈ (Ideal.span ({x, y} : Set R)) ^ d ↔
      ∃ c : Fin (d + 1) → R, z = ∑ i : Fin (d + 1), c i * x ^ (d - i.val) * y ^ i.val := by
  intro d; induction d with
  | zero =>
    intro z; simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top, true_iff]
    exact ⟨fun _ => z, by simp⟩
  | succ d ih =>
    intro z; constructor
    · intro hz
      obtain ⟨u, hu, r, rfl⟩ := span_two_pow_decomp_gen x y d z hz
      obtain ⟨c, rfl⟩ := (ih u).mp hu
      refine ⟨Fin.lastCases r c, ?_⟩
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last, Nat.sub_self, pow_zero,
        mul_one, Fin.val_castSucc]
      rw [Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      rw [show d + 1 - i.val = (d - i.val) + 1 by omega, pow_succ]; ring
    · rintro ⟨c, rfl⟩
      refine Ideal.sum_mem _ fun i _ => ?_
      have hi : i.val ≤ d + 1 := Nat.lt_succ_iff.mp i.isLt
      have hx : x ^ (d + 1 - i.val) ∈ (Ideal.span ({x, y} : Set R)) ^ (d + 1 - i.val) :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inl rfl)) _
      have hy : y ^ i.val ∈ (Ideal.span ({x, y} : Set R)) ^ i.val :=
        Ideal.pow_mem_pow (Ideal.subset_span (Or.inr rfl)) _
      have hmul := Ideal.mul_mem_mul hx hy
      rw [← pow_add, show d + 1 - i.val + i.val = d + 1 by omega] at hmul
      rw [mul_assoc]; exact Ideal.mul_mem_left _ (c i) hmul

private theorem reg_seq_2d_order_mul_gen {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {x y : R} (hm : Ideal.span ({x, y} : Set R) = IsLocalRing.maximalIdeal R)
    (hx : x ≠ 0) (hreg : ∀ a : R, x ∣ y * a → x ∣ a)
    {a b : R} {p q : ℕ}
    (ha : a ∈ (IsLocalRing.maximalIdeal R) ^ p) (ha' : a ∉ (IsLocalRing.maximalIdeal R) ^ (p + 1))
    (hb : b ∈ (IsLocalRing.maximalIdeal R) ^ q) (hb' : b ∉ (IsLocalRing.maximalIdeal R) ^ (q + 1)) :
    a * b ∉ (IsLocalRing.maximalIdeal R) ^ (p + q + 1) := by
  classical
  let m := IsLocalRing.maximalIdeal R
  rw [← hm] at ha ha' hb hb' ⊢
  obtain ⟨ca, rfl⟩ := (mem_span_two_pow_iff_gen x y p a).mp ha
  obtain ⟨cb, rfl⟩ := (mem_span_two_pow_iff_gen x y q b).mp hb
  let κ := IsLocalRing.ResidueField R
  let π : R →+* κ := IsLocalRing.residue R
  have hkerπ : ∀ r : R, π r = 0 ↔ r ∈ m := fun r => by
    rw [← RingHom.mem_ker, IsLocalRing.ker_residue]
  let Pa : Polynomial κ := ∑ i : Fin (p + 1), Polynomial.monomial i.val (π (ca i))
  let Pb : Polynomial κ := ∑ j : Fin (q + 1), Polynomial.monomial j.val (π (cb j))
  have hPa_ne : Pa ≠ 0 := by
    intro h0; apply ha'
    have hall : ∀ i : Fin (p + 1), ca i ∈ Ideal.span ({x, y} : Set R) := fun i => by
      have hc := congrArg (fun U : Polynomial κ => U.coeff i.val) h0
      simp only [Pa, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simp only [Finsupp.single_eq_same] at hc; rw [hm]; exact (hkerπ _).mp hc
      · intro j _ hji; exact Finsupp.single_eq_of_ne (fun h => hji (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ i)).elim
    refine Ideal.sum_mem _ fun i _ => ?_
    have hi : i.val ≤ p := Nat.lt_succ_iff.mp i.isLt
    have h1 := Ideal.mul_mem_mul (hall i) (Ideal.pow_mem_pow (Ideal.subset_span (s := ({x, y} : Set R)) (Or.inl rfl)) (p - i.val))
    have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow (Ideal.subset_span (s := ({x, y} : Set R)) (Or.inr rfl)) i.val)
    rw [← pow_succ', ← pow_add, show p - i.val + 1 + i.val = p + 1 by omega] at h2
    exact h2
  have hPb_ne : Pb ≠ 0 := by
    intro h0; apply hb'
    have hall : ∀ j : Fin (q + 1), cb j ∈ Ideal.span ({x, y} : Set R) := fun j => by
      have hc := congrArg (fun U : Polynomial κ => U.coeff j.val) h0
      simp only [Pb, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single j] at hc
      · simp only [Finsupp.single_eq_same] at hc; rw [hm]; exact (hkerπ _).mp hc
      · intro i _ hij; exact Finsupp.single_eq_of_ne (fun h => hij (Fin.ext h.symm))
      · intro h; exact (h (Finset.mem_univ j)).elim
    refine Ideal.sum_mem _ fun j _ => ?_
    have hj : j.val ≤ q := Nat.lt_succ_iff.mp j.isLt
    have h1 := Ideal.mul_mem_mul (hall j) (Ideal.pow_mem_pow (Ideal.subset_span (s := ({x, y} : Set R)) (Or.inl rfl)) (q - j.val))
    have h2 := Ideal.mul_mem_mul h1 (Ideal.pow_mem_pow (Ideal.subset_span (s := ({x, y} : Set R)) (Or.inr rfl)) j.val)
    rw [← pow_succ', ← pow_add, show q - j.val + 1 + j.val = q + 1 by omega] at h2
    exact h2
  intro hprod
  let cc (k : Fin (p + q + 1)) : R :=
    ∑ ij ∈ (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))).filter (fun ij => ij.1.val + ij.2.val = k.val),
      ca ij.1 * cb ij.2
  have hprod_eq : (∑ i : Fin (p + 1), ca i * x ^ (p - i.val) * y ^ i.val) *
      (∑ j : Fin (q + 1), cb j * x ^ (q - j.val) * y ^ j.val) =
      ∑ k : Fin (p + q + 1), cc k * x ^ (p + q - k.val) * y ^ k.val := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    have hpart : (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))) =
        Finset.biUnion (Finset.univ : Finset (Fin (p + q + 1)))
          (fun k => (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))).filter (fun ij => ij.1.val + ij.2.val = k.val)) := by
      ext ij; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨⟨ij.1.val + ij.2.val, by omega⟩, rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [cc]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hk : ij.1.val + ij.2.val = k.val := (Finset.mem_filter.mp hij).2
      have h1 : p - ij.1.val + (q - ij.2.val) = p + q - k.val := by omega
      calc ca ij.1 * x ^ (p - ij.1.val) * y ^ ij.1.val * (cb ij.2 * x ^ (q - ij.2.val) * y ^ ij.2.val)
          = ca ij.1 * cb ij.2 * (x ^ (p - ij.1.val) * x ^ (q - ij.2.val)) * (y ^ ij.1.val * y ^ ij.2.val) := by ring
        _ = ca ij.1 * cb ij.2 * x ^ (p + q - k.val) * y ^ k.val := by rw [← pow_add, ← pow_add, h1, hk]
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ij h1 h2
      have hk1 := (Finset.mem_filter.mp h1).2; have hk2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (hk1.symm.trans hk2))
  rw [hprod_eq] at hprod
  have hcc_mem := reg_seq_homog_vanish_gen hx hreg (p + q) cc hprod
  have hPaPb0 : Pa * Pb = 0 := by
    have hmul : Pa * Pb = ∑ k : Fin (p + q + 1), Polynomial.monomial k.val (π (cc k)) := by
      dsimp only [Pa, Pb]; rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
      have hpart : (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))) =
          Finset.biUnion (Finset.univ : Finset (Fin (p + q + 1)))
            (fun k => (Finset.univ : Finset (Fin (p + 1) × Fin (q + 1))).filter (fun ij => ij.1.val + ij.2.val = k.val)) := by
        ext ij; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨⟨ij.1.val + ij.2.val, by omega⟩, rfl⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [cc]; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun ij hij => ?_
        have hk : ij.1.val + ij.2.val = k.val := (Finset.mem_filter.mp hij).2
        rw [map_mul, Polynomial.monomial_mul_monomial, hk]
      · intro k1 _ k2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ij h1 h2
        exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [hmul]
    exact Finset.sum_eq_zero fun k _ => by
      have hck : cc k ∈ m := show cc k ∈ IsLocalRing.maximalIdeal R from hm ▸ hcc_mem k
      rw [(hkerπ _).mpr hck, Polynomial.monomial_zero_right]
  exact mul_ne_zero hPa_ne hPb_ne hPaPb0

/-- The maximal ideal of `Localization.AtPrime P` for a height-2 prime `P` of `MvPolynomial (Fin 4) kF` is not principal. -/
private theorem maximalIdeal_not_principal_of_height_two (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime]
    (hPht : P.height = 2) (p : Localization.AtPrime P) :
    IsLocalRing.maximalIdeal (Localization.AtPrime P) ≠ Ideal.span {p} := by
  classical
  let R := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal R
  intro hmp
  change m = Ideal.span {p} at hmp
  obtain ⟨c, hclast, hclen⟩ := Ideal.exists_ltSeries_length_eq_height P
  rw [hPht] at hclen
  have hcl2 : c.length = 2 := by exact_mod_cast hclen
  let Q0 := (c ⟨1, by omega⟩).asIdeal
  have hQ0_prime : Q0.IsPrime := (c ⟨1, by omega⟩).isPrime
  have hbot_lt_Q0 : (⊥ : Ideal (MvPolynomial (Fin 4) kF)) < Q0 :=
    lt_of_le_of_lt bot_le (c.step ⟨0, by omega⟩)
  have hQ0_lt_P : Q0 < P := by
    have h12 : Q0 < (c ⟨2, by omega⟩).asIdeal := c.step ⟨1, by omega⟩
    have hlast2 : (c ⟨2, by omega⟩).asIdeal = P := by
      have hidx : (⟨2, by omega⟩ : Fin (c.length + 1)) = Fin.last c.length := Fin.ext (by simp [hcl2])
      rw [hidx]; exact congrArg PrimeSpectrum.asIdeal hclast
    exact hlast2 ▸ h12
  let Q := Q0.map (algebraMap (MvPolynomial (Fin 4) kF) R)
  have hQ_disj : Disjoint (P.primeCompl : Set (MvPolynomial (Fin 4) kF)) (Q0 : Set (MvPolynomial (Fin 4) kF)) :=
    Set.disjoint_left.mpr fun s hs hsQ => hs (hQ0_lt_P.le hsQ)
  have hQ_prime : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R Q0 hQ0_prime hQ_disj
  have hQ_lt_m : Q < m := by
    refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hQ_prime.ne_top) fun heq => hQ0_lt_P.ne ?_
    have hcom : Q.comap (algebraMap (MvPolynomial (Fin 4) kF) R) = Q0 := by
      apply le_antisymm
      · intro u hu
        rw [Ideal.mem_comap] at hu
        obtain ⟨⟨⟨w, hwQ0⟩, s⟩, hs⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl R).mp hu
        have hmem : s.1 * u ∈ Q0 := by
          have hmul : algebraMap (MvPolynomial (Fin 4) kF) R (s.1 * u) = algebraMap (MvPolynomial (Fin 4) kF) R w := by
            rw [map_mul]; exact (mul_comm _ _).trans hs
          have hinj := IsLocalization.injective R (fun t ht => mem_nonZeroDivisors_of_ne_zero fun ht0 =>
            (Ideal.mem_primeCompl_iff.mp ht) (ht0 ▸ P.zero_mem))
          exact (hinj hmul) ▸ hwQ0
        exact (hQ0_prime.mem_or_mem hmem).resolve_left fun hsQ0 => s.2 (hQ0_lt_P.le hsQ0)
      · exact Ideal.le_comap_map
    rw [← hcom, heq]
    apply le_antisymm
    · intro u hu; by_contra hnot
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem m hu (IsLocalization.map_units R (⟨u, hnot⟩ : P.primeCompl)))
    · intro u hu
      rw [Ideal.mem_comap, show m = P.map (algebraMap (MvPolynomial (Fin 4) kF) R) from (Localization.AtPrime.map_eq_maximalIdeal (I := P)).symm]
      exact Ideal.mem_map_of_mem _ hu
  have hQ_ne_bot : Q ≠ ⊥ := by
    obtain ⟨u, huQ, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot_lt_Q0.ne'
    intro hbot
    have h0 : algebraMap (MvPolynomial (Fin 4) kF) R u = 0 := Ideal.mem_bot.mp (hbot ▸ Ideal.mem_map_of_mem _ huQ)
    exact hu0 (IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
      (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ P.zero_mem)) (h0.trans (map_zero _).symm))
  have hp_not_Q : p ∉ Q := fun hpQ => hQ_lt_m.not_ge (hmp ▸ (Ideal.span_singleton_le_iff_mem Q).mpr hpQ)
  have hQ_le_pow : ∀ n : ℕ, Q ≤ m ^ n := by
    intro n; induction n with
    | zero => simp [Ideal.one_eq_top]
    | succ n ih =>
      intro z hz
      have hzm : z ∈ Ideal.span {p} := hmp ▸ hQ_lt_m.le hz
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hzm
      have hwQ : w ∈ Q := (hQ_prime.mem_or_mem hz).resolve_left hp_not_Q
      rw [pow_succ']
      exact Ideal.mul_mem_mul (hmp ▸ Ideal.mem_span_singleton_self p) (ih hwQ)
  have hQ_bot : Q ≤ ⊥ := by
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top]
    exact le_iInf hQ_le_pow
  exact hQ_ne_bot (le_bot_iff.mp hQ_bot)

/-- Every height-2 prime `P` of `MvPolynomial (Fin 4) kF` has a 2-element regular sequence generating `m_P`. -/
theorem local_ring_2d_reg_gen_MV (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] (hPht : P.height = 2) :
    ∃ (x y : Localization.AtPrime P),
      Ideal.span ({x, y} : Set (Localization.AtPrime P)) = IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
      x ≠ 0 ∧ ∀ a : Localization.AtPrime P, x ∣ y * a → x ∣ a := by
  classical
  let R := Localization.AtPrime P
  let m := IsLocalRing.maximalIdeal R
  obtain ⟨d, hd, g, hg⟩ := exists_generators_maximalIdeal_of_height_le P (h := 2) (by rw [hPht]; exact le_rfl)
  change Ideal.span (Set.range g) = m at hg
  have hm_not_princ : ∀ u : R, m ≠ Ideal.span {u} := maximalIdeal_not_principal_of_height_two P hPht
  have hd_eq2 : d = 2 := by
    by_contra hne
    have hlt2 : d < 2 := by omega
    cases d with
    | zero =>
      have : m = Ideal.span {(0 : R)} := by
        rw [← hg]; simp [Set.range_eq_empty_iff.mpr inferInstance]
      exact hm_not_princ 0 this
    | succ k =>
      have hk0 : k = 0 := by omega
      subst hk0
      have hrange : Set.range g = {g 0} := by
        ext z; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun h => ⟨0, h.symm⟩⟩
      exact hm_not_princ (g 0) (by rw [← hg, hrange])
  subst hd_eq2
  let x := g 0; let y := g 1
  have hspan : Ideal.span ({x, y} : Set R) = m := by
    rw [← hg]; congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨by rintro (rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩,
      by rintro ⟨i, rfl⟩; fin_cases i; exact Or.inl rfl; exact Or.inr rfl⟩
  have hxne : x ≠ 0 := by
    intro hx0; apply hm_not_princ y
    rw [← hspan, hx0]
    exact le_antisymm (Ideal.span_le.mpr (by rintro z (rfl | rfl); exact Ideal.zero_mem _; exact Ideal.subset_span rfl))
      (Ideal.span_mono (fun _ hz => Or.inr hz))
  refine ⟨x, y, hspan, hxne, ?_⟩
  intro a ⟨b, hab⟩
  obtain ⟨⟨x₀, sx⟩, hx_eq⟩ := IsLocalization.mk'_surjective P.primeCompl x
  obtain ⟨⟨y₀, sy⟩, hy_eq⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨⟨a₀, sa⟩, ha_eq⟩ := IsLocalization.mk'_surjective P.primeCompl a
  obtain ⟨⟨b₀, sb⟩, hb_eq⟩ := IsLocalization.mk'_surjective P.primeCompl b
  dsimp only at hx_eq hy_eq ha_eq hb_eq
  rw [← hx_eq, ← hy_eq, ← ha_eq, ← hb_eq] at hab
  rw [← hx_eq, ← ha_eq]
  rw [← hx_eq] at hxne
  rw [← hx_eq, ← hy_eq] at hspan
  have hφ_inj : Function.Injective (algebraMap (MvPolynomial (Fin 4) kF) R) :=
    IsLocalization.injective R (fun s hs => mem_nonZeroDivisors_of_ne_zero fun hs0 =>
      (Ideal.mem_primeCompl_iff.mp hs) (hs0 ▸ P.zero_mem))
  have hx₀ne : x₀ ≠ 0 := fun h0 => hxne (by rw [h0, IsLocalization.mk'_zero])
  have heqG : y₀ * a₀ * (sx.1 * sb.1) = x₀ * b₀ * (sy.1 * sa.1) := by
    apply hφ_inj
    have hsx := IsLocalization.mk'_spec R x₀ sx
    have hsy := IsLocalization.mk'_spec R y₀ sy
    have hsa := IsLocalization.mk'_spec R a₀ sa
    have hsb := IsLocalization.mk'_spec R b₀ sb
    simp only [map_mul]
    calc algebraMap (MvPolynomial (Fin 4) kF) R y₀ * algebraMap (MvPolynomial (Fin 4) kF) R a₀ * (algebraMap (MvPolynomial (Fin 4) kF) R sx.1 * algebraMap (MvPolynomial (Fin 4) kF) R sb.1)
        = (IsLocalization.mk' R y₀ sy * IsLocalization.mk' R a₀ sa) *
            (algebraMap (MvPolynomial (Fin 4) kF) R sy.1 * algebraMap (MvPolynomial (Fin 4) kF) R sa.1 * algebraMap (MvPolynomial (Fin 4) kF) R sx.1 * algebraMap (MvPolynomial (Fin 4) kF) R sb.1) := by
          rw [← hsy, ← hsa]; ring
      _ = (IsLocalization.mk' R x₀ sx * IsLocalization.mk' R b₀ sb) *
            (algebraMap (MvPolynomial (Fin 4) kF) R sy.1 * algebraMap (MvPolynomial (Fin 4) kF) R sa.1 * algebraMap (MvPolynomial (Fin 4) kF) R sx.1 * algebraMap (MvPolynomial (Fin 4) kF) R sb.1) := by rw [hab]
      _ = algebraMap (MvPolynomial (Fin 4) kF) R x₀ * algebraMap (MvPolynomial (Fin 4) kF) R b₀ * (algebraMap (MvPolynomial (Fin 4) kF) R sy.1 * algebraMap (MvPolynomial (Fin 4) kF) R sa.1) := by
          rw [← hsx, ← hsb]; ring
  have hno_common : ∀ p : MvPolynomial (Fin 4) kF, Prime p → p ∈ P → p ∣ x₀ → ¬ p ∣ y₀ := by
    intro p _ hpP hpx hpy
    have hpxR : algebraMap (MvPolynomial (Fin 4) kF) R p ∣ IsLocalization.mk' R x₀ sx := by
      obtain ⟨q, rfl⟩ := hpx; refine ⟨IsLocalization.mk' R q sx, ?_⟩
      apply (IsLocalization.map_units R sx).mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hpyR : algebraMap (MvPolynomial (Fin 4) kF) R p ∣ IsLocalization.mk' R y₀ sy := by
      obtain ⟨q, rfl⟩ := hpy; refine ⟨IsLocalization.mk' R q sy, ?_⟩
      apply (IsLocalization.map_units R sy).mul_right_cancel
      rw [IsLocalization.mk'_spec, mul_assoc, IsLocalization.mk'_spec, map_mul]
    have hmle : m ≤ Ideal.span {algebraMap (MvPolynomial (Fin 4) kF) R p} := by
      rw [← hspan, Ideal.span_le]; rintro z (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr hpxR
      · exact Ideal.mem_span_singleton.mpr hpyR
    have hpm : algebraMap (MvPolynomial (Fin 4) kF) R p ∈ m :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R P p).mpr hpP
    exact hm_not_princ (algebraMap (MvPolynomial (Fin 4) kF) R p) (le_antisymm hmle ((Ideal.span_singleton_le_iff_mem m).mpr hpm))
  have hfin : algebraMap (MvPolynomial (Fin 4) kF) R x₀ ∣ algebraMap (MvPolynomial (Fin 4) kF) R a₀ := by
    have hgen : ∀ (s : Multiset (MvPolynomial (Fin 4) kF)) (a₁ : MvPolynomial (Fin 4) kF),
        (∀ p ∈ s, Prime p) →
        (∀ p : MvPolynomial (Fin 4) kF, Prime p → p ∈ P → p ∣ s.prod → ¬ p ∣ y₀) →
        s.prod ∣ y₀ * a₁ * (sx.1 * sb.1) → algebraMap (MvPolynomial (Fin 4) kF) R s.prod ∣ algebraMap (MvPolynomial (Fin 4) kF) R a₁ := by
      intro s; induction s using Multiset.induction_on with
      | empty => intro a₁ _ _ _; simp
      | cons p s ih =>
        intro a₁ hprimes hnc hdvd
        rw [Multiset.prod_cons] at hnc hdvd ⊢
        have hp_prime : Prime p := hprimes p (Multiset.mem_cons_self p s)
        have hs_primes : ∀ q ∈ s, Prime q := fun q hq => hprimes q (Multiset.mem_cons_of_mem hq)
        have hs_nc : ∀ q : MvPolynomial (Fin 4) kF, Prime q → q ∈ P → q ∣ s.prod → ¬ q ∣ y₀ :=
          fun q hqp hqP hqw => hnc q hqp hqP (dvd_mul_of_dvd_right hqw p)
        by_cases hpP : p ∈ P
        · have hp_not_y : ¬ p ∣ y₀ := hnc p hp_prime hpP (dvd_mul_right p s.prod)
          have hp_not_s : ¬ p ∣ sx.1 * sb.1 := fun hd =>
            (P.primeCompl.mul_mem sx.2 sb.2) (P.mem_of_dvd hd hpP)
          have hp_dvd_a : p ∣ a₁ := by
            rcases hp_prime.dvd_or_dvd (dvd_trans (dvd_mul_right p s.prod) hdvd) with hya | hsx_b
            · exact (hp_prime.dvd_or_dvd hya).resolve_left hp_not_y
            · exact absurd hsx_b hp_not_s
          obtain ⟨a', rfl⟩ := hp_dvd_a
          have hdvd' : s.prod ∣ y₀ * a' * (sx.1 * sb.1) := by
            obtain ⟨q, hq⟩ := hdvd; refine ⟨q, mul_left_cancel₀ hp_prime.ne_zero ?_⟩; linear_combination hq
          rw [map_mul, map_mul]; exact mul_dvd_mul_left _ (ih a' hs_primes hs_nc hdvd')
        · have hpu : IsUnit (algebraMap (MvPolynomial (Fin 4) kF) R p) := IsLocalization.map_units R (⟨p, hpP⟩ : P.primeCompl)
          rw [map_mul]; exact hpu.mul_left_dvd.mpr (ih a₁ hs_primes hs_nc (dvd_trans (dvd_mul_left s.prod p) hdvd))
    obtain ⟨f, hf_prime, hf_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x₀ hx₀ne
    have hprod_dvd : algebraMap (MvPolynomial (Fin 4) kF) R f.prod ∣ algebraMap (MvPolynomial (Fin 4) kF) R a₀ :=
      hgen f a₀ hf_prime (fun p hp hpP hpf => hno_common p hp hpP (hpf.trans hf_assoc.dvd))
        (hf_assoc.dvd.trans ⟨b₀ * (sy.1 * sa.1), by linear_combination heqG⟩)
    exact (hf_assoc.symm.map (algebraMap (MvPolynomial (Fin 4) kF) R)).dvd.trans hprod_dvd
  obtain ⟨q, hq⟩ := hfin
  obtain ⟨ua, hua⟩ := IsLocalization.map_units R sa
  refine ⟨q * algebraMap (MvPolynomial (Fin 4) kF) R sx.1 * ((ua⁻¹ : Rˣ) : R), ?_⟩
  apply (hua ▸ ua.isUnit).mul_right_cancel
  rw [IsLocalization.mk'_spec, mul_assoc, mul_assoc, ← hua, Units.inv_mul, mul_one]
  have hsx := IsLocalization.mk'_spec R x₀ sx
  calc algebraMap (MvPolynomial (Fin 4) kF) R a₀ = algebraMap (MvPolynomial (Fin 4) kF) R x₀ * q := hq
    _ = (IsLocalization.mk' R x₀ sx * algebraMap (MvPolynomial (Fin 4) kF) R sx.1) * q := by rw [hsx]
    _ = IsLocalization.mk' R x₀ sx * (q * algebraMap (MvPolynomial (Fin 4) kF) R sx.1) := by ring

/-- Additivity of `orderAtPrimeMV` at any height-2 prime `P : Ideal (MvPolynomial (Fin 4) kF)`. -/
theorem orderAtPrimeMV_mul (P : Ideal (MvPolynomial (Fin 4) kF)) [P.IsPrime] (hPht : P.height = 2)
    {f g : MvPolynomial (Fin 4) kF} (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAtPrimeMV P (f * g) = orderAtPrimeMV P f + orderAtPrimeMV P g := by
  obtain ⟨x, y, hm, hx, hreg⟩ := local_ring_2d_reg_gen_MV P hPht
  have hle : orderAtPrimeMV P f + orderAtPrimeMV P g ≤ orderAtPrimeMV P (f * g) := by
    apply le_orderAtPrimeMV_of_mem_maxPow P (mul_ne_zero hf hg)
    rw [map_mul, pow_add]
    exact Ideal.mul_mem_mul (mem_maxPow_orderAtPrimeMV P hf) (mem_maxPow_orderAtPrimeMV P hg)
  have hge : orderAtPrimeMV P (f * g) ≤ orderAtPrimeMV P f + orderAtPrimeMV P g := by
    by_contra hgt
    have hmem := Ideal.pow_le_pow_right (show orderAtPrimeMV P f + orderAtPrimeMV P g + 1 ≤ orderAtPrimeMV P (f * g) by omega)
      (mem_maxPow_orderAtPrimeMV P (mul_ne_zero hf hg))
    rw [map_mul] at hmem
    exact reg_seq_2d_order_mul_gen hm hx hreg
      (mem_maxPow_orderAtPrimeMV P hf) (not_mem_maxPow_orderAtPrimeMV_succ P hf)
      (mem_maxPow_orderAtPrimeMV P hg) (not_mem_maxPow_orderAtPrimeMV_succ P hg) hmem
  omega
end PolyField

/-- `MvPolynomial (Fin 4) kF →+* MvPolynomial (Fin 4) KF` is flat (free module via a `kF`-basis of `KF`), hence
    `(ZP.comap (MvPolynomial.map (algebraMap kF KF))).height ≤ ZP.height` for any prime `ZP` of `MvPolynomial (Fin 4) KF`. -/
theorem height_comap_field_le {kF KF : Type*} [Field kF] [Field KF] [Algebra kF KF] (ZP : Ideal (MvPolynomial (Fin 4) KF)) [ZP.IsPrime] :
    (ZP.comap (MvPolynomial.map (algebraMap kF KF))).height ≤ ZP.height := by
  classical
  letI : Algebra (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF) := RingHom.toAlgebra (MvPolynomial.map (algebraMap kF KF))
  -- Build a `MvPolynomial (Fin 4) kF`-basis of `MvPolynomial (Fin 4) KF` from a `kF`-basis `b` of `KF`!
  let b := Module.Basis.ofVectorSpace kF KF
  let bPoly : Module.Basis (Module.Basis.ofVectorSpaceIndex kF KF) (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF) :=
    Module.Basis.mk
      (v := fun i => MvPolynomial.C (b i))
      (by
        rw [linearIndependent_iff']
        intro s c hc i hi
        ext m
        have hcm := congrArg (fun P : MvPolynomial (Fin 4) KF => P.coeff m) hc
        simp only [Finset.sum_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcm
        have hterm : ∀ j ∈ s, (c j • MvPolynomial.C (b j) : MvPolynomial (Fin 4) KF).coeff m =
            (c j).coeff m • b j := fun j _ => by
          change ((MvPolynomial.map (algebraMap kF KF)) (c j) * MvPolynomial.C (b j)).coeff m = _
          rw [mul_comm, MvPolynomial.coeff_C_mul]
          simp [MvPolynomial.coeff_map, Algebra.smul_def, mul_comm]
        rw [Finset.sum_congr rfl hterm] at hcm
        have hlin := linearIndependent_iff'.mp b.linearIndependent s (fun j => (c j).coeff m) hcm i hi
        exact hlin)
      (by
        intro P htop; clear htop
        induction P using MvPolynomial.induction_on' with
        | monomial m a =>
          have ha : ∑ i ∈ (b.repr a).support, (b.repr a i) • b i = a := by
            have := b.linearCombination_repr a
            rwa [Finsupp.linearCombination_apply, Finsupp.sum] at this
          have hP : MvPolynomial.monomial m a =
              ∑ i ∈ (b.repr a).support, (MvPolynomial.monomial m (b.repr a i)) • MvPolynomial.C (b i) := by
            conv_lhs => rw [← ha]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def]
            change MvPolynomial.monomial m (algebraMap kF KF (b.repr a i) * b i) =
              (MvPolynomial.map (algebraMap kF KF)) (MvPolynomial.monomial m (b.repr a i)) * MvPolynomial.C (b i)
            rw [MvPolynomial.map_monomial, ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, add_zero]
          rw [hP]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        | add p q hp hq => exact Submodule.add_mem _ hp hq)
  haveI : Module.Free (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF) := Module.Free.of_basis bPoly
  haveI : Module.Flat (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF) := Module.Flat.of_free
  have hgd : Algebra.HasGoingDown (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF) := Algebra.HasGoingDown.of_flat
  let P := ZP.comap (MvPolynomial.map (algebraMap kF KF))
  letI : P.IsPrime := Ideal.IsPrime.comap (MvPolynomial.map (algebraMap kF KF))
  obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height P
  -- Lift the strict chain `s 0 < s 1 < ... < s n = P` downward from `ZP`!
  have hlift : ∀ (k : ℕ) (hk : k ≤ s.length),
      ∃ f : (i : Fin (s.length + 1)) → (k ≤ i.val → PrimeSpectrum (MvPolynomial (Fin 4) KF)),
        (∀ i (hi : k ≤ i.val), (f i hi).asIdeal.comap (MvPolynomial.map (algebraMap kF KF)) = (s i).asIdeal) ∧
        (∀ (i j : Fin (s.length + 1)) (hi : k ≤ i.val) (hj : k ≤ j.val),
          i < j → f i hi < f j hj) ∧
        (∀ hlast : k ≤ (Fin.last s.length).val, f (Fin.last s.length) hlast = ⟨ZP, inferInstance⟩) := by
    intro k
    have hrec : ∀ d : ℕ, d ≤ s.length →
        ∃ f : (i : Fin (s.length + 1)) → (s.length - d ≤ i.val → PrimeSpectrum (MvPolynomial (Fin 4) KF)),
          (∀ i (hi : s.length - d ≤ i.val), (f i hi).asIdeal.comap (MvPolynomial.map (algebraMap kF KF)) = (s i).asIdeal) ∧
          (∀ (i j : Fin (s.length + 1)) (hi : s.length - d ≤ i.val) (hj : s.length - d ≤ j.val),
            i < j → f i hi < f j hj) ∧
          (∀ hlast : s.length - d ≤ (Fin.last s.length).val, f (Fin.last s.length) hlast = ⟨ZP, inferInstance⟩) := by
      intro d; induction d with
      | zero =>
        intro _
        refine ⟨fun i hi => ⟨ZP, inferInstance⟩, ?_, ?_, fun _ => rfl⟩
        · intro i hi
          have heq : i = Fin.last s.length := Fin.ext (by simp at hi ⊢; omega)
          subst heq
          change P = (s.last).asIdeal
          rw [hslast]
        · intro i j hi hj hij
          exfalso; have := i.isLt; have := j.isLt; simp only [Nat.sub_zero] at hi hj; omega
      | succ d ih =>
        intro hd
        obtain ⟨f, hcom, hlt, hlast⟩ := ih (by omega)
        let idxPrev : Fin (s.length + 1) := ⟨s.length - (d + 1), by omega⟩
        let idxNext : Fin (s.length + 1) := ⟨s.length - d, by omega⟩
        have hstep_lt : (s idxPrev).asIdeal < (s idxNext).asIdeal :=
          s.strictMono (show idxPrev < idxNext by simp only [idxPrev, idxNext, Fin.lt_def]; omega)
        have hnext_com : (f idxNext (by simp [idxNext])).asIdeal.comap (algebraMap (MvPolynomial (Fin 4) kF) (MvPolynomial (Fin 4) KF)) =
            (s idxNext).asIdeal := hcom idxNext (by simp [idxNext])
        letI : (s idxPrev).asIdeal.IsPrime := (s idxPrev).isPrime
        letI : (f idxNext (by simp [idxNext])).asIdeal.IsPrime := (f idxNext (by simp [idxNext])).isPrime
        have hlt_under : (s idxPrev).asIdeal < Ideal.under (MvPolynomial (Fin 4) kF) (f idxNext (by simp [idxNext])).asIdeal := by
          change (s idxPrev).asIdeal < (f idxNext (by simp [idxNext])).asIdeal.comap _
          rw [hnext_com]; exact hstep_lt
        obtain ⟨Q, hQle, hQprime, hQover⟩ := hgd.exists_ideal_le_liesOver_of_lt (f idxNext le_rfl).asIdeal hlt_under
        have hQcom : Q.comap (MvPolynomial.map (algebraMap kF KF)) = (s idxPrev).asIdeal := hQover.over.symm
        let Qp : PrimeSpectrum (MvPolynomial (Fin 4) KF) := ⟨Q, hQprime⟩
        have hQlt : Qp < f idxNext le_rfl := by
          refine lt_of_le_of_ne hQle fun heq => ?_
          have heqI : Q = (f idxNext le_rfl).asIdeal := congrArg PrimeSpectrum.asIdeal heq
          have h1 : (s idxPrev).asIdeal = (s idxNext).asIdeal := by
            rw [← hQcom, heqI]; exact hnext_com
          exact (s.strictMono (show idxPrev < idxNext by simp only [idxPrev, idxNext, Fin.lt_def]; omega)).ne
            (PrimeSpectrum.ext h1)
        refine ⟨fun i hi => if h : s.length - d ≤ i.val then f i h else Qp, ?_, ?_, ?_⟩
        · intro i hi
          dsimp only; split_ifs with h
          · exact hcom i h
          · have heq : i = idxPrev := Fin.ext (by simp [idxPrev]; omega)
            subst heq; exact hQcom
        · intro i j hi hj hij
          dsimp only; split_ifs with h1 h2 h3
          · exact hlt i j h1 h2 hij
          · exfalso; omega
          · by_cases hj_eq : j = idxNext
            · subst hj_eq; exact hQlt
            · exact hQlt.trans (hlt idxNext j le_rfl h3 (by
                have : j.val ≠ s.length - d := fun h => hj_eq (Fin.ext h)
                simp [idxNext, Fin.lt_def]; omega))
          · exfalso; omega
        · intro hlast'
          dsimp only; rw [dif_pos (by simp)]
          exact hlast (by simp)
    intro hk
    obtain ⟨f, h1, h2, h3⟩ := hrec (s.length - k) (by omega)
    have hsub : s.length - (s.length - k) = k := by omega
    exact ⟨fun i hi => f i (by omega), fun i hi => h1 i (by omega),
      fun i j hi hj hij => h2 i j (by omega) (by omega) hij,
      fun hlast => h3 (by omega)⟩
  obtain ⟨f, _, hlt, hlast⟩ := hlift 0 (Nat.zero_le _)
  let liftS : LTSeries (PrimeSpectrum (MvPolynomial (Fin 4) KF)) :=
    { length := s.length
      toFun := fun i => f i (Nat.zero_le _)
      step := fun i => hlt i.castSucc i.succ (Nat.zero_le _) (Nat.zero_le _) Fin.castSucc_lt_succ }
  have h1 : (liftS.length : ℕ∞) ≤ ZP.height := by
    rw [PrimeSpectrum.height_eq_orderHeight ⟨ZP, inferInstance⟩]
    exact Order.length_le_height (x := (⟨ZP, inferInstance⟩ : PrimeSpectrum (MvPolynomial (Fin 4) KF)))
      (hlast (Nat.zero_le _)).le
  rw [← hslen]; exact h1



/-- `m`-adic order of `f ∈ GenJets` at a prime `P : Ideal GenJets`. -/
abbrev orderAtPrimeGen (P : Ideal GenJets) [P.IsPrime] (f : GenJets) : ℕ :=
  orderAtPrimeMV P f
theorem orderAtPrimeGen_zero_of_not_mem (P : Ideal GenJets) [P.IsPrime] {f : GenJets} (hf : f ∉ P) :
    orderAtPrimeGen P f = 0 :=
  orderAtPrimeMV_zero_of_not_mem P hf

theorem orderAtPrimeGen_pos_of_mem (P : Ideal GenJets) [P.IsPrime] {f : GenJets}
    (hfP : f ∈ P) (hf0 : f ≠ 0) : 1 ≤ orderAtPrimeGen P f :=
  orderAtPrimeMV_pos_of_mem P hfP hf0
theorem orderAtPrimeGen_ge_of_mem_symPow (P : Ideal GenJets) [P.IsPrime] (r : ℕ) (f : GenJets)
    (hf0 : f ≠ 0) (hm : @MemSymbolicPower 4 GenericField _ P ‹P.IsPrime› r f) :
    r ≤ orderAtPrimeGen P f :=
  orderAtPrimeMV_ge_of_mem_symPow P r f hf0 hm

theorem orderAtPrimeGen_mul (P : Ideal GenJets) [P.IsPrime] (hPht : P.height = 2)
    {f g : GenJets} (hf : f ≠ 0) (hg : g ≠ 0) :
    orderAtPrimeGen P (f * g) = orderAtPrimeGen P f + orderAtPrimeGen P g :=
  orderAtPrimeMV_mul P hPht hf hg
theorem height_comap_genToGeo_le (ZP : Ideal GeoJets) [ZP.IsPrime] :
    (ZP.comap genToGeo).height ≤ ZP.height :=
  height_comap_field_le (kF := GenericField) (KF := GeoField) ZP
end OrderAtPrimeGen
/-- Total wrapper for `orderAtPrimeGen` avoiding `[P.IsPrime]` obligations inside `Finset.sum`. -/
def orderAtPrimeGen0 (P : Ideal GenJets) (f : GenJets) : ℕ := by
  classical
  exact if hP : P.IsPrime then @orderAtPrimeGen P hP f else 0

theorem orderAtPrimeGen0_of_isPrime {P : Ideal GenJets} [hP : P.IsPrime] (f : GenJets) :
    orderAtPrimeGen0 P f = orderAtPrimeGen P f := by
  classical simp [orderAtPrimeGen0, hP]
/-- Because `GeoField = AlgebraicClosure GenericField` is integral over `GenericField`, `genToGeo`
    is an integral extension, so `(ZP.comap genToGeo).height = ZP.height`! -/
theorem height_comap_genToGeo_eq {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) :
    (ZP.comap genToGeo).height = ZP.height := by
  classical
  have hle : (ZP.comap genToGeo).height ≤ ZP.height := height_comap_genToGeo_le ZP
  letI : Algebra GenJets GeoJets := RingHom.toAlgebra genToGeo
  -- Every `x : GeoJets` is integral over `GenJets` (since `GeoField = AlgebraicClosure GenericField`)!
  have hint_all : ∀ x : GeoJets, IsIntegral GenJets x := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C a =>
      have halg : IsAlgebraic GenericField a :=
        Algebra.IsAlgebraic.isAlgebraic a
      have hint_a : IsIntegral GenericField a := halg.isIntegral
      obtain ⟨p, hp_mon, hp_ev⟩ := hint_a
      refine ⟨p.map (MvPolynomial.C : GenericField →+* GenJets), hp_mon.map _, ?_⟩
      have hcomp : (algebraMap GenJets GeoJets).comp (MvPolynomial.C : GenericField →+* GenJets) =
          (MvPolynomial.C : GeoField →+* GeoJets).comp (algebraMap GenericField GeoField) :=
        RingHom.ext fun c => by
          change genToGeo (MvPolynomial.C c) = MvPolynomial.C (algebraMap GenericField GeoField c)
          simp [genToGeo]
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hp_ev, map_zero]
    | add p q ihp ihq => exact ihp.add ihq
    | mul_X p i ih =>
      have hXi : IsIntegral GenJets (MvPolynomial.X i : GeoJets) := by
        have hx : (MvPolynomial.X i : GeoJets) = algebraMap GenJets GeoJets (MvPolynomial.X i) := by
          change MvPolynomial.X i = genToGeo (MvPolynomial.X i); simp [genToGeo]
        rw [hx]; exact isIntegral_algebraMap
      exact ih.mul hXi
  -- Incomparability: `Q₁ < Q₂` (primes in `GeoJets`) ⇒ `Q₁.comap genToGeo < Q₂.comap genToGeo`!
  have hstrict : ∀ {Q₁ Q₂ : Ideal GeoJets}, Q₁.IsPrime → Q₂.IsPrime → Q₁ < Q₂ →
      Q₁.comap genToGeo < Q₂.comap genToGeo := by
    intro Q₁ Q₂ hQ₁ hQ₂ hlt
    refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) ?_
    intro heq
    obtain ⟨x, hx2, hx1⟩ := SetLike.exists_of_lt hlt
    have hex_deg : ∃ n : ℕ, ∃ p : Polynomial GenJets, p.Monic ∧ p.natDegree = n ∧
        Polynomial.aeval x p ∈ Q₁ := by
      obtain ⟨p, hp_mon, hp_ev⟩ := hint_all x
      refine ⟨p.natDegree, p, hp_mon, rfl, ?_⟩
      rw [Polynomial.aeval_def, hp_ev]; exact Q₁.zero_mem
    let n₀ := Nat.find hex_deg
    obtain ⟨p, hp_mon, hp_deg, hp_mem⟩ := Nat.find_spec hex_deg
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0; push_neg at h0
      have hd0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_mon hd0
      rw [hp1, map_one] at hp_mem
      exact hQ₁.ne_top (Ideal.eq_top_of_isUnit_mem Q₁ hp_mem isUnit_one)
    -- Write `p = Polynomial.X * q + Polynomial.C (p.coeff 0)` where `q` is monic of degree `n₀ - 1`!
    let q := p.divX
    have hp_decomp : p = Polynomial.X * q + Polynomial.C (p.coeff 0) := by
      rw [mul_comm, Polynomial.divX_mul_X_add]
    have hq_deg : q.natDegree = n₀ - 1 := by
      have h1 := Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := p)
      change p.divX.natDegree = n₀ - 1
      omega
    have hq_mon : q.Monic := by
      unfold Polynomial.Monic Polynomial.leadingCoeff
      rw [hq_deg, Polynomial.coeff_divX, show n₀ - 1 + 1 = p.natDegree by omega]
      exact hp_mon.leadingCoeff
    have hdecomp_ev : Polynomial.aeval x p = x * Polynomial.aeval x q + genToGeo (p.coeff 0) := by
      conv_lhs => rw [hp_decomp]
      simp [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      rfl
    have hc0_Q2 : p.coeff 0 ∈ Q₂.comap genToGeo := by
      change genToGeo (p.coeff 0) ∈ Q₂
      have heq_c : genToGeo (p.coeff 0) = Polynomial.aeval x p - x * Polynomial.aeval x q := by
        rw [hdecomp_ev]; ring
      rw [heq_c]
      exact Q₂.sub_mem (hlt.le hp_mem) (Q₂.mul_mem_right _ hx2)
    have hc0_Q1 : genToGeo (p.coeff 0) ∈ Q₁ := by
      change p.coeff 0 ∈ Q₁.comap genToGeo
      rw [heq]; exact hc0_Q2
    have hxq_Q1 : x * Polynomial.aeval x q ∈ Q₁ := by
      have heq_xq : x * Polynomial.aeval x q = Polynomial.aeval x p - genToGeo (p.coeff 0) := by
        rw [hdecomp_ev]; ring
      rw [heq_xq]
      exact Q₁.sub_mem hp_mem hc0_Q1
    have hq_Q1 : Polynomial.aeval x q ∈ Q₁ := (hQ₁.mem_or_mem hxq_Q1).resolve_left hx1
    have hmin := Nat.find_min hex_deg (show n₀ - 1 < n₀ by omega)
    exact hmin ⟨q, hq_mon, hq_deg, hq_Q1⟩
  -- Map a maximal strict prime chain `s` below `ZP` to a strict prime chain below `ZP.comap genToGeo`!
  obtain ⟨s, hslast, hslen⟩ := Ideal.exists_ltSeries_length_eq_height ZP
  let s' : LTSeries (PrimeSpectrum GenJets) :=
    { length := s.length
      toFun := fun i => ⟨(s i).asIdeal.comap genToGeo, (s i).isPrime.comap genToGeo⟩
      step := fun i => hstrict (s i.castSucc).isPrime (s i.succ).isPrime (s.step i) }
  have hs'_last : s'.last = ⟨ZP.comap genToGeo, hZ.comap genToGeo⟩ := by
    apply PrimeSpectrum.ext
    change (s.last).asIdeal.comap genToGeo = ZP.comap genToGeo
    rw [hslast]
  haveI : (ZP.comap genToGeo).IsPrime := hZ.comap genToGeo
  have hge : ZP.height ≤ (ZP.comap genToGeo).height := by
    rw [← hslen, PrimeSpectrum.height_eq_orderHeight ⟨ZP.comap genToGeo, inferInstance⟩]
    exact Order.length_le_height (p := s') (x := (⟨ZP.comap genToGeo, inferInstance⟩ : PrimeSpectrum GenJets))
      hs'_last.le
  exact le_antisymm hle hge
end

end Koala6978.Jet4.Subcase2b

-- Jet4_Subcase2bRoute
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
namespace Koala6978.Jet4.Subcase2bRoute

noncomputable section

open Polynomial MvPolynomial Finset
open K1 K1_13 K1_13_6
open Koala6978.Jet4.Subcase2bCore (MemSymbolicPower)
open Koala6978.Jet4.Subcase2b
open Koala6978.Jet4.AlgGeo (VanishesTo hasseDeriv multiOrder taylorAlgHom taylorAlgHom_apply_coeff)
open scoped BigOperators Classical
/-! ## Section 6.1: `VanishesTo → MemSymbolicPower` on `ZP.comap genToGeo` -/

section VanishesToSymPow

/-- Helper: `(∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q` in char `q`. -/
private lemma sum_pow_char_finset {R ι : Type*} {q : ℕ} [Fact q.Prime] [CommRing R] [CharP R q]
    (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, (f i) ^ q := by
  classical
  have hp : Nat.Prime q := Fact.out
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]

/-- Helper: `Polynomial.X` mapped into `GenericField = FractionRing (Polynomial Geom)`. -/
private abbrev xGen : GenericField :=
  algebraMap (Polynomial Geom) GenericField Polynomial.X

/-- `xGen` is NOT a `q`-th power in `GenericField` for any `2 ≤ q` (by `natDegree` mod `q`). -/
private theorem xGen_not_pPow_generic_aux {q : ℕ} (hq2 : 2 ≤ q) : ∀ a : GenericField, a ^ q ≠ xGen := by
  intro a ha
  obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) a
  have hden0 : (den : Polynomial Geom) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
  have hmul : algebraMap (Polynomial Geom) GenericField (num ^ q) =
      algebraMap (Polynomial Geom) GenericField (Polynomial.X * (den : Polynomial Geom) ^ q) := by
    have h0 : algebraMap (Polynomial Geom) GenericField den.1 * a =
        algebraMap (Polynomial Geom) GenericField num := by
      rw [← hmk]; exact IsLocalization.mk'_spec' GenericField num den
    have h1 := congrArg (· ^ q) h0
    rw [mul_pow, ← map_pow, ← map_pow, ha, mul_comm, ← map_mul] at h1
    exact h1.symm
  have heq : num ^ q = Polynomial.X * (den : Polynomial Geom) ^ q :=
    IsFractionRing.injective (Polynomial Geom) GenericField hmul
  have hnum0 : num ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega : q ≠ 0)] at heq
    exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero q hden0) heq.symm
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero q hden0),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  have hmod := congrArg (· % q) hdeg
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : 1 < q)] at hmod
  exact absurd hmod (by decide)

/-- Over a field `F` of char `q` (`Prime q`), if `c ∈ F` is NOT a `q`-th power in `F`, then
    `X^q - C c ∈ Polynomial F` is irreducible. -/
private theorem xPow_sub_C_irreducible {q : ℕ} [Fact q.Prime] {F : Type*} [Field F] [CharP F q]
    {c : F} (hnc : ∀ u : F, u ^ q ≠ c) :
    Irreducible (Polynomial.X ^ q - Polynomial.C c : Polynomial F) := by
  have hp : Nat.Prime q := Fact.out
  set f : Polynomial F := Polynomial.X ^ q - Polynomial.C c
  have hf_monic : f.Monic := by
    apply Polynomial.monic_X_pow_sub
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.pos)
  have hf_deg : f.natDegree = q := Polynomial.natDegree_X_pow_sub_C c
  let Ω := AlgebraicClosure F
  haveI : CharP Ω q := charP_of_injective_algebraMap (algebraMap F Ω).injective q
  have hdeg_pos : 0 < (Polynomial.X ^ q - Polynomial.C (algebraMap F Ω c) : Polynomial Ω).natDegree := by
    rw [Polynomial.natDegree_X_pow_sub_C]; exact hp.pos
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C (algebraMap F Ω c) : Polynomial Ω)
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos _)]; exact_mod_cast hdeg_pos.ne')
  have hrp : r ^ q = algebraMap F Ω c := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hr
    exact hr
  have hf_split : f.map (algebraMap F Ω) = (Polynomial.X - Polynomial.C r) ^ q := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hrp,
      sub_pow_char (R := Polynomial Ω), ← Polynomial.C_pow]
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have hu0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hf_deg] at hu0; exact hp.ne_zero hu0
  · have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf_monic.ne_zero)
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf_monic.ne_zero)
    by_contra hnu; push_neg at hnu
    have hgd : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hnu.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hg0, h0]; rfl))
    have hhd : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hnu.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hh0, h0]; rfl))
    have hsum : g.natDegree + h.natDegree = q := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hf_deg]
    have hglt : g.natDegree < q := by omega
    have hdvd : g.map (algebraMap F Ω) ∣ (Polynomial.X - Polynomial.C r) ^ q := by
      rw [← hf_split, hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hlin_irr : Irreducible (Polynomial.X - Polynomial.C r : Polynomial Ω) :=
      Polynomial.irreducible_X_sub_C r
    obtain ⟨d, _, hd_assoc⟩ := (dvd_prime_pow hlin_irr.prime q).mp hdvd
    obtain ⟨u, hu⟩ := hd_assoc.symm
    have hu_deg0 : (u : Polynomial Ω).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hd_eq : d = g.natDegree := by
      have h1 := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_mul (pow_ne_zero d (Polynomial.X_sub_C_ne_zero r)) u.ne_zero,
        hu_deg0, add_zero, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
        Polynomial.natDegree_map_eq_of_injective (algebraMap F Ω).injective] at h1
      exact h1
    set lc := g.leadingCoeff
    have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hlc_eq : (u : Polynomial Ω) = Polynomial.C (algebraMap F Ω lc) := by
      have h1 : (u : Polynomial Ω) = Polynomial.C ((u : Polynomial Ω).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      have h2 := congrArg Polynomial.leadingCoeff hu
      rw [Polynomial.leadingCoeff_mul, ((Polynomial.monic_X_sub_C r).pow d).leadingCoeff, one_mul,
        Polynomial.leadingCoeff_map_of_injective (algebraMap F Ω).injective] at h2
      rw [h1, Polynomial.leadingCoeff_C] at h2
      rw [h1, h2]
    have hcoeff : (g.map (algebraMap F Ω)).coeff (d - 1) =
        -(algebraMap F Ω lc * (d : Ω) * r) := by
      rw [← hu, hlc_eq, mul_comm, Polynomial.coeff_C_mul]
      have hsub_pow : (Polynomial.X - Polynomial.C r : Polynomial Ω) ^ d =
          ∑ k ∈ Finset.range (d + 1), Polynomial.C ((d.choose k : Ω) * (-r) ^ (d - k)) * Polynomial.X ^ k := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Polynomial.C_neg, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
        ring
      rw [hsub_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - 1)]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
          show d - (d - 1) = 1 by omega, pow_one, Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1),
          Nat.choose_one_right]
        ring
      · intro k hk hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hne.symm, mul_zero]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    have hd_ne0 : ((d : F)) ≠ 0 := by
      intro h0
      have hdvd_p : q ∣ d := (CharP.cast_eq_zero_iff F q d).mp h0
      have := Nat.le_of_dvd (by omega) hdvd_p
      omega
    set w : F := -(g.coeff (d - 1)) / (lc * (d : F))
    have hrw : r = algebraMap F Ω w := by
      have h1 : algebraMap F Ω (g.coeff (d - 1)) = -(algebraMap F Ω lc * (d : Ω) * r) := by
        rw [← Polynomial.coeff_map, hcoeff]
      have hden_ne : algebraMap F Ω (lc * (d : F)) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F Ω).injective).mpr (mul_ne_zero hlc0 hd_ne0)
      apply mul_left_cancel₀ hden_ne
      rw [← map_mul, show lc * (d : F) * w = -(g.coeff (d - 1)) by
        dsimp only [w]; field_simp [hlc0, hd_ne0]]
      rw [map_neg, h1, map_mul, map_natCast]; ring
    apply hnc w
    apply (algebraMap F Ω).injective
    rw [map_pow, ← hrw, hrp]

/-- Abstract characteristic-`q` core of `xGen_not_pPow_of_length_lt_p` (keeps `q` opaque to the kernel!). -/
private theorem xGen_not_pPow_of_length_lt_p_aux {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    ∀ u : IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo)),
      u ^ q ≠ algebraMap GenericField _ xGen := by
  classical
  have hp : Nat.Prime q := Fact.out
  haveI : CharP GenericField q :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial Geom) GenericField) q
  let P := ZP.comap genToGeo
  haveI : ZP.IsPrime := hZ
  intro u hu
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  haveI : CharP E q := charP_of_injective_algebraMap (algebraMap GenericField E).injective q
  have hres_surj : Function.Surjective (IsLocalRing.residue L) := IsLocalRing.residue_surjective
  obtain ⟨r0, rfl⟩ := hres_surj u
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r0
  have hbP : b.1 ∉ P := b.2
  let resP : GenJets →+* E := (IsLocalRing.residue L).comp (algebraMap GenJets L)
  have hresP_zero : ∀ f : GenJets, resP f = 0 ↔ f ∈ P := fun f => by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenJets L f) = 0 ↔ f ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem, IsLocalization.AtPrime.to_map_mem_maximal_iff L P f]
  have hresP_C (c : GenericField) : resP (MvPolynomial.C c) = algebraMap GenericField E c := by
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenJets L (MvPolynomial.C c)) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal L) (algebraMap GenericField L c)
    congr 1
  have hbE : resP b.1 ≠ 0 := fun h => hbP ((hresP_zero b.1).mp h)
  have hu_mul : IsLocalRing.residue L (IsLocalization.mk' L a b) * resP b.1 = resP a := by
    change IsLocalRing.residue L (IsLocalization.mk' L a b) *
      IsLocalRing.residue L (algebraMap GenJets L b.1) = _
    rw [← map_mul, mul_comm, IsLocalization.mk'_spec']; rfl
  have hrelP : a ^ q - MvPolynomial.C xGen * b.1 ^ q ∈ P := by
    rw [← hresP_zero, map_sub, map_pow, map_mul, map_pow, hresP_C, ← hu_mul, mul_pow, hu, mul_comm, sub_self]
  haveI : CharP GeoField q := charP_of_injective_algebraMap (algebraMap GenericField GeoField).injective q
  haveI : CharP GeoJets q := charP_of_injective_algebraMap (MvPolynomial.C_injective (R := GeoField) (σ := Fin 4)) q
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ q - Polynomial.C (algebraMap GenericField GeoField xGen) : Polynomial GeoField)
    (by rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos _),
          Polynomial.natDegree_X_pow_sub_C]; exact_mod_cast hp.pos.ne')
  have hyp : y ^ q = algebraMap GenericField GeoField xGen := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hy
    exact hy
  let z : GeoJets := genToGeo a - MvPolynomial.C y * genToGeo b.1
  have hzp : z ^ q ∈ P.map genToGeo := by
    have hEq : z ^ q = genToGeo (a ^ q - MvPolynomial.C xGen * b.1 ^ q) := by
      dsimp only [z]
      rw [sub_pow_char, mul_pow, ← MvPolynomial.C_pow, hyp]
      simp only [map_sub, map_pow, map_mul, genToGeo, MvPolynomial.map_C]
    rw [hEq]; exact Ideal.mem_map_of_mem genToGeo hrelP
  have hzZ : z ∈ ZP := hZ.mem_of_pow_mem q (Ideal.map_comap_le hzp)
  let K' : IntermediateField GenericField GeoField := IntermediateField.adjoin GenericField {y}
  have hy_int : IsIntegral GenericField y :=
    IsAlgebraic.isIntegral ⟨Polynomial.X ^ q - Polynomial.C xGen, Polynomial.X_pow_sub_C_ne_zero hp.pos _, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hyp, sub_self]⟩
  let pb : PowerBasis GenericField K' := IntermediateField.adjoin.powerBasis hy_int
  have hminpoly : minpoly GenericField y = Polynomial.X ^ q - Polynomial.C xGen := by
    have hirr := xPow_sub_C_irreducible (q := q) (xGen_not_pPow_generic_aux hp.two_le)
    have hmon : (Polynomial.X ^ q - Polynomial.C xGen : Polynomial GenericField).Monic := by
      apply Polynomial.monic_X_pow_sub
      exact (Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.pos)
    have haev : Polynomial.aeval y (Polynomial.X ^ q - Polynomial.C xGen) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hyp, sub_self]
    exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
  have hpb_dim : pb.dim = q := by
    change (minpoly GenericField y).natDegree = q
    rw [hminpoly, Polynomial.natDegree_X_pow_sub_C]
  have hpb_gen : (pb.gen : GeoField) = y := rfl
  let yK' : K' := pb.gen
  haveI : CharP K' q := charP_of_injective_algebraMap (algebraMap GenericField K').injective q
  haveI : CharP (MvPolynomial (Fin 4) K') q :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective (R := K') (σ := Fin 4)) q
  let gK' : GenJets →+* MvPolynomial (Fin 4) K' := MvPolynomial.map (algebraMap GenericField K')
  let iK' : MvPolynomial (Fin 4) K' →+* GeoJets := MvPolynomial.map (algebraMap K' GeoField)
  have hcomp_K' : iK'.comp gK' = genToGeo := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.C c)) =
        MvPolynomial.map (algebraMap GenericField GeoField) (MvPolynomial.C c)
      rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_C]; rfl
    · intro i
      change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.X i)) =
        MvPolynomial.map (algebraMap GenericField GeoField) (MvPolynomial.X i)
      rw [MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X]
  let zK' : MvPolynomial (Fin 4) K' := gK' a - MvPolynomial.C yK' * gK' b.1
  have hz_eq : iK' zK' = z := by
    change MvPolynomial.map (algebraMap K' GeoField) (MvPolynomial.map (algebraMap GenericField K') a -
      MvPolynomial.C yK' * MvPolynomial.map (algebraMap GenericField K') b.1) = z
    simp only [map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
    rfl
  -- Build `φ : MvPolynomial (Fin 4) K' →+* Polynomial E ⧸ Ideal.span {(X - C u)^q}`!
  set u0 : E := IsLocalRing.residue L (IsLocalization.mk' L a b)
  let Iu : Ideal (Polynomial E) := Ideal.span {(Polynomial.X - Polynomial.C u0) ^ q}
  let Qring := Polynomial E ⧸ Iu
  let mkQ : Polynomial E →+* Qring := Ideal.Quotient.mk Iu
  let cQ : E →+* Qring := mkQ.comp Polynomial.C
  letI : Algebra GenericField Qring := (cQ.comp (algebraMap GenericField E)).toAlgebra
  have hX_min : Polynomial.aeval (mkQ Polynomial.X) (minpoly GenericField pb.gen) = 0 := by
    have hmp : minpoly GenericField pb.gen = Polynomial.X ^ q - Polynomial.C xGen := by
      have hirr := xPow_sub_C_irreducible (q := q) (xGen_not_pPow_generic_aux hp.two_le)
      have hmon : (Polynomial.X ^ q - Polynomial.C xGen : Polynomial GenericField).Monic :=
        Polynomial.monic_X_pow_sub ((Polynomial.degree_C_le).trans_lt (by exact_mod_cast hp.pos))
      have haev : Polynomial.aeval pb.gen (Polynomial.X ^ q - Polynomial.C xGen) = 0 := by
        apply Subtype.ext
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        change y ^ q - algebraMap GenericField GeoField xGen = 0
        rw [hyp, sub_self]
      exact (minpoly.eq_of_irreducible_of_monic hirr haev hmon).symm
    rw [hmp, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change mkQ Polynomial.X ^ q - mkQ (Polynomial.C (algebraMap GenericField E xGen)) = 0
    have hCp : Polynomial.C (u0 ^ q) = (Polynomial.C u0) ^ q := map_pow Polynomial.C u0 q
    rw [← map_pow, ← map_sub, ← hu, hCp, ← sub_pow_char]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let ψK' : K' →ₐ[GenericField] Qring := pb.lift (mkQ Polynomial.X) hX_min
  let φ : MvPolynomial (Fin 4) K' →+* Qring :=
    MvPolynomial.eval₂Hom ψK'.toRingHom (fun i => cQ (resP (MvPolynomial.X i)))
  have hφ_gK' (f : GenJets) : φ (gK' f) = cQ (resP f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      change MvPolynomial.eval₂Hom ψK'.toRingHom (fun i => cQ (resP (MvPolynomial.X i)))
        (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.C c)) = cQ (resP (MvPolynomial.C c))
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ψK'.commutes, hresP_C]
      rfl
    | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X f i ih =>
      rw [map_mul, map_mul, ih, map_mul, map_mul]
      congr 1
      change φ (MvPolynomial.map (algebraMap GenericField K') (MvPolynomial.X i)) = _
      rw [MvPolynomial.map_X]; simp [φ]
  have hφ_P : ∀ f ∈ P.map gK', φ f = 0 := by
    intro f hf
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hf
    rintro _ ⟨p, hpP, rfl⟩
    rw [hφ_gK', (hresP_zero p).mpr hpP, map_zero]
  have hφ_ker_iff (f : MvPolynomial (Fin 4) K') : φ f = 0 ↔ f ∈ P.map gK' := by
    constructor
    · intro hf0
      let coeffF (j : Fin pb.dim) : GenJets :=
        ∑ m ∈ f.support, MvPolynomial.monomial m (pb.basis.repr (f.coeff m) j)
      have hf_eq : f = ∑ j : Fin pb.dim, MvPolynomial.C (pb.gen ^ j.val) * gK' (coeffF j) := by
        apply MvPolynomial.ext; intro m
        rw [MvPolynomial.coeff_sum]
        have h1 : ∀ j : Fin pb.dim,
            (MvPolynomial.C (pb.gen ^ j.val) * gK' (coeffF j)).coeff m =
              (pb.basis.repr (f.coeff m) j) • (pb.gen ^ j.val) := by
          intro j
          rw [MvPolynomial.coeff_C_mul]
          change pb.gen ^ j.val * (MvPolynomial.map (algebraMap GenericField K') (coeffF j)).coeff m = _
          rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ite_not]
          split_ifs with h0
          · rw [h0, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply, map_zero, mul_zero, zero_smul]
          · rw [mul_comm, Algebra.smul_def]
        simp_rw [h1]
        have hsum := pb.basis.sum_repr (f.coeff m)
        simpa only [PowerBasis.coe_basis] using hsum.symm
      have hφ_poly : φ f = mkQ (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val) := by
        conv_lhs => rw [hf_eq]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hψ : φ (MvPolynomial.C (pb.gen ^ j.val)) = mkQ Polynomial.X ^ j.val := by
          dsimp only [φ]
          rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
          congr 1; exact pb.lift_gen _ _
        rw [map_mul, hφ_gK', hψ, map_mul, map_pow, mul_comm]; rfl
      rw [hφ_poly] at hf0
      have hdvd : (Polynomial.X - Polynomial.C u0) ^ q ∣
          ∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf0)
      have hpoly0 : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val) = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
        have hlt : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val).natDegree < q := by
          have hle' : (∑ j : Fin pb.dim, Polynomial.C (resP (coeffF j)) * Polynomial.X ^ j.val).natDegree ≤ q - 1 :=
            Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
              (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (hpb_dim ▸ j.isLt))
          have := hp.pos; omega
        omega
      rw [hf_eq]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem gK' ?_)
      rw [← hresP_zero]
      have hc0 := congrArg (fun p0 : Polynomial E => p0.coeff j.val) hpoly0
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
      rw [Finset.sum_eq_single j] at hc0
      · simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self] using hc0
      · intro j' _ hj'
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Fin.val_ne_of_ne hj'.symm), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    · exact hφ_P f
  -- Core claim: NO `s ∈ GeoJets \ ZP` can satisfy `s * z^k ∈ P.map genToGeo` for `k < q`!
  have hnot_kill : ∀ (k : ℕ), k < q → ∀ s : GeoJets, s * z ^ k ∈ P.map genToGeo → s ∈ ZP := by
    intro k hk s hsz
    let B := Module.Basis.ofVectorSpace K' GeoField
    let projK' (α : Module.Basis.ofVectorSpaceIndex K' GeoField) (f : GeoJets) : MvPolynomial (Fin 4) K' :=
      ∑ m ∈ f.support, MvPolynomial.monomial m (B.repr (f.coeff m) α)
    have hproj_coeff (α) (f : GeoJets) (m : Fin 4 →₀ ℕ) : (projK' α f).coeff m = B.repr (f.coeff m) α := by
      simp only [projK', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff, ite_not]
      split_ifs with h0
      · rw [h0, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
      · rfl
    have hproj_add (α) (f g : GeoJets) : projK' α (f + g) = projK' α f + projK' α g := by
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_add, hproj_coeff, hproj_coeff, hproj_coeff, MvPolynomial.coeff_add,
        LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply]
    have hproj_mul_left (α) (c : MvPolynomial (Fin 4) K') (f : GeoJets) :
        projK' α (iK' c * f) = c * projK' α f := by
      apply MvPolynomial.ext; intro m
      rw [hproj_coeff, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      change (B.repr.toLinearMap (∑ uv ∈ Finset.antidiagonal m, (iK' c).coeff uv.1 * f.coeff uv.2)) α = _
      rw [map_sum]
      have hfs : ∀ (S : Finset ((Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ)))
          (g : (Fin 4 →₀ ℕ) × (Fin 4 →₀ ℕ) → (Module.Basis.ofVectorSpaceIndex K' GeoField →₀ K')),
          (∑ x ∈ S, g x) α = ∑ x ∈ S, g x α := by
        intro S g; induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => simp [Finset.sum_insert ha, ih]
      rw [hfs]
      refine Finset.sum_congr rfl fun uv _ => ?_
      change B.repr ((MvPolynomial.map (algebraMap K' GeoField) c).coeff uv.1 * f.coeff uv.2) α = _
      rw [MvPolynomial.coeff_map, hproj_coeff,
        show algebraMap K' GeoField (c.coeff uv.1) * f.coeff uv.2 = (c.coeff uv.1) • f.coeff uv.2 from rfl,
        LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hproj_map (α) : ∀ f ∈ P.map genToGeo, projK' α f ∈ P.map gK' := by
      intro f hf
      rw [Ideal.map, Submodule.mem_span_set] at hf
      obtain ⟨c, hc_supp, rfl⟩ := hf
      have hsum_proj : ∀ (S : Finset GeoJets) (g : GeoJets → GeoJets),
          projK' α (∑ x ∈ S, g x) = ∑ x ∈ S, projK' α (g x) := by
        intro S g; induction S using Finset.induction_on with
        | empty =>
          apply MvPolynomial.ext; intro m
          rw [Finset.sum_empty, Finset.sum_empty, hproj_coeff]
          change (B.repr ((0 : GeoJets).coeff m)) α = (0 : MvPolynomial (Fin 4) K').coeff m
          rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.zero_apply,
            LinearEquiv.map_zero]
          rfl
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hproj_add, ih]
      change projK' α (∑ x ∈ c.support, c x * x) ∈ P.map gK'
      rw [hsum_proj]
      refine Ideal.sum_mem _ fun x hx => ?_
      obtain ⟨p, hpP, rfl⟩ := hc_supp (Finset.mem_coe.mpr hx)
      rw [mul_comm, show genToGeo p = iK' (gK' p) from (RingHom.congr_fun hcomp_K' p).symm,
        hproj_mul_left]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem gK' hpP)
    have hpow_mem (α) : (projK' α s) ^ q ∈ P.map gK' := by
      have h1 : projK' α s * zK' ^ k ∈ P.map gK' := by
        have := hproj_map α (s * z ^ k) hsz
        rwa [mul_comm s, ← hz_eq, ← map_pow, hproj_mul_left, mul_comm] at this
      have hφ0 := hφ_P _ h1
      rw [map_mul, map_pow] at hφ0
      have hφz : φ zK' = -(cQ (resP b.1)) * mkQ (Polynomial.X - Polynomial.C u0) := by
        have h1z : φ zK' = φ (gK' a) - φ (MvPolynomial.C yK') * φ (gK' b.1) := by
          simp only [zK', map_sub, map_mul]
        rw [h1z, hφ_gK', hφ_gK']
        have hyK : φ (MvPolynomial.C yK') = mkQ Polynomial.X := by
          dsimp only [φ]
          rw [MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact pb.lift_gen _ _
        rw [hyK, ← hu_mul]
        change mkQ (Polynomial.C (u0 * resP b.1)) - mkQ Polynomial.X * mkQ (Polynomial.C (resP b.1)) =
          -(mkQ (Polynomial.C (resP b.1))) * mkQ (Polynomial.X - Polynomial.C u0)
        rw [map_mul, map_mul, map_sub]; ring
      rw [hφz, mul_pow] at hφ0
      obtain ⟨qE, hqE⟩ := Ideal.Quotient.mk_surjective (φ (projK' α s))
      rw [← hqE] at hφ0
      have hdvd_prod : (Polynomial.X - Polynomial.C u0) ^ q ∣
          qE * (Polynomial.C (-(resP b.1)) ^ k * (Polynomial.X - Polynomial.C u0) ^ k) := by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [map_mul, map_pow, map_neg, cQ, RingHom.comp_apply, mkQ] using hφ0
      have hdvd_lin : (Polynomial.X - Polynomial.C u0) ∣ qE := by
        have hpk : (Polynomial.X - Polynomial.C u0) ^ (q - k) * (Polynomial.X - Polynomial.C u0) ^ k ∣
            qE * Polynomial.C (-(resP b.1)) ^ k * (Polynomial.X - Polynomial.C u0) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk.le, mul_assoc]; exact hdvd_prod
        have hdvd1 : (Polynomial.X - Polynomial.C u0) ^ (q - k) ∣ qE * Polynomial.C (-(resP b.1)) ^ k :=
          (mul_dvd_mul_iff_right (pow_ne_zero k (Polynomial.X_sub_C_ne_zero u0))).mp hpk
        have hdvd2 : (Polynomial.X - Polynomial.C u0) ∣ qE * Polynomial.C (-(resP b.1)) ^ k :=
          (dvd_pow_self _ (by omega : q - k ≠ 0)).trans hdvd1
        have hunit : IsUnit (Polynomial.C (-(resP b.1)) ^ k) :=
          ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hbE))).pow k)
        exact (hunit.dvd_mul_right).mp hdvd2
      rw [← hφ_ker_iff, map_pow, ← hqE, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd hdvd_lin q))
    let S : Finset (Module.Basis.ofVectorSpaceIndex K' GeoField) :=
      s.support.biUnion fun m => (B.repr (s.coeff m)).support
    have hs_eq : s = ∑ α ∈ S, MvPolynomial.C (B α) * iK' (projK' α s) := by
      apply MvPolynomial.ext; intro m
      rw [MvPolynomial.coeff_sum]
      have h1 : ∀ α, (MvPolynomial.C (B α) * iK' (projK' α s)).coeff m =
          (B.repr (s.coeff m) α) • (B α) := by
        intro α
        rw [MvPolynomial.coeff_C_mul]
        change B α * (MvPolynomial.map (algebraMap K' GeoField) (projK' α s)).coeff m = _
        rw [MvPolynomial.coeff_map, hproj_coeff, mul_comm, Algebra.smul_def]
      simp_rw [h1]
      have hsub : (B.repr (s.coeff m)).support ⊆ S := by
        intro α hα
        have hm : m ∈ s.support := by
          by_contra hm0
          have hc0 : s.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm0
          rw [hc0, LinearEquiv.map_zero, Finsupp.support_zero] at hα; exact Finset.notMem_empty _ hα
        exact Finset.mem_biUnion.mpr ⟨m, hm, hα⟩
      rw [← Finset.sum_subset hsub (fun α _ hα => by
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul])]
      have htot := B.linearCombination_repr (s.coeff m)
      rw [Finsupp.linearCombination_apply] at htot
      exact htot.symm
    have hsp : s ^ q ∈ P.map genToGeo := by
      rw [hs_eq, sum_pow_char_finset]
      refine Ideal.sum_mem _ fun α _ => ?_
      rw [mul_pow, ← map_pow]
      refine Ideal.mul_mem_left _ _ ?_
      have h2 : iK' ((projK' α s) ^ q) ∈ (P.map gK').map iK' := Ideal.mem_map_of_mem iK' (hpow_mem α)
      rw [Ideal.map_map, hcomp_K', map_pow] at h2
      exact h2
    exact hZ.mem_of_pow_mem q (Ideal.map_comap_le hsp)
  let LocZ := Localization.AtPrime ZP
  let JZ : Ideal LocZ := (P.map genToGeo).map (algebraMap GeoJets LocZ)
  let QZ := LocZ ⧸ JZ
  let mkZ : LocZ →+* QZ := Ideal.Quotient.mk JZ
  let zZ : LocZ := algebraMap GeoJets LocZ z
  let chain : Fin (q + 1) → Ideal LocZ := fun i =>
    JZ ⊔ Ideal.span {zZ ^ (q - i.val)}
  have hstrict : StrictMono chain := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have hle : chain i.castSucc ≤ chain i.succ := by
      refine sup_le le_sup_left ?_
      rw [Ideal.span_singleton_le_iff_mem]
      have hpow : q - i.val = (q - (i.val + 1)) + 1 := by omega
      rw [show (i.castSucc : ℕ) = i.val from rfl, hpow, pow_succ]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right zZ _ (Ideal.subset_span rfl))
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : zZ ^ (q - (i.val + 1)) ∈ chain i.castSucc :=
      heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)
    obtain ⟨j, hj, y, hy, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨rL, rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hpow : q - i.val = (q - (i.val + 1)) + 1 := by omega
    rw [show (i.castSucc : ℕ) = i.val from rfl, hpow, pow_succ] at hsum
    have hzk : zZ ^ (q - (i.val + 1)) ∈ JZ := by
      have h1 : zZ ^ (q - (i.val + 1)) * (1 - zZ * rL) ∈ JZ := by
        have heq1 : zZ ^ (q - (i.val + 1)) * (1 - zZ * rL) = j := by linear_combination -hsum
        rwa [heq1]
      have hunit : IsUnit (1 - zZ * rL) := by
        have hzM : zZ ∈ IsLocalRing.maximalIdeal LocZ :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff LocZ ZP z).mpr hzZ
        have hzrM : zZ * rL ∈ IsLocalRing.maximalIdeal LocZ := Ideal.mul_mem_right rL _ hzM
        refine IsLocalRing.notMem_maximalIdeal.mp fun h1sub => ?_
        have h1mem : (1 : LocZ) ∈ IsLocalRing.maximalIdeal LocZ := by
          have hadd1 := Ideal.add_mem _ h1sub hzrM; simp at hadd1
        exact (IsLocalRing.maximalIdeal.isMaximal LocZ).ne_top ((Ideal.eq_top_iff_one _).mpr h1mem)
      obtain ⟨uL, huL⟩ := hunit
      have h2 := Ideal.mul_mem_right ((uL⁻¹ : LocZˣ) : LocZ) _ h1
      rwa [mul_assoc, ← huL, Units.mul_inv, mul_one] at h2
    rcases (IsLocalization.mem_map_algebraMap_iff ZP.primeCompl LocZ).mp hzk with ⟨⟨⟨f, hf⟩, s⟩, hfs⟩
    have hmul_eq : algebraMap GeoJets LocZ (s.1 * z ^ (q - (i.val + 1))) = algebraMap GeoJets LocZ f := by
      rw [map_mul, map_pow]
      change algebraMap GeoJets LocZ s.1 * zZ ^ (q - (i.val + 1)) = algebraMap GeoJets LocZ f
      rw [mul_comm, ← hfs]
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists ZP.primeCompl LocZ).mp hmul_eq
    have hst_not : t.1 * s.1 ∉ ZP := fun h =>
      (hZ.mem_or_mem h).elim t.2 s.2
    have hmem_ts : (t.1 * s.1) * z ^ (q - (i.val + 1)) ∈ P.map genToGeo := by
      rw [mul_assoc, ht]; exact Ideal.mul_mem_left _ _ hf
    exact hst_not (hnot_kill (q - (i.val + 1)) (by omega) (t.1 * s.1) hmem_ts)
  have hseries : (q : ℕ∞) ≤ Module.length LocZ QZ := by
    rw [Module.length_quotient]
    let rs : LTSeries (Ideal LocZ) :=
      { length := q, toFun := chain, step := fun i => hstrict i.castSucc_lt_succ }
    have hhead : JZ ≤ rs.head := le_sup_left
    exact Order.length_le_coheight (x := JZ) hhead
  exact not_lt_of_ge hseries hlen
/-- `q`-th root in the algebraically closed field `Geom`. -/
private def rootPGeom {q : ℕ} [Fact q.Prime] (a : Geom) : Geom :=
  Classical.choose <| IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C a : Polynomial Geom) <| by
    have hp : Nat.Prime q := Fact.out
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos a),
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hp.pos.ne'

private theorem rootPGeom_pow {q : ℕ} [Fact q.Prime] (a : Geom) : (rootPGeom (q := q) a) ^ q = a := by
  have hp : Nat.Prime q := Fact.out
  have h := Classical.choose_spec <| IsAlgClosed.exists_root (Polynomial.X ^ q - Polynomial.C a : Polynomial Geom) <| by
    rw [Polynomial.degree_eq_natDegree (Polynomial.X_pow_sub_C_ne_zero hp.pos a),
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hp.pos.ne'
  rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero] at h
  exact h

/-- Clear denominators of any `f : MvPolynomial (Fin n) GenericField` to `MvPolynomial (Fin n) (Polynomial Geom)`. -/
private theorem clear_denom_mv {n : ℕ} (f : MvPolynomial (Fin n) GenericField) :
    ∃ (c : Polynomial Geom) (F : MvPolynomial (Fin n) (Polynomial Geom)),
      c ≠ 0 ∧ MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F =
        MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f := by
  classical
  have hsupp : ∀ (S : Finset (Fin n →₀ ℕ)) (g : MvPolynomial (Fin n) GenericField),
      g.support ⊆ S → ∃ (c : Polynomial Geom) (F : MvPolynomial (Fin n) (Polynomial Geom)),
        c ≠ 0 ∧ MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g hg
      have hg0 : g = 0 := MvPolynomial.support_eq_empty.mp (Finset.subset_empty.mp hg)
      exact ⟨1, 0, one_ne_zero, by simp [hg0]⟩
    | insert m S hm ih =>
      intro g hg
      let g' := g - MvPolynomial.monomial m (g.coeff m)
      have hg' : g'.support ⊆ S := by
        intro u hu
        have hsub : g'.support ⊆ g.support ∪ (MvPolynomial.monomial m (g.coeff m)).support :=
          MvPolynomial.support_sub (Fin n) g (MvPolynomial.monomial m (g.coeff m))
        have hu1 := Finset.mem_insert.mp (hg (by
          rcases Finset.mem_union.mp (hsub hu) with h1 | h2
          · exact h1
          · rw [MvPolynomial.mem_support_iff] at h2
            have : u = m := by by_contra hne; apply h2; rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
            subst this
            exfalso; apply (MvPolynomial.mem_support_iff.mp hu); simp [g']))
        rcases hu1 with rfl | hS
        · exfalso; apply (MvPolynomial.mem_support_iff.mp hu); simp [g']
        · exact hS
      obtain ⟨c₁, F₁, hc₁, hF₁⟩ := ih g' hg'
      obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Geom)) (g.coeff m)
      have hden0 : (den : Polynomial Geom) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
      refine ⟨c₁ * den.1, MvPolynomial.C den.1 * F₁ + MvPolynomial.C c₁ * MvPolynomial.monomial m num,
        mul_ne_zero hc₁ hden0, ?_⟩
      rw [map_add, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_monomial, hF₁]
      have hden_spec : algebraMap (Polynomial Geom) GenericField den.1 * g.coeff m =
          algebraMap (Polynomial Geom) GenericField num := by
        rw [← hmk, IsLocalization.mk'_spec']
      have hterm : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField (c₁ * den.1)) *
          MvPolynomial.monomial m (g.coeff m) =
          MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c₁) *
          MvPolynomial.monomial m (algebraMap (Polynomial Geom) GenericField num) := by
        rw [map_mul, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_assoc, hden_spec]
      have hsplit : g = g' + MvPolynomial.monomial m (g.coeff m) := by simp [g']
      conv_rhs => rw [hsplit, mul_add]
      rw [hterm, map_mul, map_mul]
      ring
  exact hsupp f.support f Finset.Subset.rfl

/-- Abstract characteristic-`q` `exists_pderiv_not_mem_of_minDeg` (keeps `q` opaque to the kernel!). -/
private theorem exists_pderiv_not_mem_of_minDeg {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {n : ℕ} {E : Type*} [Field E] [Algebra GenericField E]
    (hnp : ∀ u : E, u ^ q ≠ algebraMap GenericField E xGen)
    (Q : Ideal (MvPolynomial (Fin n) GenericField)) [Q.IsPrime]
    (ev : MvPolynomial (Fin n) GenericField →ₐ[GenericField] E)
    (hker : ∀ g, ev g = 0 ↔ g ∈ Q)
    {f : MvPolynomial (Fin n) GenericField} (hf0 : f ≠ 0) (hfQ : f ∈ Q)
    (hmin : ∀ g ∈ Q, g ≠ 0 → f.totalDegree ≤ g.totalDegree) :
    ∃ i : Fin n, MvPolynomial.pderiv i f ∉ Q := by
  classical
  haveI : CharP GenericField q := charP_of_injective_algebraMap (IsFractionRing.injective (Polynomial Geom) GenericField) q
  haveI : CharP E q := charP_of_injective_algebraMap (algebraMap GenericField E).injective q
  have hp : Nat.Prime q := Fact.out
  have hf_deg_pos : 0 < f.totalDegree := by
    by_contra h0
    have hd0 : f.totalDegree = 0 := by omega
    have hfC : f = MvPolynomial.C (f.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
    exact (‹Q.IsPrime›).ne_top (Ideal.eq_top_of_isUnit_mem Q (hfC ▸ hfQ)
      ((isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C))
  by_contra hall; push_neg at hall
  have hpd0 : ∀ i : Fin n, MvPolynomial.pderiv i f = 0 := by
    intro i
    by_contra hne
    have hlt : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
      rw [MvPolynomial.totalDegree, Finset.sup_lt_iff hf_deg_pos]
      intro m hm
      have hm' : m + Finsupp.single i 1 ∈ f.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        rw [MvPolynomial.mem_support_iff]; intro hc; exact hm (by rw [hc, zero_mul])
      have hle : (m + Finsupp.single i 1).sum (fun _ c => c) ≤ f.totalDegree := MvPolynomial.le_totalDegree hm'
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hle
      omega
    exact not_lt_of_ge (hmin _ (hall i) hne) hlt
  obtain ⟨c, F, hc0, hF_eq⟩ := clear_denom_mv f
  have hF0 : F ≠ 0 := by
    intro h0; rw [h0, map_zero] at hF_eq
    have hc_ne : MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) ≠ (0 : MvPolynomial (Fin n) GenericField) :=
      fun h => hc0 (IsFractionRing.injective (Polynomial Geom) GenericField ((MvPolynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    exact mul_ne_zero hc_ne hf0 hF_eq.symm
  have hF_deg : F.totalDegree = f.totalDegree := by
    have h1 : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F).totalDegree = F.totalDegree := by
      simp only [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (Polynomial Geom) GenericField)]
    have hc_ne_g : algebraMap (Polynomial Geom) GenericField c ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ GenericField)).mpr hc0
    have h2 : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f).totalDegree = f.totalDegree := by
      have hsupp_eq : (MvPolynomial.C (algebraMap (Polynomial Geom) GenericField c) * f).support = f.support := by
        ext m; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul, hc_ne_g]
      simp only [MvPolynomial.totalDegree, hsupp_eq]
    rw [← h1, hF_eq, h2]
  have hF_div : ∀ m ∈ F.support, ∀ i : Fin n, q ∣ m i := by
    intro m hm i
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hpdF : MvPolynomial.pderiv i F = 0 := by
        apply MvPolynomial.map_injective (algebraMap (Polynomial Geom) GenericField)
          (IsFractionRing.injective _ GenericField)
        rw [map_zero, ← MvPolynomial.pderiv_map, hF_eq, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero,
          add_zero, hpd0 i, smul_zero]
      have hc := congrArg (fun g => g.coeff (m - Finsupp.single i 1)) hpdF
      simp only [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hc
      have hadd : (m - Finsupp.single i 1 : Fin n →₀ ℕ) + Finsupp.single i 1 = m := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hj)]; omega
      rw [hadd] at hc
      have hcoeff0 : ((m i : ℕ) : Polynomial Geom) = 0 := by
        have hmi' : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← Nat.cast_add_one, hmi'] at hc
        exact (mul_eq_zero.mp hc).resolve_left (MvPolynomial.mem_support_iff.mp hm)
      exact (CharP.cast_eq_zero_iff (Polynomial Geom) q (m i)).mp hcoeff0
  let polySlice (r : ℕ) (p0 : Polynomial Geom) : Polynomial Geom :=
    ∑ k ∈ p0.support.filter (fun k => k % q = r), Polynomial.monomial (k / q) (rootPGeom (q := q) (p0.coeff k))
  have hpolySlice_sum (p0 : Polynomial Geom) :
      ∑ r ∈ Finset.range q, Polynomial.X ^ r * (polySlice r p0) ^ q = p0 := by
    have hpow (r : ℕ) : (polySlice r p0) ^ q =
        ∑ k ∈ p0.support.filter (fun k => k % q = r), Polynomial.monomial (k / q * q) (p0.coeff k) := by
      dsimp only [polySlice]
      rw [sum_pow_char_finset]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.monomial_pow, rootPGeom_pow]
    simp_rw [hpow, Finset.mul_sum]
    have hterm (r k : ℕ) (hk : k % q = r) :
        Polynomial.X ^ r * Polynomial.monomial (k / q * q) (p0.coeff k) = Polynomial.monomial k (p0.coeff k) := by
      rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, one_mul]
      have hdm : r + k / q * q = k := by
        have h1 := Nat.div_add_mod k q
        rw [hk, mul_comm q (k / q)] at h1; omega
      rw [hdm]
    have hcongr : ∑ r ∈ Finset.range q, ∑ k ∈ p0.support.filter (fun k => k % q = r),
        Polynomial.X ^ r * Polynomial.monomial (k / q * q) (p0.coeff k) =
        ∑ r ∈ Finset.range q, ∑ k ∈ p0.support.filter (fun k => k % q = r),
          Polynomial.monomial k (p0.coeff k) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k hk =>
        hterm r k (Finset.mem_filter.mp hk).2
    rw [hcongr]
    rw [Finset.sum_fiberwise_of_maps_to (g := fun k => k % q) (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hp.pos))]
    exact p0.as_sum_support.symm
  let A (r : ℕ) : MvPolynomial (Fin n) (Polynomial Geom) :=
    ∑ m ∈ F.support, MvPolynomial.monomial (m.mapRange (· / q) (Nat.zero_div _)) (polySlice r (F.coeff m))
  have hF_split : ∑ r ∈ Finset.range q, MvPolynomial.C (Polynomial.X ^ r) * (A r) ^ q = F := by
    have hApow (r : ℕ) : (A r) ^ q =
        ∑ m ∈ F.support, MvPolynomial.monomial m ((polySlice r (F.coeff m)) ^ q) := by
      dsimp only [A]
      rw [sum_pow_char_finset]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_pow]
      have hm_eq : q • m.mapRange (· / q) (Nat.zero_div _) = m := by
        ext j; change q * (m j / q) = m j; exact Nat.mul_div_cancel' (hF_div m hm j)
      rw [hm_eq]
    simp_rw [hApow, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [F.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [MvPolynomial.C_mul_monomial]
    have hms : (∑ r ∈ Finset.range q, MvPolynomial.monomial m (Polynomial.X ^ r * polySlice r (F.coeff m) ^ q)) =
        MvPolynomial.monomial m (∑ r ∈ Finset.range q, Polynomial.X ^ r * polySlice r (F.coeff m) ^ q) :=
      (map_sum (MvPolynomial.monomial m) _ _).symm
    rw [hms, hpolySlice_sum]
  let aE (r : ℕ) : E := ev (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r))
  have hsumE : ∑ r ∈ Finset.range q, (algebraMap GenericField E xGen) ^ r * (aE r) ^ q = 0 := by
    have h1 : ev (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) F) = 0 := by
      rw [hF_eq, map_mul, (hker f).mpr hfQ, mul_zero]
    rw [← hF_split, map_sum, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, MvPolynomial.map_C]
    have hX : ev (MvPolynomial.C ((algebraMap (Polynomial Geom) GenericField) (Polynomial.X ^ r))) =
        (algebraMap GenericField E xGen) ^ r := by
      rw [map_pow, map_pow, map_pow]; congr 1; exact ev.commutes xGen
    rw [hX, map_pow, map_pow]
  let Ep : Subfield E := (frobenius E q).fieldRange
  haveI : CharP Ep q := (RingHom.charP_iff_charP Ep.subtype q).mpr inferInstance
  let xE : E := algebraMap GenericField E xGen
  let xEp : Ep := ⟨xE ^ q, ⟨xE, rfl⟩⟩
  have hxEp_not : ∀ u : Ep, u ^ q ≠ xEp := by
    rintro ⟨_, ⟨v, rfl⟩⟩ hu
    have h1 : (v ^ q) ^ q = xE ^ q := congrArg Subtype.val hu
    exact hnp v (frobenius_inj E q h1)
  have hirr_Ep : Irreducible (Polynomial.X ^ q - Polynomial.C xEp : Polynomial Ep) :=
    xPow_sub_C_irreducible (q := q) hxEp_not
  let qEp : Polynomial Ep := ∑ r ∈ Finset.range q, Polynomial.monomial r ⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩
  have hqEp_eval : Polynomial.aeval xE qEp = 0 := by
    dsimp only [qEp]
    rw [map_sum]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans hsumE
    rw [Polynomial.aeval_monomial, mul_comm]; rfl
  have hqEp_zero : qEp = 0 := by
    by_contra hne
    have hmp : minpoly Ep xE = Polynomial.X ^ q - Polynomial.C xEp := by
      have hmon : (Polynomial.X ^ q - Polynomial.C xEp : Polynomial Ep).Monic :=
        Polynomial.monic_X_pow_sub (Polynomial.degree_C_le.trans_lt (by exact_mod_cast hp.pos))
      have haev : Polynomial.aeval xE (Polynomial.X ^ q - Polynomial.C xEp) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        exact sub_self (xE ^ q)
      exact (minpoly.eq_of_irreducible_of_monic hirr_Ep haev hmon).symm
    have hdvd : minpoly Ep xE ∣ qEp := minpoly.dvd Ep xE hqEp_eval
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [hmp, Polynomial.natDegree_X_pow_sub_C] at hle
    have hlt : qEp.natDegree < q := by
      dsimp only [qEp]
      have hle' : (∑ r ∈ Finset.range q,
          Polynomial.monomial r (⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩ : Ep)).natDegree ≤ q - 1 :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr =>
          (Polynomial.natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hr))
      have := hp.pos; omega
    omega
  have hex_r : ∃ r ∈ Finset.range q, A r ≠ 0 := by
    by_contra hall0; push_neg at hall0
    apply hF0; rw [← hF_split]
    exact Finset.sum_eq_zero fun r hr => by rw [hall0 r hr, zero_pow hp.ne_zero, mul_zero]
  obtain ⟨r, hr, hAr0⟩ := hex_r
  have haE0 : aE r = 0 := by
    have hc0 := congrArg (fun g : Polynomial Ep => g.coeff r) hqEp_zero
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc0
    rw [Finset.sum_eq_single r] at hc0
    · rw [Polynomial.coeff_monomial] at hc0
      have h1 : (if r = r then (⟨(aE r) ^ q, ⟨aE r, rfl⟩⟩ : Ep) else 0) = 0 := by
        simpa [Finsupp.single_apply] using hc0
      rw [if_pos rfl] at h1
      have hpow0 : (aE r) ^ q = 0 := congrArg Subtype.val h1
      exact eq_zero_of_pow_eq_zero hpow0
    · intro r' _ hr'
      rw [Polynomial.coeff_monomial]; simp [Finsupp.single_apply, hr']
    · intro hnot; exact absurd hr hnot
  have hAr_inQ : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r) ∈ Q :=
    (hker _).mp haE0
  have hAr_ne : MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r) ≠ 0 :=
    fun h => hAr0 (MvPolynomial.map_injective _ (IsFractionRing.injective _ GenericField) (h.trans (map_zero _).symm))
  have hAr_deg : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r)).totalDegree < f.totalDegree := by
    have hmap_td : (MvPolynomial.map (algebraMap (Polynomial Geom) GenericField) (A r)).totalDegree = (A r).totalDegree := by
      simp only [MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ (IsFractionRing.injective _ GenericField)]
    rw [hmap_td, ← hF_deg]
    rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (hF_deg ▸ hf_deg_pos)]
    intro u hu
    have hex_m : ∃ m ∈ F.support, m.mapRange (· / q) (Nat.zero_div _) = u := by
      by_contra hno; push_neg at hno
      apply MvPolynomial.mem_support_iff.mp hu
      dsimp only [A]; rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun m hm => by rw [MvPolynomial.coeff_monomial, if_neg (hno m hm)]
    obtain ⟨m, hmF, rfl⟩ := hex_m
    have hm_le : m.sum (fun _ a => a) ≤ F.totalDegree := MvPolynomial.le_totalDegree hmF
    have hsum_eq : (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * q = m.sum (fun _ a => a) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.mapRange_apply]
      exact Nat.div_mul_cancel (hF_div m hmF i)
    have hp2 : 2 ≤ q := hp.two_le
    have hFpos : 0 < F.totalDegree := hF_deg ▸ hf_deg_pos
    have hmul_le : (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * 2 ≤
        (m.mapRange (· / q) (Nat.zero_div _)).sum (fun _ a => a) * q := Nat.mul_le_mul_left _ hp2
    omega
  exact not_lt_of_ge (hmin _ hAr_inQ hAr_ne) hAr_deg

/-- Local Hasse vanishing lemma (cloned from `Jet4_HasseOrder.local_mem_pow_of_hasse` for any `[Algebra.FormallySmooth k (ResidueField A)]`). -/
private theorem local_mem_pow_of_hasse_gen {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    {n : ℕ} (loc : MvPolynomial (Fin n) k →ₐ[k] A) (F : MvPolynomial (Fin n) k) (d : ℕ)
    (h : ∀ α : Fin n →₀ ℕ, multiOrder α < d → loc (hasseDeriv α F) ∈ IsLocalRing.maximalIdeal A) :
    loc F ∈ IsLocalRing.maximalIdeal A ^ d := by
  classical
  by_cases hd : d = 0
  · simp [hd, Ideal.one_eq_top]
  let m := IsLocalRing.maximalIdeal A
  have hm : m ^ d ≤ m := Ideal.pow_le_self hd
  let ρ : (A ⧸ m ^ d) →ₐ[k] IsLocalRing.ResidueField A := Ideal.Quotient.factorₐ k hm
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hm
  have hJ : RingHom.ker ρ.toRingHom ^ d = ⊥ := by
    change (RingHom.ker (Ideal.Quotient.factor hm)) ^ d = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
  let φ := (Ideal.Quotient.mkₐ k (m ^ d)).comp loc
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let J := RingHom.ker ρ.toRingHom
  have hnil : IsNilpotent J := ⟨d, hJ⟩
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (IsLocalRing.ResidueField A)) ρ hρ hnil
  have hs (x : IsLocalRing.ResidueField A) : ρ (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) ρ hρ hnil x
  let r := ρ.comp φ
  let t (i : Fin n) : A ⧸ m ^ d := φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))
  have ht (i : Fin n) : t i ∈ J := by
    change ρ (φ (MvPolynomial.X i) - s (r (MvPolynomial.X i))) = 0
    rw [map_sub, hs]
    exact sub_self (r (MvPolynomial.X i))
  let ev : MvPolynomial (Fin n) (MvPolynomial (Fin n) k) →+* A ⧸ m ^ d :=
    MvPolynomial.eval₂Hom (s.toRingHom.comp r.toRingHom) t
  have heval : ev.comp (Koala6978.Jet4.AlgGeo.taylorAlgHom n k).toRingHom = φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ev (Koala6978.Jet4.AlgGeo.taylorAlgHom n k (MvPolynomial.C c)) = φ (MvPolynomial.C c)
      have htc : Koala6978.Jet4.AlgGeo.taylorAlgHom n k (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        simp [Koala6978.Jet4.AlgGeo.taylorAlgHom]
      rw [htc]
      simp only [ev, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, r.commutes, s.commutes, φ.commutes]
    · intro i; simp [ev, Koala6978.Jet4.AlgGeo.taylorAlgHom, t]
  have hzero : ev (Koala6978.Jet4.AlgGeo.taylorAlgHom n k F) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum (Koala6978.Jet4.AlgGeo.taylorAlgHom n k F), map_sum]
    apply Finset.sum_eq_zero
    intro α _
    have he : ev (MvPolynomial.monomial α ((Koala6978.Jet4.AlgGeo.taylorAlgHom n k F).coeff α)) =
        s (r ((Koala6978.Jet4.AlgGeo.taylorAlgHom n k F).coeff α)) * (α.prod fun i c => t i ^ c) :=
      MvPolynomial.eval₂Hom_monomial _ _ _ _
    rw [he]
    by_cases hα : multiOrder α < d
    · have hr : r (hasseDeriv α F) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (h α hα)
      rw [taylorAlgHom_apply_coeff, hr, map_zero, zero_mul]
    · have hprod0 : (α.prod fun i c => t i ^ c) = 0 := by
        apply Ideal.mem_bot.mp
        rw [← hJ]
        apply Ideal.pow_le_pow_right (le_of_not_gt hα)
        have hp := Ideal.prod_mem_prod (s := α.support)
          (I := fun i => J ^ α i) (x := fun i => t i ^ α i)
          (fun i _ => Ideal.pow_mem_pow (ht i) (α i))
        rwa [Finset.prod_pow_eq_pow_sum] at hp
      rw [hprod0, mul_zero]
  exact (RingHom.congr_fun heval F).symm.trans hzero

/-- Clear denominators of a univariate polynomial over `FractionRing R`. -/
private lemma clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (d : R), d ≠ 0 ∧ ∃ q : Polynomial R,
      q.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) d) * p := by
  classical
  let ι := algebraMap R (FractionRing R)
  have hex : ∀ n : ℕ, ∃ a b : R, b ≠ 0 ∧ ι b * p.coeff n = ι a := fun n => by
    obtain ⟨⟨a, b, hb⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (p.coeff n)
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp hb, by rw [mul_comm]; exact h⟩
  choose num den hden0 hden_eq using hex
  let d : R := ∏ n ∈ p.support, den n
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hden0 n
  let q : Polynomial R := ∑ n ∈ p.support,
    Polynomial.monomial n ((∏ m ∈ p.support.erase n, den m) * num n)
  refine ⟨d, hd0, q, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hn : n ∈ p.support
  · have hq_n : q.coeff n = (∏ m ∈ p.support.erase n, den m) * num n := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn; simp [hmn]
      · intro h; exact absurd hn h
    rw [hq_n, map_mul]
    have hd_split : d = (∏ m ∈ p.support.erase n, den m) * den n := by
      rw [mul_comm]; exact (Finset.mul_prod_erase p.support den hn).symm
    rw [hd_split, map_mul, mul_assoc, hden_eq n]
  · have hp0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    have hq0 : q.coeff n = 0 := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      exact Finset.sum_eq_zero fun m hm => Finsupp.single_eq_of_ne (fun (h : n = m) => hn (h ▸ hm))
    rw [hp0, hq0, map_zero, mul_zero]

/-- In `R[X]` (with `R` a domain), any prime ideal `Q` with `Q ∩ R = ⊥` has `Q.height ≤ 1`. -/
private lemma height_le_one_of_comap_C_eq_bot {R : Type*} [CommRing R] [IsDomain R]
    (Q : Ideal (Polynomial R)) [hQ : Q.IsPrime] (hQcomap : Q.comap Polynomial.C = ⊥) :
    Q.height ≤ 1 := by
  classical
  let K := FractionRing R
  let ι := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let locR : Polynomial R →+* Polynomial K := Polynomial.mapRingHom ι
  have hloc_inj : Function.Injective locR := Polynomial.map_injective ι hι_inj
  suffices hno : ∀ I : Ideal (Polynomial R), I.IsPrime → I < Q → I = ⊥ by
    by_contra hgt
    have hlt1 : (1 : ℕ∞) < Q.height := lt_of_not_ge hgt
    rw [PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩, Order.height] at hlt1
    obtain ⟨s, hs⟩ := lt_iSup_iff.mp hlt1
    obtain ⟨hslast, hlen⟩ := lt_iSup_iff.mp hs
    have hlen2 : 2 ≤ s.length := by
      have h1 : (1 : ℕ) < s.length := by exact_mod_cast hlen
      omega
    let I := (s ⟨1, by omega⟩).asIdeal
    have hIprime : I.IsPrime := (s ⟨1, by omega⟩).isPrime
    have h0ltI : (s ⟨0, by omega⟩).asIdeal < I :=
      s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ from by simp [Fin.lt_def])
    have hIltQ : I < Q := by
      have h1 : (⟨1, by omega⟩ : Fin (s.length + 1)) < Fin.last s.length := by
        simp [Fin.lt_def]; omega
      exact lt_of_lt_of_le (s.strictMono h1) hslast
    have hIbot := hno I hIprime hIltQ
    rw [hIbot] at h0ltI
    exact not_lt_bot h0ltI
  intro I hIprime hIlt
  by_contra hIne
  haveI : I.IsPrime := hIprime
  have hIcomap : I.comap Polynomial.C = ⊥ :=
    le_bot_iff.mp (hQcomap ▸ Ideal.comap_mono hIlt.le)
  have hex_I : ∃ d : ℕ, ∃ f : Polynomial R, f ∈ I ∧ f ≠ 0 ∧ f.natDegree = d := by
    obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIne
    exact ⟨f.natDegree, f, hfI, hf0, rfl⟩
  obtain ⟨f, hfI, hf0, hfd⟩ := Nat.find_spec hex_I
  have hfmin : ∀ h ∈ I, h ≠ 0 → f.natDegree ≤ h.natDegree := fun h hhI hh0 =>
    hfd.symm ▸ Nat.find_min' hex_I ⟨h, hhI, hh0, rfl⟩
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra h0; push_neg at h0
    have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
    have hcI : f.coeff 0 ∈ I.comap Polynomial.C := by rwa [Ideal.mem_comap, ← hC]
    have hc0 : f.coeff 0 = 0 := Ideal.mem_bot.mp (hIcomap ▸ hcI)
    exact hf0 (by rw [hC, hc0, map_zero])
  -- Pick `g ∈ Q \ I`!
  have hg_ex : ∃ g ∈ Q, g ∉ I := by
    by_contra hno; push_neg at hno
    exact hIlt.ne (le_antisymm hIlt.le hno)
  obtain ⟨g, hgQ, hgI⟩ := hg_ex
  -- `locR f` is nonzero and `d_gcd := EuclideanDomain.gcd (locR f) (locR g)` divides `locR f` in `K[X]`!
  have hlocf_ne : locR f ≠ 0 := fun h => hf0 (hloc_inj (h.trans (map_zero locR).symm))
  have hlocf_deg : (locR f).natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj f
  let d_gcd : Polynomial K := EuclideanDomain.gcd (locR f) (locR g)
  have hdvd_f : d_gcd ∣ locR f := EuclideanDomain.gcd_dvd_left _ _
  have hdvd_g : d_gcd ∣ locR g := EuclideanDomain.gcd_dvd_right _ _
  have hdgcd_ne : d_gcd ≠ 0 := fun h => hlocf_ne (zero_dvd_iff.mp (h ▸ hdvd_f))
  obtain ⟨q_K, hq_K⟩ := hdvd_f
  have hqK_ne : q_K ≠ 0 := fun h => hlocf_ne (by rw [hq_K, h, mul_zero])
  have hdeg_add : d_gcd.natDegree + q_K.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_mul hdgcd_ne hqK_ne, ← hq_K, hlocf_deg]
  by_cases hd0 : d_gcd.natDegree = 0
  · -- `d_gcd` is a nonzero constant in `K[X]` → Bézout gives `C d = a * f + b * g ∈ Q`!
    have hdC : d_gcd = Polynomial.C (d_gcd.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : d_gcd.coeff 0 ≠ 0 := fun h => hdgcd_ne (by rw [hdC, h, map_zero])
    let a_K := Polynomial.C (d_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdA (locR f) (locR g)
    let b_K := Polynomial.C (d_gcd.coeff 0)⁻¹ * EuclideanDomain.gcdB (locR f) (locR g)
    have hbez : a_K * locR f + b_K * locR g = 1 := by
      have h1 := EuclideanDomain.gcd_eq_gcd_ab (locR f) (locR g)
      calc a_K * locR f + b_K * locR g
          = Polynomial.C (d_gcd.coeff 0)⁻¹ * (locR f * EuclideanDomain.gcdA (locR f) (locR g) +
              locR g * EuclideanDomain.gcdB (locR f) (locR g)) := by ring
        _ = Polynomial.C (d_gcd.coeff 0)⁻¹ * d_gcd := by rw [← h1]
        _ = Polynomial.C ((d_gcd.coeff 0)⁻¹ * d_gcd.coeff 0) := by
            conv_lhs => arg 2; rw [hdC]
            rw [← Polynomial.C_mul]
        _ = 1 := by rw [inv_mul_cancel₀ hc0, map_one]
    obtain ⟨d₁, hd₁0, a, ha⟩ := clear_denom_poly a_K
    obtain ⟨d₂, hd₂0, b, hb⟩ := clear_denom_poly b_K
    have hd12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁0 hd₂0
    have heq_loc : locR (Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g) =
        locR (Polynomial.C (d₁ * d₂)) := by
      change (Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g).map ι = (Polynomial.C (d₁ * d₂)).map ι
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_C, ha, hb, map_mul]
      calc Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * a_K) * f.map ι +
            Polynomial.C (ι d₁) * (Polynomial.C (ι d₂) * b_K) * g.map ι
          = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (a_K * locR f + b_K * locR g) := by
            change _ = Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (a_K * f.map ι + b_K * g.map ι); ring
        _ = Polynomial.C (ι d₁ * ι d₂) := by rw [hbez, mul_one, ← map_mul]
    have heq : Polynomial.C (d₁ * d₂) = Polynomial.C d₂ * a * f + Polynomial.C d₁ * b * g :=
      (hloc_inj heq_loc).symm
    have hmemQ : Polynomial.C (d₁ * d₂) ∈ Q := by
      rw [heq]; exact Q.add_mem (Q.mul_mem_left _ (hIlt.le hfI)) (Q.mul_mem_left _ hgQ)
    exact hd12 (Ideal.mem_bot.mp (hQcomap ▸ hmemQ))
  · -- `0 < d_gcd.natDegree`! Either `q_K.natDegree = 0` (`locR f ∣ locR g` → `g ∈ I`!) or `0 < q_K.natDegree` (splits `f` in `I`!).
    by_cases hq0 : q_K.natDegree = 0
    · have hqC : q_K = Polynomial.C (q_K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hqc0 : q_K.coeff 0 ≠ 0 := fun h => hqK_ne (by rw [hqC, h, map_zero])
      obtain ⟨r_K, hr_K⟩ := hdvd_g
      let t_K := Polynomial.C (q_K.coeff 0)⁻¹ * r_K
      have hmul_g : locR g = locR f * t_K := by
        rw [hr_K, hq_K, hqC]
        calc d_gcd * r_K = d_gcd * (Polynomial.C (q_K.coeff 0) * Polynomial.C (q_K.coeff 0)⁻¹) * r_K := by
              rw [← Polynomial.C_mul, mul_inv_cancel₀ hqc0, map_one, mul_one]
          _ = d_gcd * Polynomial.C (q_K.coeff 0) * t_K := by simp only [t_K]; ring
      obtain ⟨d, hd0', t, ht⟩ := clear_denom_poly t_K
      have heq_loc : locR (Polynomial.C d * g) = locR (f * t) := by
        change (Polynomial.C d * g).map ι = (f * t).map ι
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, ht]
        have hg_eq : g.map ι = f.map ι * t_K := hmul_g
        rw [hg_eq]; ring
      have hCg : Polynomial.C d * g ∈ I := by
        rw [hloc_inj heq_loc]; exact I.mul_mem_right _ hfI
      rcases hIprime.mem_or_mem hCg with hCd | hg_in
      · exact hd0' (Ideal.mem_bot.mp (hIcomap ▸ hCd))
      · exact hgI hg_in
    · -- Both `d_gcd.natDegree > 0` and `q_K.natDegree > 0` → split `f` into two smaller-degree factors, contradicting `hfmin`!
      obtain ⟨d₁, hd₁0, u, hu⟩ := clear_denom_poly d_gcd
      obtain ⟨d₂, hd₂0, v, hv⟩ := clear_denom_poly q_K
      have heq_loc : locR (u * v) = locR (Polynomial.C (d₁ * d₂) * f) := by
        change (u * v).map ι = (Polynomial.C (d₁ * d₂) * f).map ι
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hu, hv, map_mul]
        have hf_eq : f.map ι = d_gcd * q_K := hq_K
        rw [hf_eq, map_mul]; ring
      have huvI : u * v ∈ I := by
        rw [hloc_inj heq_loc]; exact I.mul_mem_left _ hfI
      have hu_ne : u ≠ 0 := fun h => by
        have h0 : Polynomial.C (ι d₁) * d_gcd = 0 := by rw [← hu, h, Polynomial.map_zero]
        rcases mul_eq_zero.mp h0 with hC | hd
        · exact hd₁0 (hι_inj (by rw [map_zero]; exact Polynomial.C_eq_zero.mp hC))
        · exact hdgcd_ne hd
      have hv_ne : v ≠ 0 := fun h => by
        have h0 : Polynomial.C (ι d₂) * q_K = 0 := by rw [← hv, h, Polynomial.map_zero]
        rcases mul_eq_zero.mp h0 with hC | hq
        · exact hd₂0 (hι_inj (by rw [map_zero]; exact Polynomial.C_eq_zero.mp hC))
        · exact hqK_ne hq
      have hu_deg : u.natDegree = d_gcd.natDegree := by
        have h1 : (u.map ι).natDegree = u.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj u
        rw [← h1, hu, Polynomial.natDegree_C_mul (fun h => hd₁0 (hι_inj (h.trans (map_zero ι).symm)))]
      have hv_deg : v.natDegree = q_K.natDegree := by
        have h1 : (v.map ι).natDegree = v.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj v
        rw [← h1, hv, Polynomial.natDegree_C_mul (fun h => hd₂0 (hι_inj (h.trans (map_zero ι).symm)))]
      rcases hIprime.mem_or_mem huvI with huI | hvI
      · have := hfmin u huI hu_ne; omega
      · have := hfmin v hvI hv_ne; omega

/-- If `Q : Ideal (Polynomial R)` is prime and `∃ f ∈ Q, f.derivative ∉ Q`, then
    `(Q.comap Polynomial.C).height + 1 ≤ Q.height`. -/
private lemma height_comap_C_add_one_le {R : Type*} [CommRing R]
    (Q : Ideal (Polynomial R)) [hQ : Q.IsPrime]
    (f : Polynomial R) (hfQ : f ∈ Q) (hfd : f.derivative ∉ Q) :
    (Q.comap Polynomial.C).height + 1 ≤ Q.height := by
  classical
  let liftP (J : Ideal R) : Ideal (Polynomial R) :=
    RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk J))
  have hlift_mem (J : Ideal R) (p : Polynomial R) :
      p ∈ liftP J ↔ ∀ n, p.coeff n ∈ J := by
    change Polynomial.map (Ideal.Quotient.mk J) p = 0 ↔ ∀ n, p.coeff n ∈ J
    rw [Polynomial.ext_iff]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hlift_prime (J : Ideal R) [J.IsPrime] : (liftP J).IsPrime := by
    haveI : IsDomain (R ⧸ J) := Ideal.Quotient.isDomain J
    exact RingHom.ker_isPrime _
  have hlift_strict {J₁ J₂ : Ideal R} (hlt : J₁ < J₂) : liftP J₁ < liftP J₂ := by
    refine lt_of_le_of_ne (fun p hp => (hlift_mem J₂ p).mpr fun n => hlt.le ((hlift_mem J₁ p).mp hp n)) ?_
    intro heq
    have hex : ∃ x ∈ J₂, x ∉ J₁ := by
      by_contra h; push_neg at h; exact hlt.ne (le_antisymm hlt.le h)
    obtain ⟨x, hx2, hx1⟩ := hex
    have hCx2 : Polynomial.C x ∈ liftP J₂ := (hlift_mem J₂ _).mpr fun n => by
      cases n with
      | zero => simpa using hx2
      | succ k => simp
    have hCx1 : Polynomial.C x ∈ liftP J₁ := heq ▸ hCx2
    exact hx1 (by simpa using (hlift_mem J₁ _).mp hCx1 0)
  have hlift_le_Q : liftP (Q.comap Polynomial.C) ≤ Q := by
    intro p hp
    rw [p.as_sum_support_C_mul_X_pow]
    refine Q.sum_mem fun n _ => Q.mul_mem_right _ ?_
    exact (hlift_mem _ p).mp hp n
  have hlift_lt_Q : liftP (Q.comap Polynomial.C) < Q := by
    refine lt_of_le_of_ne hlift_le_Q fun heq => hfd ?_
    have hf_in : f ∈ liftP (Q.comap Polynomial.C) := heq.symm ▸ hfQ
    refine hlift_le_Q ((hlift_mem _ f.derivative).mpr fun n => ?_)
    rw [Polynomial.coeff_derivative]
    exact (Q.comap Polynomial.C).mul_mem_right _ ((hlift_mem _ f).mp hf_in (n + 1))
  -- Lift an `LTSeries` achieving `(Q.comap C).height` (or any finite chain if `height = ⊤`)!
  haveI : (Q.comap Polynomial.C).IsPrime := Ideal.comap_isPrime Polynomial.C Q
  have hchain (l : LTSeries (PrimeSpectrum R))
      (hl : l.last.asIdeal ≤ Q.comap Polynomial.C) :
      (l.length : ℕ∞) + 1 ≤ Q.height := by
    let l' : LTSeries (PrimeSpectrum (Polynomial R)) :=
      { length := l.length + 1
        toFun := fun i =>
          if h : (i : ℕ) ≤ l.length then
            ⟨liftP (l ⟨i, Nat.lt_succ_of_le h⟩).asIdeal,
              @hlift_prime _ (l ⟨i, Nat.lt_succ_of_le h⟩).isPrime⟩
          else ⟨Q, hQ⟩
        step := fun i => by
          have hi : (i : ℕ) ≤ l.length := Nat.le_of_lt_succ i.isLt
          have hl_step : (if h : (i : ℕ) ≤ l.length then
              (⟨liftP (l ⟨i, Nat.lt_succ_of_le h⟩).asIdeal,
                @hlift_prime _ (l ⟨i, Nat.lt_succ_of_le h⟩).isPrime⟩ : PrimeSpectrum (Polynomial R))
            else ⟨Q, hQ⟩) <
            (if h : (i : ℕ) + 1 ≤ l.length then
              (⟨liftP (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le h⟩).asIdeal,
                @hlift_prime _ (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le h⟩).isPrime⟩ : PrimeSpectrum (Polynomial R))
            else ⟨Q, hQ⟩) := by
            rw [dif_pos hi]
            by_cases hi1 : (i : ℕ) + 1 ≤ l.length
            · rw [dif_pos hi1]
              have hstep : (l ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩).asIdeal < (l ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi1⟩).asIdeal :=
                l.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (i : ℕ)))
              exact hlift_strict hstep
            · rw [dif_neg hi1]
              have hieq : (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (l.length + 1)) = Fin.last l.length := by
                ext; simp; omega
              change liftP (l ⟨i, Nat.lt_succ_of_le hi⟩).asIdeal < Q
              rw [hieq]
              have hle_lift : liftP l.last.asIdeal ≤ liftP (Q.comap Polynomial.C) :=
                fun p hp => (hlift_mem _ p).mpr fun n => hl ((hlift_mem _ p).mp hp n)
              exact lt_of_le_of_lt hle_lift hlift_lt_Q
          exact hl_step }
    have hl'_last : l'.last = ⟨Q, hQ⟩ := by
      apply PrimeSpectrum.ext; change (l' (Fin.last (l.length + 1))).asIdeal = Q; simp [l']
    rw [PrimeSpectrum.height_eq_orderHeight ⟨Q, hQ⟩]
    exact Order.length_le_height (x := (⟨Q, hQ⟩ : PrimeSpectrum (Polynomial R))) hl'_last.le
  by_contra hlt
  have hQlt : Q.height < (Q.comap Polynomial.C).height + 1 := lt_of_not_ge hlt
  have hQfin : Q.height ≠ ⊤ := ne_top_of_lt hQlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hQfin
  rw [← hk] at hQlt
  have hQ1 : (1 : ℕ∞) ≤ Q.height := by
    have := hchain (RelSeries.singleton _ ⟨Q.comap Polynomial.C, inferInstance⟩) le_rfl
    simpa using this
  have hk_pos : 1 ≤ k := by rw [← hk] at hQ1; exact_mod_cast hQ1
  have hsub_lt : ((k - 1 : ℕ) : ℕ∞) < (Q.comap Polynomial.C).height := by
    cases h : (Q.comap Polynomial.C).height with
    | top => exact ENat.natCast_lt_top (k - 1)
    | coe m =>
      rw [h] at hQlt
      have : k < m + 1 := by exact_mod_cast hQlt
      have : k - 1 < m := by omega
      exact_mod_cast this
  rw [PrimeSpectrum.height_eq_orderHeight ⟨Q.comap Polynomial.C, inferInstance⟩, Order.height] at hsub_lt
  obtain ⟨l, hl⟩ := lt_iSup_iff.mp hsub_lt
  obtain ⟨hl_le, hlen⟩ := lt_iSup_iff.mp hl
  have hge := hchain l hl_le
  rw [← hk] at hge
  have h1 : k - 1 < l.length := by exact_mod_cast hlen
  have h2 : l.length + 1 ≤ k := by exact_mod_cast hge
  omega

/-- Relating `MvPolynomial.pderiv i` to `Polynomial.derivative` under `optionEquivLeft ∘ renameEquiv eIso`. -/
private lemma optionEquivLeft_rename_pderiv {k : Type*} [CommRing k] {n : ℕ}
    (i : Fin (n + 1)) (eIso : Fin (n + 1) ≃ Option (Fin n)) (he : eIso i = none)
    (f : MvPolynomial (Fin (n + 1)) k) :
    ((MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))) (MvPolynomial.pderiv i f) =
      (((MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))) f).derivative := by
  set eqv : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
    (MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n)) with heqv_def
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, show eqv (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by
      simp [heqv_def], Polynomial.derivative_C]
  | add a b iha ihb => rw [map_add, map_add, map_add, Polynomial.derivative_add, iha, ihb]
  | mul_X a j ih =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, ih,
      map_mul, Polynomial.derivative_mul]
    have hX_der : eqv (MvPolynomial.pderiv i (MvPolynomial.X j)) = (eqv (MvPolynomial.X j)).derivative := by
      by_cases hji : j = i
      · subst hji
        rw [MvPolynomial.pderiv_X_self, map_one]
        have hX : eqv (MvPolynomial.X j) = Polynomial.X := by simp [heqv_def, he]
        rw [hX, Polynomial.derivative_X]
      · rw [MvPolynomial.pderiv_X_of_ne hji, map_zero]
        have hne_none : eIso j ≠ none := fun h => hji (eIso.injective (h.trans he.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne_none
        have hX : eqv (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X m) := by simp [heqv_def, hm]
        rw [hX, Polynomial.derivative_C]
    rw [hX_der]; ring

/-- If `x : E` is a simple root of a polynomial `p : Polynomial F` (`aeval x p = 0` and
    `aeval x p.derivative ≠ 0`), then `IsSeparable F x`. -/
private lemma isSeparable_of_aeval_deriv_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x : E) (p : Polynomial F) (hroot : Polynomial.aeval x p = 0)
    (hderiv : Polynomial.aeval x p.derivative ≠ 0) :
    IsSeparable F x := by
  have hp0 : p ≠ 0 := fun h => hderiv (by rw [h, Polynomial.derivative_zero, map_zero])
  have hx_int : IsIntegral F x := IsAlgebraic.isIntegral ⟨p, hp0, hroot⟩
  obtain ⟨q, hq⟩ := minpoly.dvd F x hroot
  have hmd_ne : (minpoly F x).derivative ≠ 0 := by
    intro h0
    have h1 : p.derivative = (minpoly F x).derivative * q + minpoly F x * q.derivative := by
      rw [hq, Polynomial.derivative_mul]
    rw [h1, h0, zero_mul, zero_add, map_mul, minpoly.aeval F x, zero_mul] at hderiv
    exact hderiv rfl
  have hirr : Irreducible (minpoly F x) := minpoly.irreducible hx_int
  have hdeg_lt : (minpoly F x).derivative.natDegree < (minpoly F x).natDegree := by
    have hpos : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx_int
    exact (Polynomial.natDegree_derivative_le _).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  -- `g := gcd (minpoly F x) (minpoly F x).derivative` divides `minpoly F x` (irreducible) and has `deg < deg (minpoly F x)`!
  let m := minpoly F x
  let g := EuclideanDomain.gcd m m.derivative
  have hg_dvd_m : g ∣ m := EuclideanDomain.gcd_dvd_left m m.derivative
  have hg_dvd_d : g ∣ m.derivative := EuclideanDomain.gcd_dvd_right m m.derivative
  have hg_unit : IsUnit g := by
    obtain ⟨k, hk⟩ := hg_dvd_m
    rcases hirr.isUnit_or_isUnit hk with hu | hu
    · exact hu
    · exfalso
      obtain ⟨u, rfl⟩ := hu
      have hm_dvd_d : m ∣ m.derivative := by
        have hmg : m ∣ g := ⟨u⁻¹.val, by rw [hk, mul_assoc]; simp⟩
        exact hmg.trans hg_dvd_d
      have hle := Polynomial.natDegree_le_of_dvd hm_dvd_d hmd_ne
      exact not_lt_of_ge hle hdeg_lt
  obtain ⟨u, hu⟩ := hg_unit
  change Polynomial.Separable m
  refine ⟨u⁻¹.val * EuclideanDomain.gcdA m m.derivative, u⁻¹.val * EuclideanDomain.gcdB m m.derivative, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab m m.derivative
  calc (u⁻¹.val * EuclideanDomain.gcdA m m.derivative) * m +
        (u⁻¹.val * EuclideanDomain.gcdB m m.derivative) * m.derivative
      = u⁻¹.val * (m * EuclideanDomain.gcdA m m.derivative +
          m.derivative * EuclideanDomain.gcdB m m.derivative) := by ring
    _ = u⁻¹.val * g := by rw [← hbez]
    _ = u⁻¹.val * u.val := by rw [hu]
    _ = 1 := by exact_mod_cast Units.inv_mul u

/-- Abstract helper: if `E` is generated as a field over `k` by `ev (X i)` (`i : Fin 4`),
    where `ev (X (σ (τ a)))` (`a : Fin 2`) are algebraically independent over `k`,
    `ev (X (σ j₂))` is separable over `k(v)` via `f₂`, and `ev (X i₁)` is separable over `k(v, α₂)` via `f₁`,
    then `Algebra.FormallySmooth k E`. -/
private lemma formallySmooth_of_two_separable_steps
    {k E : Type*} [Field k] [Field E] [Algebra k E]
    (ev : MvPolynomial (Fin 4) k →ₐ[k] E)
    (hgen : ∀ x : E, ∃ g s : MvPolynomial (Fin 4) k, ev s ≠ 0 ∧ x = ev g / ev s)
    (i₁ : Fin 4) (eIso₁ : Fin 4 ≃ Option (Fin 3))
    (heIso₁_none : eIso₁ i₁ = none)
    (heIso₁_some : ∀ m : Fin 3, eIso₁ (i₁.succAbove m) = some m)
    (j₂ : Fin 3) (eIso₂ : Fin 3 ≃ Option (Fin 2))
    (heIso₂_none : eIso₂ j₂ = none)
    (heIso₂_some : ∀ a : Fin 2, eIso₂ (j₂.succAbove a) = some a)
    (hv_indep : AlgebraicIndependent k (fun a : Fin 2 => ev (MvPolynomial.X (i₁.succAbove (j₂.succAbove a)))))
    (f₁ : MvPolynomial (Fin 4) k) (hf₁0 : ev f₁ = 0) (hf₁d : ev (MvPolynomial.pderiv i₁ f₁) ≠ 0)
    (f₂ : MvPolynomial (Fin 3) k)
    (hf₂0 : ev (MvPolynomial.rename i₁.succAbove f₂) = 0)
    (hf₂d : ev (MvPolynomial.rename i₁.succAbove (MvPolynomial.pderiv j₂ f₂)) ≠ 0) :
    Algebra.FormallySmooth k E := by
  classical
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let renσ : MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 4) k := MvPolynomial.rename σ
  let renτ : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 3) k := MvPolynomial.rename τ
  let ev₃ : MvPolynomial (Fin 3) k →ₐ[k] E := ev.comp renσ
  let eqv₁ : MvPolynomial (Fin 4) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 3) k) :=
    (MvPolynomial.renameEquiv k eIso₁).trans (MvPolynomial.optionEquivLeft k (Fin 3))
  let eqv₂ : MvPolynomial (Fin 3) k ≃ₐ[k] Polynomial (MvPolynomial (Fin 2) k) :=
    (MvPolynomial.renameEquiv k eIso₂).trans (MvPolynomial.optionEquivLeft k (Fin 2))
  let v : Fin 2 → E := fun a => ev (MvPolynomial.X (σ (τ a)))
  let K₂ : IntermediateField k E := IntermediateField.adjoin k (Set.range v)
  let α₂ : E := ev (MvPolynomial.X (σ j₂))
  let α₁ : E := ev (MvPolynomial.X i₁)
  -- 5a: `IsSeparable K₂ α₂` via `eqv₂ f₂`
  let ev₂_K₂ : MvPolynomial (Fin 2) k →ₐ[k] K₂ :=
    MvPolynomial.aeval fun a => (⟨v a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ : K₂)
  have hev₂_val (g : MvPolynomial (Fin 2) k) : ((ev₂_K₂ g : K₂) : E) = ev₃ (renτ g) := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ev₂_K₂, ev₃, renτ, renσ]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a r ih => simp [map_mul, ih, ev₂_K₂, ev₃, renτ, renσ, v]
  have haeval₂ (g : MvPolynomial (Fin 3) k) :
      Polynomial.aeval α₂ ((eqv₂ g).map ev₂_K₂.toRingHom) = ev₃ g := by
    let Φ : MvPolynomial (Fin 3) k →ₐ[k] E :=
      ((Polynomial.aeval α₂).restrictScalars k).comp
        ((Polynomial.mapAlgHom ev₂_K₂).comp eqv₂.toAlgHom)
    have hΦ : Φ = ev₃ := by
      apply MvPolynomial.algHom_ext; intro r
      change Polynomial.aeval α₂ ((eqv₂ (MvPolynomial.X r)).map ev₂_K₂.toRingHom) = ev₃ (MvPolynomial.X r)
      by_cases hr : r = j₂
      · subst hr
        have hX : eqv₂ (MvPolynomial.X r) = Polynomial.X := by simp [eqv₂, heIso₂_none]
        rw [hX, Polynomial.map_X, Polynomial.aeval_X]; simp [α₂, ev₃, renσ]
      · have hne : eIso₂ r ≠ none := fun h => hr (eIso₂.injective (h.trans heIso₂_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = τ m := eIso₂.injective (hm.trans (heIso₂_some m).symm)
        have hX : eqv₂ (MvPolynomial.X r) = Polynomial.C (MvPolynomial.X m) := by simp [eqv₂, hm]
        rw [hX, Polynomial.map_C, Polynomial.aeval_C]
        change ((ev₂_K₂ (MvPolynomial.X m) : K₂) : E) = ev₃ (MvPolynomial.X r)
        rw [hev₂_val, hr_eq]; simp [renτ]
    exact AlgHom.congr_fun hΦ g
  have hsep_α₂ : IsSeparable K₂ α₂ := by
    refine isSeparable_of_aeval_deriv_ne_zero α₂ ((eqv₂ f₂).map ev₂_K₂.toRingHom) ?_ ?_
    · rw [haeval₂]; exact hf₂0
    · rw [Polynomial.derivative_map, ← optionEquivLeft_rename_pderiv j₂ eIso₂ heIso₂_none f₂, haeval₂]
      exact hf₂d
  -- 5b: `K₃ := K₂⟮α₂⟯`, `Algebra.IsSeparable K₂ K₃`, and `IsSeparable K₃ α₁` via `eqv₁ f₁`
  let K₃ : IntermediateField K₂ E := IntermediateField.adjoin K₂ {α₂}
  haveI : IsScalarTower k K₃ E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hsep_23 : Algebra.IsSeparable K₂ K₃ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₂ E).mpr hsep_α₂
  let ev₃_K₃ : MvPolynomial (Fin 3) k →ₐ[k] K₃ :=
    MvPolynomial.aeval fun r =>
      if h : r = j₂ then ⟨α₂, IntermediateField.subset_adjoin K₂ {α₂} (Set.mem_singleton α₂)⟩
      else ⟨ev₃ (MvPolynomial.X r), by
        have hne : eIso₂ r ≠ none := fun hh => h (eIso₂.injective (hh.trans heIso₂_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = τ m := eIso₂.injective (hm.trans (heIso₂_some m).symm)
        have hmem2 : ev₃ (MvPolynomial.X r) ∈ K₂ := by
          rw [hr_eq]; exact IntermediateField.subset_adjoin k (Set.range v) ⟨m, by simp [v, ev₃, renσ]⟩
        exact IntermediateField.algebraMap_mem K₃ ⟨ev₃ (MvPolynomial.X r), hmem2⟩⟩
  have hev₃_val (g : MvPolynomial (Fin 3) k) : ((ev₃_K₃ g : K₃) : E) = ev₃ g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ev₃_K₃, ev₃]; rfl
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a r ih =>
      simp only [map_mul, Subring.coe_mul, IntermediateField.coe_mul, ih]
      congr 1
      by_cases h : r = j₂
      · subst h; simp [ev₃_K₃, α₂, ev₃, renσ]
      · simp [ev₃_K₃, h]
  have haeval₁ (g : MvPolynomial (Fin 4) k) :
      Polynomial.aeval α₁ ((eqv₁ g).map ev₃_K₃.toRingHom) = ev g := by
    let Φ : MvPolynomial (Fin 4) k →ₐ[k] E :=
      ((Polynomial.aeval α₁).restrictScalars k).comp
        ((Polynomial.mapAlgHom ev₃_K₃).comp eqv₁.toAlgHom)
    have hΦ : Φ = ev := by
      apply MvPolynomial.algHom_ext; intro r
      change Polynomial.aeval α₁ ((eqv₁ (MvPolynomial.X r)).map ev₃_K₃.toRingHom) = ev (MvPolynomial.X r)
      by_cases hr : r = i₁
      · subst hr
        have hX : eqv₁ (MvPolynomial.X r) = Polynomial.X := by simp [eqv₁, heIso₁_none]
        rw [hX, Polynomial.map_X, Polynomial.aeval_X]
      · have hne : eIso₁ r ≠ none := fun h => hr (eIso₁.injective (h.trans heIso₁_none.symm))
        obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
        have hr_eq : r = σ m := eIso₁.injective (hm.trans (heIso₁_some m).symm)
        have hX : eqv₁ (MvPolynomial.X r) = Polynomial.C (MvPolynomial.X m) := by simp [eqv₁, hm]
        rw [hX, Polynomial.map_C, Polynomial.aeval_C]
        change ((ev₃_K₃ (MvPolynomial.X m) : K₃) : E) = ev (MvPolynomial.X r)
        rw [hev₃_val, hr_eq]; simp [ev₃, renσ]
    exact AlgHom.congr_fun hΦ g
  have hsep_α₁ : IsSeparable K₃ α₁ := by
    refine isSeparable_of_aeval_deriv_ne_zero α₁ ((eqv₁ f₁).map ev₃_K₃.toRingHom) ?_ ?_
    · rw [haeval₁]; exact hf₁0
    · rw [Polynomial.derivative_map, ← optionEquivLeft_rename_pderiv i₁ eIso₁ heIso₁_none f₁, haeval₁]
      exact hf₁d
  -- 5c: `K₄ := K₃⟮α₁⟯ = ⊤`
  let K₄ : IntermediateField K₃ E := IntermediateField.adjoin K₃ {α₁}
  haveI hsep_34 : Algebra.IsSeparable K₃ K₄ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K₃ E).mpr hsep_α₁
  have hK₄_top : K₄ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hev_mem (g : MvPolynomial (Fin 4) k) : ev g ∈ K₄ := by
      induction g using MvPolynomial.induction_on with
      | C c =>
        have hc : ev (MvPolynomial.C c) = algebraMap k E c := ev.commutes c
        rw [hc]; exact K₄.algebraMap_mem (algebraMap k K₃ c)
      | add a b iha ihb => rw [map_add]; exact K₄.add_mem iha ihb
      | mul_X a r ih =>
        rw [map_mul]
        refine K₄.mul_mem ih ?_
        by_cases hr : r = i₁
        · subst hr; exact IntermediateField.subset_adjoin K₃ {α₁} (Set.mem_singleton α₁)
        · have hne : eIso₁ r ≠ none := fun h => hr (eIso₁.injective (h.trans heIso₁_none.symm))
          obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
          have hr_eq : r = σ m := eIso₁.injective (hm.trans (heIso₁_some m).symm)
          have hmem3 : ev (MvPolynomial.X r) ∈ K₃ := by
            rw [hr_eq, show ev (MvPolynomial.X (σ m)) = ev₃ (MvPolynomial.X m) from by simp [ev₃, renσ],
              ← hev₃_val]
            exact (ev₃_K₃ (MvPolynomial.X m)).2
          exact K₄.algebraMap_mem ⟨ev (MvPolynomial.X r), hmem3⟩
    obtain ⟨g, s, hs0, rfl⟩ := hgen x
    exact K₄.div_mem (hev_mem g) (hev_mem s)
  haveI hsep_3E : Algebra.IsSeparable K₃ E := by
    haveI : Algebra.IsSeparable K₃ (⊤ : IntermediateField K₃ E) := hK₄_top ▸ hsep_34
    let eTop : (⊤ : IntermediateField K₃ E) ≃ₐ[K₃] E := IntermediateField.topEquiv
    exact Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K₃) eTop.toRingEquiv
      (by ext x; exact (eTop.commutes x).symm)
  haveI hsep_K₂ : Algebra.IsSeparable K₂ E := Algebra.IsSeparable.trans K₂ K₃ E
  exact @Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable k E _ _ _ _ v hv_indep hsep_K₂

/-- Equivalence `Fin (n + 1) ≃ Option (Fin n)` sending `i ↦ none` and `i.succAbove m ↦ some m`. -/
private def finSuccAboveEquiv {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) ≃ Option (Fin n) where
  toFun j :=
    if h : j.val < i.val then some ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then none
    else some ⟨j.val - 1, by omega⟩
  invFun := Option.elim' i i.succAbove
  left_inv j := by
    dsimp only
    by_cases h : j.val < i.val
    · rw [dite_eq_left h]; simp only [Option.elim'_some, Fin.succAbove]
      have hlt : (⟨j.val, by omega⟩ : Fin n).castSucc < i := h
      ext; rw [if_pos hlt]; rfl
    · by_cases h2 : j.val = i.val
      · rw [dite_eq_right h, dite_eq_left h2]; simp only [Option.elim'_none]; exact Fin.ext h2.symm
      · rw [dite_eq_right h, dite_eq_right h2]; simp only [Option.elim'_some, Fin.succAbove]
        have hge : ¬ (⟨j.val - 1, by omega⟩ : Fin n).castSucc < i := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        ext; rw [if_neg hge]; simp only [Fin.val_succ]; omega
  right_inv o := by
    cases o with
    | none => simp only [Option.elim'_none, lt_irrefl, ↓reduceDIte]
    | some k =>
      change (if h : (i.succAbove k).val < i.val then some ⟨(i.succAbove k).val, by omega⟩
        else if h2 : (i.succAbove k).val = i.val then none
        else some ⟨(i.succAbove k).val - 1, by omega⟩) = some k
      by_cases hk : k.val < i.val
      · have hval : (i.succAbove k).val = k.val := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, ite_eq_left hk]
        have hlt : (i.succAbove k).val < i.val := hval ▸ hk
        rw [dite_eq_left hlt]; congr 1; exact Fin.ext hval
      · have hval : (i.succAbove k).val = k.val + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, ite_eq_right hk, Fin.val_succ]
        have h1 : ¬ (i.succAbove k).val < i.val := by omega
        have h2 : ¬ (i.succAbove k).val = i.val := by omega
        rw [dite_eq_right h1, dite_eq_right h2]; congr 1; exact Fin.ext (by dsimp only; omega)

private lemma finSuccAboveEquiv_self {n : ℕ} (i : Fin (n + 1)) : finSuccAboveEquiv i i = none := by
  simp [finSuccAboveEquiv]

private lemma finSuccAboveEquiv_succAbove {n : ℕ} (i : Fin (n + 1)) (m : Fin n) :
    finSuccAboveEquiv i (i.succAbove m) = some m :=
  (finSuccAboveEquiv i).right_inv (some m)

/-- Projection height-drop lemma: if `P` is a prime ideal of `k[X Fin (n+1)]` containing `f` with `pderiv i f ∉ P`,
    then `(P.comap (rename i.succAbove)).height + 1 ≤ P.height` and if `P.height ≥ 2` then `P.comap ≠ ⊥`. -/
private lemma height_comap_rename_succAbove_add_one_le {k : Type*} [Field k] {n : ℕ}
    (P : Ideal (MvPolynomial (Fin (n + 1)) k)) [hP : P.IsPrime]
    (i : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) k)
    (hfP : f ∈ P) (hpd : MvPolynomial.pderiv i f ∉ P) :
    (P.comap (MvPolynomial.rename i.succAbove).toRingHom).height + 1 ≤ P.height ∧
      (P.comap (MvPolynomial.rename i.succAbove).toRingHom = ⊥ → P.height ≤ 1) := by
  classical
  let eIso := finSuccAboveEquiv i
  let ren : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin (n + 1)) k := MvPolynomial.rename i.succAbove
  let eqv : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
    (MvPolynomial.renameEquiv k eIso).trans (MvPolynomial.optionEquivLeft k (Fin n))
  have hcomp_C (g : MvPolynomial (Fin n) k) : eqv (ren g) = Polynomial.C g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [eqv, ren]
    | add a b iha ihb => simp [map_add, iha, ihb]
    | mul_X a m ih =>
      have hek : eIso (i.succAbove m) = some m := finSuccAboveEquiv_succAbove i m
      dsimp only [ren]
      rw [map_mul, MvPolynomial.rename_X, map_mul, ih, map_mul]
      congr 1
      change (MvPolynomial.optionEquivLeft k (Fin n))
        ((MvPolynomial.renameEquiv k eIso) (MvPolynomial.X (i.succAbove m))) = Polynomial.C (MvPolynomial.X m)
      rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hek, MvPolynomial.optionEquivLeft_X_some]
  let Q : Ideal (Polynomial (MvPolynomial (Fin n) k)) := P.map eqv.toRingEquiv.toRingHom
  haveI hQprime : Q.IsPrime := Ideal.map_isPrime_of_equiv eqv.toRingEquiv
  have hQht : Q.height = P.height := eqv.toRingEquiv.height_map P
  have hQcomap : Q.comap Polynomial.C = P.comap ren.toRingHom := by
    ext g
    simp only [Ideal.mem_comap, Q, ← hcomp_C g]
    change eqv.toRingEquiv.toRingHom (ren g) ∈ Ideal.map eqv.toRingEquiv.toRingHom P ↔ ren g ∈ P
    rw [Ideal.mem_map_iff_of_surjective eqv.toRingEquiv.toRingHom eqv.toRingEquiv.surjective]
    exact ⟨fun ⟨x, hxP, hx⟩ => by rwa [eqv.injective hx] at hxP, fun hg => ⟨ren g, hg, rfl⟩⟩
  refine ⟨?_, ?_⟩
  · rw [← hQcomap, ← hQht]
    refine height_comap_C_add_one_le Q (eqv f) (Ideal.mem_map_of_mem _ hfP) ?_
    rw [← optionEquivLeft_rename_pderiv i eIso (finSuccAboveEquiv_self i) f]
    intro hmem
    obtain ⟨x, hxP, hx⟩ := (Ideal.mem_map_iff_of_surjective _ eqv.surjective).mp hmem
    exact hpd (eqv.injective hx ▸ hxP)
  · intro hbot
    rw [← hQht]
    exact height_le_one_of_comap_C_eq_bot Q (hQcomap.trans hbot)

/-- Steps 1–4: Given a height-2 prime `P = ZP.comap genToGeo` with `xGen` not a `q`-th power in `E = ResidueField(Loc_P)`,
    find `i₁ : Fin 4`, `f₁ ∈ P` (`pderiv i₁ f₁ ∉ P`), `j₂ : Fin 3`, `f₂ ∈ P₃` (`pderiv j₂ f₂ ∉ P₃`)
    such that the remaining 2 coordinates vanish trivially in `P`. -/
theorem exists_sep_pair_of_height_two {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    let P : Ideal GenJets := ZP.comap genToGeo
    ∃ (i₁ : Fin 4) (f₁ : GenJets) (j₂ : Fin 3) (f₂ : MvPolynomial (Fin 3) GenericField),
      f₁ ∈ P ∧ MvPolynomial.pderiv i₁ f₁ ∉ P ∧
      MvPolynomial.rename i₁.succAbove f₂ ∈ P ∧
      MvPolynomial.rename i₁.succAbove (MvPolynomial.pderiv j₂ f₂) ∉ P ∧
      (P.comap (MvPolynomial.rename i₁.succAbove).toRingHom).comap
        (MvPolynomial.rename j₂.succAbove).toRingHom = ⊥ := by
  classical
  dsimp only
  let P : Ideal GenJets := ZP.comap genToGeo
  have hPht : P.height = 2 := (height_comap_genToGeo_eq hZ).trans hZht
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  have hnp : ∀ u : E, u ^ q ≠ algebraMap GenericField E xGen :=
    xGen_not_pPow_of_length_lt_p_aux (q := q) hZ hlen
  let ev : GenJets →ₐ[GenericField] E :=
    { toRingHom := (IsLocalRing.residue L).comp (algebraMap GenJets L)
      commutes' := fun c => rfl }
  have hker (g : GenJets) : ev g = 0 ↔ g ∈ P := by
    change IsLocalRing.residue L (algebraMap GenJets L g) = 0 ↔ g ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P g]
  -- Step 1: Pick a minimum-total-degree nonzero `f₁ ∈ P`, get `i₁ : Fin 4` with `pderiv i₁ f₁ ∉ P`!
  have hPne : ∃ g : GenJets, g ∈ P ∧ g ≠ 0 := by
    by_contra hbot; push Not at hbot
    have hPe : P = ⊥ := (Submodule.eq_bot_iff P).mpr fun x hx => hbot x hx
    rw [hPe, Ideal.height_bot] at hPht; exact absurd hPht (by decide)
  have hex_deg : ∃ d, ∃ g : GenJets, g ∈ P ∧ g ≠ 0 ∧ g.totalDegree = d := by
    obtain ⟨g, hgP, hg0⟩ := hPne; exact ⟨g.totalDegree, g, hgP, hg0, rfl⟩
  obtain ⟨f₁, hf₁P, hf₁0, hf₁d⟩ := Nat.find_spec hex_deg
  have hf₁min : ∀ g ∈ P, g ≠ 0 → f₁.totalDegree ≤ g.totalDegree := fun g hgP hg0 =>
    hf₁d.symm ▸ Nat.find_min' hex_deg ⟨g, hgP, hg0, rfl⟩
  obtain ⟨i₁, hi₁⟩ := exists_pderiv_not_mem_of_minDeg (q := q) hnp P ev hker hf₁0 hf₁P hf₁min
  -- Step 2: Project `P` onto the remaining 3 variables `σ := Fin.succAbove i₁ : Fin 3 → Fin 4`!
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let renσ : MvPolynomial (Fin 3) GenericField →ₐ[GenericField] GenJets := MvPolynomial.rename σ
  let P₃ : Ideal (MvPolynomial (Fin 3) GenericField) := P.comap renσ.toRingHom
  haveI : P₃.IsPrime := Ideal.comap_isPrime renσ.toRingHom P
  let ev₃ : MvPolynomial (Fin 3) GenericField →ₐ[GenericField] E := ev.comp renσ
  have hker₃ (g : MvPolynomial (Fin 3) GenericField) : ev₃ g = 0 ↔ g ∈ P₃ := hker (renσ g)
  have hstep2 := height_comap_rename_succAbove_add_one_le P i₁ f₁ hf₁P hi₁
  have hP₃_ht_add : P₃.height + 1 ≤ 2 := hPht ▸ hstep2.1
  have hP₃_ne : P₃ ≠ ⊥ := fun hbot => absurd (hPht ▸ hstep2.2 hbot) (by decide)
  -- Step 3: Pick minimum-total-degree nonzero `f₂ ∈ P₃`, get `j₂ : Fin 3` with `pderiv j₂ f₂ ∉ P₃`!
  have hP₃_ex : ∃ d, ∃ g : MvPolynomial (Fin 3) GenericField, g ∈ P₃ ∧ g ≠ 0 ∧ g.totalDegree = d := by
    obtain ⟨g, hgP, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP₃_ne
    exact ⟨g.totalDegree, g, hgP, hg0, rfl⟩
  obtain ⟨f₂, hf₂P, hf₂0, hf₂d⟩ := Nat.find_spec hP₃_ex
  have hf₂min : ∀ g ∈ P₃, g ≠ 0 → f₂.totalDegree ≤ g.totalDegree := fun g hgP hg0 =>
    hf₂d.symm ▸ Nat.find_min' hP₃_ex ⟨g, hgP, hg0, rfl⟩
  obtain ⟨j₂, hj₂⟩ := exists_pderiv_not_mem_of_minDeg (q := q) hnp P₃ ev₃ hker₃ hf₂0 hf₂P hf₂min
  -- Step 4: Project `P₃` onto the remaining 2 variables `τ := j₂.succAbove : Fin 2 → Fin 3`!
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let renτ : MvPolynomial (Fin 2) GenericField →ₐ[GenericField] MvPolynomial (Fin 3) GenericField := MvPolynomial.rename τ
  have hP₂_ht_add : (P₃.comap renτ.toRingHom).height + 1 ≤ P₃.height :=
    (height_comap_rename_succAbove_add_one_le P₃ j₂ f₂ hf₂P hj₂).1
  have hP₂_bot : P₃.comap renτ.toRingHom = ⊥ := by
    by_contra hne
    have h1 : (1 : ℕ∞) ≤ (P₃.comap renτ.toRingHom).height := by
      haveI : (P₃.comap renτ.toRingHom).IsPrime := Ideal.comap_isPrime renτ.toRingHom P₃
      have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (MvPolynomial (Fin 2) GenericField)) <
          ⟨P₃.comap renτ.toRingHom, inferInstance⟩ :=
        show (⊥ : Ideal (MvPolynomial (Fin 2) GenericField)) < P₃.comap renτ.toRingHom from
          bot_lt_iff_ne_bot.mpr hne
      let rs : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) GenericField)) :=
        { length := 1
          toFun := Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ (Fin.cons ⟨P₃.comap renτ.toRingHom, inferInstance⟩ finZeroElim)
          step := fun i => by fin_cases i; exact hbot_lt }
      have hlast : rs.last = ⟨P₃.comap renτ.toRingHom, inferInstance⟩ := rfl
      rw [PrimeSpectrum.height_eq_orderHeight ⟨P₃.comap renτ.toRingHom, inferInstance⟩]
      exact Order.length_le_height (x := (⟨P₃.comap renτ.toRingHom, inferInstance⟩ :
        PrimeSpectrum (MvPolynomial (Fin 2) GenericField))) hlast.le
    have h2 : (2 : ℕ∞) ≤ P₃.height := by
      calc (2 : ℕ∞) = 1 + 1 := rfl
        _ ≤ (P₃.comap renτ.toRingHom).height + 1 := add_le_add h1 le_rfl
        _ ≤ P₃.height := hP₂_ht_add
    have h3 : (3 : ℕ∞) ≤ 2 := by
      calc (3 : ℕ∞) = 2 + 1 := rfl
        _ ≤ P₃.height + 1 := add_le_add h2 le_rfl
        _ ≤ 2 := hP₃_ht_add
    exact absurd h3 (by decide)
  exact ⟨i₁, f₁, j₂, f₂, hf₁P, hi₁, hf₂P, hj₂, hP₂_bot⟩

/-- Step 5: Residue field `E = Frac(GenJets / P)` is `FormallySmooth` over `GenericField`. -/
theorem formallySmooth_residueField_of_height_two {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime) (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    [hP : (ZP.comap genToGeo).IsPrime] :
    Algebra.FormallySmooth GenericField
      (IsLocalRing.ResidueField (Localization.AtPrime (ZP.comap genToGeo))) := by
  classical
  obtain ⟨i₁, f₁, j₂, f₂, hf₁P, hi₁, hf₂P, hj₂, hP₂_bot⟩ :=
    exists_sep_pair_of_height_two (q := q) hZ hZht hlen
  let P : Ideal GenJets := ZP.comap genToGeo
  let L := Localization.AtPrime P
  let E := IsLocalRing.ResidueField L
  let ev : GenJets →ₐ[GenericField] E :=
    { toRingHom := (IsLocalRing.residue L).comp (algebraMap GenJets L)
      commutes' := fun c => rfl }
  have hker (g : GenJets) : ev g = 0 ↔ g ∈ P := by
    change IsLocalRing.residue L (algebraMap GenJets L g) = 0 ↔ g ∈ P
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L P g]
  let σ : Fin 3 → Fin 4 := i₁.succAbove
  let τ : Fin 2 → Fin 3 := j₂.succAbove
  let v : Fin 2 → E := fun a => ev (MvPolynomial.X (σ (τ a)))
  have hv_indep : AlgebraicIndependent GenericField v := by
    rw [algebraicIndependent_iff]
    intro h h0
    have hEqHom : MvPolynomial.aeval v =
        ev.comp ((MvPolynomial.rename σ).comp (MvPolynomial.rename τ)) :=
      MvPolynomial.algHom_ext fun a => by simp [v]
    have heq : MvPolynomial.aeval v h = ev (MvPolynomial.rename σ (MvPolynomial.rename τ h)) :=
      AlgHom.congr_fun hEqHom h
    rw [heq, hker] at h0
    exact Ideal.mem_bot.mp (hP₂_bot ▸ h0)
  have hgen : ∀ x : E, ∃ g s : GenJets, ev s ≠ 0 ∧ x = ev g / ev s := by
    intro x
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨⟨g, ⟨s, hs⟩⟩, hz⟩ := IsLocalization.surj P.primeCompl z
    have hmul : IsLocalRing.residue L z * ev s = ev g := by
      change IsLocalRing.residue L z * IsLocalRing.residue L (algebraMap GenJets L s) =
        IsLocalRing.residue L (algebraMap GenJets L g)
      rw [← map_mul, hz]
    have hs0 : ev s ≠ 0 := fun h => hs ((hker s).mp h)
    exact ⟨g, s, hs0, eq_div_of_mul_eq hs0 hmul⟩
  exact formallySmooth_of_two_separable_steps ev hgen i₁ (finSuccAboveEquiv i₁) (finSuccAboveEquiv_self i₁)
    (finSuccAboveEquiv_succAbove i₁) j₂ (finSuccAboveEquiv j₂) (finSuccAboveEquiv_self j₂)
    (finSuccAboveEquiv_succAbove j₂) hv_indep f₁ ((hker f₁).mpr hf₁P)
    (fun h => hi₁ ((hker _).mp h)) f₂ ((hker _).mpr hf₂P)
    (fun h => hj₂ ((hker _).mp h))

/-- Opaque-`q` core of `mem_symPow_comap_of_vanishesTo`. -/
private theorem mem_symPow_comap_of_vanishesTo_aux {q : ℕ} [Fact q.Prime] [CharP Geom q]
    {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (q : ℕ∞))
    {Q : GenJets} {r : ℕ} (hvan : VanishesTo ZP (genToGeo Q) r)
    [hP : (ZP.comap genToGeo).IsPrime] :
    MemSymbolicPower (ZP.comap genToGeo) r Q := by
  let P : Ideal GenJets := ZP.comap genToGeo
  let L := Localization.AtPrime P
  have hFS : Algebra.FormallySmooth GenericField (IsLocalRing.ResidueField L) :=
    formallySmooth_residueField_of_height_two (q := q) hZ hZht hlen
  let loc : GenJets →ₐ[GenericField] L := IsScalarTower.toAlgHom GenericField GenJets L
  have hmem_L : loc Q ∈ IsLocalRing.maximalIdeal L ^ r :=
    @local_mem_pow_of_hasse_gen GenericField L _ _ _ _ hFS 4 loc Q r fun α hα =>
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L P (hasseDeriv α Q)).mpr (by
        change MvPolynomial.map (algebraMap GenericField GeoField) (hasseDeriv α Q) ∈ ZP
        rw [Koala6978.Jet4.AlgGeo.hasseDeriv_map (algebraMap GenericField GeoField) α Q]
        exact hvan α hα)
  unfold MemSymbolicPower
  simpa only [loc, IsScalarTower.coe_toAlgHom'] using hmem_L

local instance : Fact (Nat.Prime K1.p) := ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩

/-- **Main Section 6.1 Export (`mem_symPow_comap_of_vanishesTo`):**
    For ANY height-2 prime `ZP : Ideal GeoJets` with `cycleLength ((ZP.comap genToGeo).map genToGeo) ZP < K1.p`,
    the residue field `E = Frac(GenJets / P)` is separably generated (hence `FormallySmooth`) over `GenericField`,
    so **`VanishesTo ZP (genToGeo Q) r → MemSymbolicPower (ZP.comap genToGeo) r Q`** for EVERY `Q : GenJets` and `r : ℕ`! -/
theorem mem_symPow_comap_of_vanishesTo {ZP : Ideal GeoJets} (hZ : ZP.IsPrime)
    (hZht : ZP.height = 2)
    (hlen : K1_13_6.cycleLength ((ZP.comap genToGeo).map genToGeo) ZP hZ < (K1.p : ℕ∞))
    {Q : GenJets} {r : ℕ} (hvan : VanishesTo ZP (genToGeo Q) r) :
    let P := ZP.comap genToGeo
    letI : P.IsPrime := Ideal.comap_isPrime genToGeo ZP
    MemSymbolicPower P r Q := by
  letI : ZP.IsPrime := hZ
  letI : (ZP.comap genToGeo).IsPrime := Ideal.comap_isPrime genToGeo ZP
  exact mem_symPow_comap_of_vanishesTo_aux (q := K1.p) hZ hZht hlen hvan

end VanishesToSymPow
/-- Characterization of symbolic powers of a principal prime `(F)` in `GenJets` (UFD):
    `algebraMap f ∈ m_P^r ↔ F ^ r ∣ f`. -/
theorem mem_maxPow_span_irred_iff {F : GenJets} (hF : Irreducible F)
    [hP : (Ideal.span ({F} : Set GenJets)).IsPrime] (r : ℕ) (f : GenJets) :
    algebraMap GenJets (Localization.AtPrime (Ideal.span ({F} : Set GenJets))) f ∈
      (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({F} : Set GenJets)))) ^ r ↔
    F ^ r ∣ f := by
  let P : Ideal GenJets := Ideal.span ({F} : Set GenJets)
  let L := Localization.AtPrime P
  have hmax : IsLocalRing.maximalIdeal L = Ideal.span ({algebraMap GenJets L F} : Set L) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P L, Ideal.map_span, Set.image_singleton]
  have hpow : (IsLocalRing.maximalIdeal L) ^ r = Ideal.span ({algebraMap GenJets L (F ^ r)} : Set L) := by
    rw [hmax, Ideal.span_singleton_pow, map_pow]
  rw [hpow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨a, ⟨s, hs⟩⟩, hzs⟩ := IsLocalization.surj P.primeCompl z
    have hmulL : algebraMap GenJets L (f * s) = algebraMap GenJets L (F ^ r * a) := by
      calc algebraMap GenJets L (f * s)
          = algebraMap GenJets L f * algebraMap GenJets L s := map_mul _ _ _
        _ = algebraMap GenJets L (F ^ r) * (z * algebraMap GenJets L s) := by rw [hz, mul_assoc]
        _ = algebraMap GenJets L (F ^ r) * algebraMap GenJets L a := by rw [hzs]
        _ = algebraMap GenJets L (F ^ r * a) := (map_mul _ _ _).symm
    have hmul : f * s = F ^ r * a :=
      IsLocalization.injective L P.primeCompl_le_nonZeroDivisors hmulL
    have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
    have hndvd_s : ¬ F ∣ s := fun hd => hs (Ideal.mem_span_singleton.mpr hd)
    have hdvd_ind : ∀ (n : ℕ) (x a' : GenJets), x * s = F ^ n * a' → F ^ n ∣ x := by
      intro n
      induction n with
      | zero => intro x _ _; simp
      | succ n ih =>
        intro x a' hEq
        have hF_mul : F ∣ x * s := ⟨F ^ n * a', by rw [hEq, pow_succ', mul_assoc]⟩
        have hF_x : F ∣ x := (hFprime.dvd_or_dvd hF_mul).resolve_right hndvd_s
        obtain ⟨x', rfl⟩ := hF_x
        have hEq' : x' * s = F ^ n * a' := mul_left_cancel₀ hF.ne_zero (by
          calc F * (x' * s) = F * x' * s := (mul_assoc _ _ _).symm
            _ = F ^ (n + 1) * a' := hEq
            _ = F * (F ^ n * a') := by rw [pow_succ', mul_assoc])
        obtain ⟨q, hq⟩ := ih x' a' hEq'
        exact ⟨q, by rw [hq, pow_succ', mul_assoc]⟩
    exact hdvd_ind r f a hmul
  · rintro ⟨q, rfl⟩
    exact ⟨algebraMap GenJets L q, map_mul _ _ _⟩

end
end Koala6978.Jet4.Subcase2bRoute

#print axioms Koala6978.Jet4.Subcase2b.height_comap_genToGeo_eq
#print axioms Koala6978.Jet4.Subcase2b.orderAtPrimeGen_mul
#print axioms Koala6978.Jet4.Subcase2bRoute.exists_sep_pair_of_height_two
#print axioms Koala6978.Jet4.Subcase2bRoute.formallySmooth_residueField_of_height_two
#print axioms Koala6978.Jet4.Subcase2bRoute.mem_symPow_comap_of_vanishesTo
#print axioms Koala6978.Jet4.Subcase2bRoute.mem_maxPow_span_irred_iff
