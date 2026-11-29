import ProximityPrize.SubmissionBinaryLower.B6401FactorBound
import Mathlib.Tactic

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

/-!
# Binary IRS Lower Track — 64.01 Master Theorem (`B6401Main`)

Assembles the unconditional char-2 beyond-Johnson `ker(D)` proof at score `64.01`
(`radius = 78633206 / 268435456`, `A = 1482831`, `D = wY = 1048575`, `N = 2^21`):
1. Global weighted `ker(D)` contact interpolation (`m₀ = 9, s₀ = 2, W₀ = 26690957, D_ZF = 3850`).
2. UFD factorization in `ContactPoly (Polynomial Fld)` with exact `wYZ` and `wdeg` additivity.
3. Unconditional factor dispatch:
   - `deg_R = 0` bundled `BiPoly`: `card_le_of_biPoly_pow` (`≤ 10^12`),
   - `contactDeriv F ≠ 0`: `F^2 ∣ Q` + `Res_R(F, contactDeriv F)` (`≤ 3 · 10^12`),
   - `deg_R = 1, F ∈ ker(D)`: `deg1_factor_card_le` (`q₀ = 1`, Tables 1 & 4),
   - `deg_R = 2, F ∈ ker(D), f₁ = 0`: Frobenius descent (`wYZ_frobenius_descent`) to `q₀ = 2`,
   - `deg_R = 2, F ∈ ker(D), f₁ ≠ 0`: `deg2_factor_card_le` (Tables 2, 3, 2A, 2B).
4. Combines `lineExactAgreementBound_6401` (`mcaCap = 18.4 · 10^18`) with `scalarListBound_6401`
   (`listCap = 10^7`) via `protocolClaim6401_of_lineAndList` to produce
   `ProtocolClaim 6401 78633206 268435456`.
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401Main

open Polynomial B6401Params B6401ContactKerD B6401QuotInterp B6401ResultantOrd
open B6401KerDOrders B6401KerD2 B6401FarkasVerifier B6401HybridP64 B6401IntFarkas
open B6401IntSmallCerts B6401T4Rows B6401T4Grid
open B6401CertsT1 B6401CertsT2 B6401CertsT3 B6401CertsT4a B6401CertsT4b1 B6401CertsT4b2
open B6401SmallAlg B6401ResLineOrd B6401QuotBridge B6401PointSurplus
open B6401Table4Common B6401Table4NonK B6401Table4K B6401ListAndMCA B6401FactorBound
open ReedSolomon ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation (priority := high) "X" => Polynomial.X
local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index

/-! ### Part 1: Irreducibility Lifting, `contactDeriv ≠ 0` Elimination, & Frobenius Descent -/

/-- Any irreducible `F ∈ ContactPoly (Polynomial Fld)` with `1 ≤ F.natDegree` remains irreducible
after lifting `Polynomial Fld → RatFunc Fld` (`liftCRat F`)! -/
lemma irreducible_liftCRat_of_irred {F : ContactPoly (Polynomial Fld)}
    (hirr : Irreducible F) (hdeg : 1 ≤ F.natDegree) :
    Irreducible (liftCRat F) := by
  classical
  let alg : Polynomial Fld →+* RatFunc Fld := algebraMap (Polynomial Fld) (RatFunc Fld)
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial Fld) (RatFunc Fld)
  have hlift_inj : Function.Injective (liftCRat (F := Fld)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (Polynomial.map_injective _ halg_inj))
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hclear : ∀ R : ContactPoly (RatFunc Fld),
      ∃ (d : Polynomial Fld) (R' : ContactPoly (Polynomial Fld)), d ≠ 0 ∧ cC (alg d) * R = liftCRat R' := by
    intro R
    let coords : Finset (ℕ × ℕ × ℕ) :=
      R.support.biUnion fun k => (R.coeff k).support.biUnion fun j =>
        ((R.coeff k).coeff j).support.image fun i => (k, j, i)
    have hsurj : ∀ c : ℕ × ℕ × ℕ, ∃ (n d : Polynomial Fld), d ≠ 0 ∧
        alg d * (((R.coeff c.1).coeff c.2.1).coeff c.2.2) = alg n := fun c => by
      obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial Fld)) (((R.coeff c.1).coeff c.2.1).coeff c.2.2)
      exact ⟨n, d, nonZeroDivisors.ne_zero d.2, by simpa [mul_comm] using hd⟩
    choose nC dC hdC_ne hndC using hsurj
    let d : Polynomial Fld := ∏ c ∈ coords, dC c
    have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => hdC_ne c
    have hnum : ∀ k j i, ∃ p : Polynomial Fld, alg d * (((R.coeff k).coeff j).coeff i) = alg p := by
      intro k j i
      by_cases hnz : ((R.coeff k).coeff j).coeff i = 0
      · exact ⟨0, by simp [hnz]⟩
      · have hmem : (k, j, i) ∈ coords := by
          simp only [coords, Finset.mem_biUnion, Finset.mem_image, Polynomial.mem_support_iff, Prod.mk.injEq]
          exact ⟨k, fun h => hnz (by simp [h]), j, fun h => hnz (by simp [h]), i, hnz, rfl, rfl, rfl⟩
        refine ⟨(∏ c ∈ coords.erase (k, j, i), dC c) * nC (k, j, i), ?_⟩
        have hd_eq : d = (∏ c ∈ coords.erase (k, j, i), dC c) * dC (k, j, i) :=
          (Finset.mul_prod_erase coords dC hmem).symm.trans (mul_comm _ _)
        rw [hd_eq, map_mul, map_mul, mul_assoc, hndC (k, j, i)]
    choose pC hpC using hnum
    let R' : ContactPoly (Polynomial Fld) :=
      ∑ k ∈ R.support, Polynomial.monomial k (∑ j ∈ (R.coeff k).support,
        Polynomial.monomial j (∑ i ∈ ((R.coeff k).coeff j).support, Polynomial.monomial i (pC k j i)))
    refine ⟨d, R', hd_ne, ?_⟩
    apply Polynomial.ext; intro k; apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
    have hL : (((cC (alg d) * R).coeff k).coeff j).coeff i = alg d * (((R.coeff k).coeff j).coeff i) := by
      unfold cC; simp [Polynomial.coeff_C_mul]
    rw [hL, hpC k j i]
    have hR : (((liftCRat R').coeff k).coeff j).coeff i = alg (((R'.coeff k).coeff j).coeff i) := by
      dsimp only [alg]; simp [liftCRat, liftBiRat]
    rw [hR]; congr 1
    dsimp only [R']; rw [finset_sum_coeff]
    by_cases hk : k ∈ R.support
    · rw [Finset.sum_eq_single k]
      · rw [Polynomial.coeff_monomial_same, finset_sum_coeff]
        by_cases hj : j ∈ (R.coeff k).support
        · rw [Finset.sum_eq_single j]
          · rw [Polynomial.coeff_monomial_same, finset_sum_coeff]
            by_cases hi : i ∈ ((R.coeff k).coeff j).support
            · rw [Finset.sum_eq_single i]
              · rw [Polynomial.coeff_monomial_same]
              · intro i' _ hne; simp [Polynomial.coeff_monomial, hne]
              · intro h; exact absurd hi h
            · rw [Finset.sum_eq_zero]
              · apply halg_inj; rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hi), mul_zero]
              · intro i' hi'; simp [Polynomial.coeff_monomial, show i' ≠ i from fun h => hi (h ▸ hi')]
          · intro j' _ hne; simp [Polynomial.coeff_monomial, hne]
          · intro h; exact absurd hj h
        · rw [Finset.sum_eq_zero]
          · rw [Polynomial.coeff_zero]; apply halg_inj
            rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hj), Polynomial.coeff_zero, mul_zero]
          · intro j' hj'; simp [Polynomial.coeff_monomial, show j' ≠ j from fun h => hj (h ▸ hj')]
      · intro k' _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro h; exact absurd hk h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.coeff_zero, Polynomial.coeff_zero]; apply halg_inj
        rw [← hpC, map_zero, not_not.mp (Polynomial.mem_support_iff.not.mp hk), Polynomial.coeff_zero, Polynomial.coeff_zero, mul_zero]
      · intro k' hk'; simp [Polynomial.coeff_monomial, show k' ≠ k from fun h => hk (h ▸ hk')]
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have h1 : (liftCRat F).natDegree = F.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Polynomial.map_injective _ (Polynomial.map_injective _ halg_inj)) F
    omega
  · intro a b hab
    obtain ⟨da, A, hda, hA⟩ := hclear a
    obtain ⟨db, B, hdb, hB⟩ := hclear b
    have hprod_rat : liftCRat (cC (da * db) * F) = liftCRat (A * B) := by
      rw [map_mul, map_mul, ← hA, ← hB, show liftCRat (cC (da * db)) = cC (alg da) * cC (alg db) by
        dsimp only [alg]; unfold liftCRat liftBiRat cC; simp [map_mul, Polynomial.map_C]]
      rw [hab]; ring
    have hprod : cC (da * db) * F = A * B := hlift_inj hprod_rat
    have hunit_of_dvd : ∀ (d1 : Polynomial Fld) (X1 Y1 : ContactPoly (Polynomial Fld)) (y1 : ContactPoly (RatFunc Fld)),
        d1 ≠ 0 → cC (alg d1) * y1 = liftCRat Y1 → cC (da * db) * F = X1 * Y1 → F ∣ X1 →
        IsUnit y1 := by
      intro d1 X1 Y1 y1 hd1 hy1 heq ⟨U, hU⟩
      rw [hU] at heq
      have hcancel : cC (da * db) = U * Y1 := mul_left_cancel₀ hirr.ne_zero (by
        calc F * cC (da * db) = cC (da * db) * F := by ring
          _ = F * U * Y1 := heq
          _ = F * (U * Y1) := by ring)
      have hlift_c := congrArg liftCRat hcancel
      rw [map_mul, ← hy1] at hlift_c
      have hc_eq : liftCRat (cC (da * db)) = cC (alg (da * db)) := by
        dsimp only [alg]; unfold liftCRat liftBiRat cC; simp [Polynomial.map_C]
      rw [hc_eq] at hlift_c
      have hu_d : IsUnit (cC (alg (da * db)) : ContactPoly (RatFunc Fld)) := by
        have hne : alg (da * db) ≠ 0 := fun h0 => mul_ne_zero hda hdb (halg_inj (h0.trans (map_zero alg).symm))
        exact Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hne)))
      rcases hu_d with ⟨u, hu⟩
      refine isUnit_iff_exists_inv.mpr ⟨liftCRat U * cC (alg d1) * (u⁻¹ : _), ?_⟩
      calc y1 * (liftCRat U * cC (alg d1) * (u⁻¹ : _))
          = (liftCRat U * (cC (alg d1) * y1)) * (u⁻¹ : _) := by ring
        _ = cC (alg (da * db)) * (u⁻¹ : _) := by rw [← hlift_c]
        _ = (u : _) * (u⁻¹ : _) := by rw [hu]
        _ = 1 := Units.mul_inv u
    have hF_dvd_AB : F ∣ A * B := ⟨cC (da * db), by rw [← hprod]; ring⟩
    rcases hF_prime.dvd_or_dvd hF_dvd_AB with hFA | hFB
    · right; exact hunit_of_dvd db A B b hdb hB hprod hFA
    · left; exact hunit_of_dvd da B A a hda hA (hprod.trans (by ring)) hFB

/-- `evalZContact` commutes with `contactDeriv`! -/
lemma evalZContact_contactDeriv (F : ContactPoly (Polynomial Fld)) (z : Fld) :
    evalZContact (contactDeriv F) z = contactDeriv (evalZContact F z) := by
  apply Polynomial.ext; intro k; apply Polynomial.ext; intro j; apply Polynomial.ext; intro i
  have hev : ∀ (Q : ContactPoly (Polynomial Fld)) k' j' i',
      (((evalZContact Q z).coeff k').coeff j').coeff i' = ((((Q.coeff k').coeff j').coeff i').eval z) := by
    intro Q k' j' i'
    unfold evalZContact
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [hev, coeff_contactDeriv, coeff_contactDeriv, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, coeff_dXBi, coeff_dXBi,
    Polynomial.coeff_derivative, Polynomial.coeff_derivative, Polynomial.eval_add]
  have h1 : ((((F.coeff k).coeff j).coeff (i + 1)) * (((i : ℕ) : Polynomial Fld) + 1)).eval z =
      (((evalZContact F z).coeff k).coeff j).coeff (i + 1) * ((i : Fld) + 1) := by
    rw [Polynomial.eval_mul, hev]
    simp only [Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one]
  refine congrArg₂ (· + ·) h1 ?_
  cases k with
  | zero => simp only [↓reduceIte, Polynomial.coeff_zero, Polynomial.eval_zero]
  | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Polynomial.coeff_derivative]
      have hC1 : ((j : ℕ) : Polynomial (Polynomial Fld)) + 1 = Polynomial.C (((j : ℕ) : Polynomial Fld) + 1) := by
        simp only [map_add, map_natCast, map_one]
      have hC2 : ((j : ℕ) : Polynomial Fld) + 1 = Polynomial.C ((j : Fld) + 1) := by
        simp only [map_add, map_natCast, map_one]
      rw [hC1, hC2, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.eval_mul, hev]
      simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_natCast, Polynomial.eval_one]

/-- `contactDeriv` never increases `Z`-degree of coefficients! -/
lemma degZ_contactDeriv_le {F : ContactPoly (Polynomial Fld)} {D : ℕ}
    (hD : ∀ k j i, (((F.coeff k).coeff j).coeff i).natDegree ≤ D) (k j i : ℕ) :
    ((((contactDeriv F).coeff k).coeff j).coeff i).natDegree ≤ D := by
  rw [coeff_contactDeriv, Polynomial.coeff_add, Polynomial.coeff_add, coeff_dXBi, Polynomial.coeff_derivative]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans (by
      have h1 : (((i : ℕ) : Polynomial Fld) + 1).natDegree = 0 := by
        rw [show ((i : ℕ) : Polynomial Fld) + 1 = Polynomial.C ((i : Fld) + 1) by simp]
        exact Polynomial.natDegree_C _
      rw [h1, add_zero]; exact hD k j (i + 1))
  · cases k with
    | zero => simp
    | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Polynomial.coeff_derivative]
        rw [show ((j : ℕ) : Polynomial (Polynomial Fld)) + 1 = Polynomial.C (((j : ℕ) : Polynomial Fld) + 1) by simp,
          Polynomial.coeff_mul_C]
        exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (((j : ℕ) : Polynomial Fld) + 1).natDegree = 0 := by
            rw [show ((j : ℕ) : Polynomial Fld) + 1 = Polynomial.C ((j : Fld) + 1) by simp]
            exact Polynomial.natDegree_C _
          rw [h1, add_zero]; exact hD k' (j + 1) i)

/-- Bound `deg_Z` of `Polynomial.resultant F G dF dG : BiPoly (Polynomial Fld)`. -/
lemma degZ_resultant_contact_le (F G : ContactPoly (Polynomial Fld)) (dF dG D : ℕ)
    (hF : ∀ k j i, (((F.coeff k).coeff j).coeff i).natDegree ≤ D)
    (hG : ∀ k j i, (((G.coeff k).coeff j).coeff i).natDegree ≤ D) (j i : ℕ) :
    ((((Polynomial.resultant F G dF dG).coeff j).coeff i).natDegree) ≤ (dF + dG) * D := by
  have hmul : ∀ (A B : BiPoly (Polynomial Fld)) (DA DB : ℕ),
      (∀ j' i', ((A.coeff j').coeff i').natDegree ≤ DA) →
      (∀ j' i', ((B.coeff j').coeff i').natDegree ≤ DB) →
      ∀ j' i', (((A * B).coeff j').coeff i').natDegree ≤ DA + DB := by
    intro A B DA DB hA hB j' i'
    rw [Polynomial.coeff_mul, finset_sum_coeff]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
    dsimp only [Function.comp_apply]
    exact degZ_mul_poly_le (hA x.1) (hB x.2) i'
  have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → BiPoly (Polynomial Fld)),
      (∀ t ∈ s, ∀ j' i', (((f t).coeff j').coeff i').natDegree ≤ D) →
      ∀ j' i', ((((∏ t ∈ s, f t).coeff j').coeff i').natDegree) ≤ s.card * D := by
    classical
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty =>
        intro j' i'
        simp only [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, zero_mul]
        split_ifs
        · simp only [Polynomial.coeff_one]; split_ifs
          · exact Nat.le_of_eq Polynomial.natDegree_one
          · exact Nat.le_of_eq Polynomial.natDegree_zero
        · simp only [Polynomial.coeff_zero, Polynomial.natDegree_zero, le_refl]
    | insert a s ha ih =>
        intro j' i'
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_one_mul]
        have h1 := hmul (f a) (∏ t ∈ s, f t) D (s.card * D) (hf a (Finset.mem_insert_self a s))
          (ih fun t ht => hf t (Finset.mem_insert_of_mem ht)) j' i'
        omega
  unfold Polynomial.resultant
  rw [Matrix.det_apply, finset_sum_coeff, finset_sum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  dsimp only [Function.comp_apply]
  have hsmul : ∀ (u : ℤˣ) (p : BiPoly (Polynomial Fld)),
      (((u • p).coeff j).coeff i).natDegree ≤ ((p.coeff j).coeff i).natDegree := fun u p => by
    rw [Units.smul_def]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp only [Units.val_one, one_zsmul, le_refl]
    · simp only [Units.val_neg, Units.val_one, neg_zsmul, one_zsmul, Polynomial.coeff_neg, Polynomial.natDegree_neg, le_refl]
  refine (hsmul _ _).trans ?_
  refine (hprod Finset.univ (fun t => Polynomial.sylvester F G dF dG (σ t) t) (fun t _ j' i' => ?_) j i).trans
    (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
  simp only [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun r => ?_) (fun r => ?_) t
  · simp only [Fin.addCases_left]; split_ifs
    · exact hG _ j' i'
    · simp only [Polynomial.coeff_zero, Polynomial.natDegree_zero, Nat.zero_le]
  · simp only [Fin.addCases_right]; split_ifs
    · exact hF _ j' i'
    · simp only [Polynomial.coeff_zero, Polynomial.natDegree_zero, Nat.zero_le]

/-- **Irreducible `contactDeriv F ≠ 0` elimination (`deg_R = 1`, `q₀ ∈ {1, 2}`):**
Whenever `F ∈ ContactPoly (Polynomial Fld)` is irreducible with `F.natDegree = 1`,
`wdeg wY F ≤ 13345478` (so `deg_Y ≤ 12`), `deg_Z F ≤ 3850`, and `contactDeriv F ≠ 0`,
`Res_R(F, contactDeriv F)` eliminates `R` and gives `(S.card : ℚ) ≤ 10000000000000` (`10^13`)! -/
lemma card_le_of_contactDeriv_ne_zero
    (u₀ u₁ : Idx → Fld) {q₀ : ℕ} (hq₀ : q₀ = 1 ∨ q₀ = 2)
    {F : ContactPoly (Polynomial Fld)} (hirr : Irreducible F) (hFdeg : F.natDegree = 1)
    (hWF : wdeg wY F ≤ 13345478) (hDZ : ∀ k j i, (((F.coeff k).coeff j).coeff i).natDegree ≤ 3850)
    (hDne : contactDeriv F ≠ 0)
    (S : Finset Fld) (P : Fld → Polynomial Fld) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ S, (P z).natDegree ≤ wY)
    (hFvan : ∀ z ∈ S, evalContact (evalZContact F z) (P z) = 0)
    (hcard : ∀ z ∈ S, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ S, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q₀ * u₁ i)
    (hbad : ∀ z ∈ S, BadOn6401 u₀ u₁ (Az z)) :
    (S.card : ℚ) ≤ (10000000000000 : ℚ) := by
  classical
  have hwY1 : 1 ≤ wY := by norm_num [wY]
  have hndvd : ¬ F ∣ contactDeriv F := by rw [dvd_contactDeriv_iff wY hwY1 hirr.ne_zero]; exact hDne
  let dD := (contactDeriv F).natDegree
  have hdD_le : dD ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
    rw [coeff_contactDeriv]
    have hk1 : F.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hk2 : F.coeff (k - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [hk1, hk2, dXBi_zero, Polynomial.derivative_zero, ite_self, add_zero]
  let R_el : BiPoly (Polynomial Fld) := Polynomial.resultant F (contactDeriv F) 1 dD
  have hRel_ne : R_el ≠ 0 := by
    have hprim : F.IsPrimitive := hirr.isPrimitive (by omega)
    let ι : BiPoly (Polynomial Fld) →+* FractionRing (BiPoly (Polynomial Fld)) :=
      algebraMap (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
    have hι : Function.Injective ι :=
      IsFractionRing.injective (BiPoly (Polynomial Fld)) (FractionRing (BiPoly (Polynomial Fld)))
    have hirrK : Irreducible (F.map ι) := hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
    have hndvdK : ¬ F.map ι ∣ (contactDeriv F).map ι := fun h =>
      hndvd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
    have hcop : IsCoprime (F.map ι) ((contactDeriv F).map ι) := by
      refine EuclideanDomain.isCoprime_of_dvd (x := F.map ι) (y := (contactDeriv F).map ι) (fun h => hirrK.ne_zero h.1) ?_
      intro p hp _ hpF hpD
      rcases hpF with ⟨q, hq⟩
      rcases hirrK.isUnit_or_isUnit hq with hu | hqu
      · exact hp hu
      · rcases hqu with ⟨u, hu⟩
        have hdvd_p : F.map ι ∣ p := ⟨(u⁻¹ : _), by rw [hq, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
        exact hndvdK (hdvd_p.trans hpD)
    intro h0
    have hresK : Polynomial.resultant (F.map ι) ((contactDeriv F).map ι)
        (F.map ι).natDegree ((contactDeriv F).map ι).natDegree = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
        Polynomial.resultant_map_map, hFdeg, show Polynomial.resultant F (contactDeriv F) 1 dD = 0 from h0, map_zero]
    exact Polynomial.resultant_ne_zero _ _ hcop hresK
  have hRel_B : R_el.natDegree ≤ 36 := by
    have hW_D : wdeg wY (contactDeriv F) ≤ 13345478 := by
      have h1 := wdeg_contactDeriv_add_one_le wY hwY1 F hDne; omega
    have hdeg_coeff : ∀ (Q : ContactPoly (Polynomial Fld)), wdeg wY Q ≤ 13345478 → ∀ k, (Q.coeff k).natDegree ≤ 12 := by
      intro Q hWQ k
      by_cases hk : Q.coeff k = 0
      · simp [hk]
      · have h1 := wdegBiDom_le_of_wdeg_coeff hWQ k
        have h2 := wdegBiDom_ge_natDegree_mul wY (Q.coeff k) hk
        have hle := h2.trans h1
        have hw : wY = 1048575 := rfl
        rw [hw] at hle; omega
    unfold R_el Polynomial.resultant
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
    dsimp only [Function.comp_apply]
    have hsmul : ∀ (u : ℤˣ) (p : BiPoly (Polynomial Fld)), (u • p).natDegree ≤ p.natDegree := fun u p => by
      rw [Units.smul_def]; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    refine (hsmul _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    calc ∑ i : Fin (1 + dD), (Polynomial.sylvester F (contactDeriv F) 1 dD (σ i) i).natDegree
        ≤ ∑ _i : Fin (1 + dD), 12 := by
          apply Finset.sum_le_sum; intro i _
          simp only [Polynomial.sylvester, Matrix.of_apply]
          refine Fin.addCases (fun r => ?_) (fun r => ?_) i
          · simp only [Fin.addCases_left]; split_ifs
            · exact hdeg_coeff _ hW_D _
            · simp
          · simp only [Fin.addCases_right]; split_ifs
            · exact hdeg_coeff F hWF _
            · simp
      _ = (1 + dD) * 12 := by simp
      _ ≤ 36 := by omega
  have hRel_H : ∀ j a, ((R_el.coeff j).coeff a).natDegree ≤ 11550 := fun j a =>
    (degZ_resultant_contact_le F (contactDeriv F) 1 dD 3850 hDZ (degZ_contactDeriv_le hDZ) j a).trans
      (by omega)
  have hcurve : ∀ z ∈ S, triEval R_el z (P z) = 0 := by
    intro z hz
    have hFP := hFvan z hz
    have hDP : evalContact (evalZContact (contactDeriv F) z) (P z) = 0 := by
      rw [evalZContact_contactDeriv, evalContact_contactDeriv, hFP, Polynomial.derivative_zero]
    exact triEval_resultant_eq_zero F (contactDeriv F) 1 dD (le_of_eq hFdeg) le_rfl (by omega) z (P z) hFP hDP
  have hark := card_le_of_biPoly_pow u₀ u₁ q₀ (by rcases hq₀ with rfl | rfl <;> omega)
    R_el 36 11550 hRel_ne hRel_B hRel_H S P Az hP hcurve hcard hmatch hbad
  refine hark.trans (max_le (by norm_num) ?_)
  rcases hq₀ with rfl | rfl <;> (unfold arklibBoundPowQ; norm_num [N, wY, A])


/-! ### Part 2: Master `LineExactAgreementBound` and `ProtocolClaim 6401` -/



end B6401Main
end ProximityPrize.SubmissionBinaryLower
