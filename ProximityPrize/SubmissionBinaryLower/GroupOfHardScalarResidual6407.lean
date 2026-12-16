import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import ProximityPrize.SubmissionBinaryLower.B6401QuotInterp
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularExceptions
import ProximityPrize.SubmissionBinaryLower.Binary6402Hybrid12
import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.P64Aux
import ProximityPrize.SubmissionBinaryLower.P64Charging
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7All
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
import Mathlib.Tactic

-- Source unit OrderCap.lean
section UnitOfOrderCap
set_option Elab.async false

-- merged module HardFactor
section Merged_HardFactor
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402HardFactor
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6402HybridP64 (linePow)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

structure Model (u₀ u₁ : I → K) (q : ℕ) where
  WF : ℕ
  fc : KerDIdx wY WF 1 → K[X]
  F : ContactPoly (Polynomial K)
  eq : F=∑ e,cC (fc e)*kerDBasisPoly e.1
  fw : wdeg wY F=WF
  qz : wYZ q F≤1811
  slope : F.natDegree=1
  invariant : contactDeriv F=0
  irreducible : Irreducible F
  lifted : Irreducible (liftCRat F)
  degree : ∀ j,(F.coeff j).natDegree≤5
  quartic : (F.coeff 1).natDegree=4
  lower : wY-1≤ WF
  k : I → ℕ
  ord : ∀ i,twOrdGE (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) (k i)
  exactOrd : ∀ i,∃ a b,a+b=k i ∧ twCoeff (B6402PrimarySystem.localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) fc) a b≠0

end ProximityPrize.SubmissionBinaryLower.B6402HardFactor

end Merged_HardFactor

-- merged module OrderCap
section Merged_OrderCap
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.BinaryOrderCap
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402PrimarySystem B6402FibreSlice P64LineOrder
open scoped BigOperators
set_option autoImplicit false

/-- On an irreducible slope-linear factor, a nonzero spatial fibre of
ordinate degree at most five cannot vanish to ordinate order seven. -/
theorem order_le_three {K : Type} [Field K] [CharP K 2] {w W k : ℕ} (hw : 0< w)
    (x : K) (y : K[X]) (fc : KerDIdx w W 1 → K[X]) (F : ContactPoly (Polynomial K))
    (he : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (hi : Irreducible F) (hs : F.natDegree=1)
    (hd : ∀ j,(F.coeff j).natDegree≤5) (ord : twOrdGE (localized x y fc) k) : k≤3 := by
  by_contra! big
  have h := biOrdGE_sf0_sf1_of_twOrdGE hw x y fc ord
  have van (l : ℕ) (hl : l=0 ∨ l=1) : ordinateHom x y (F.coeff l)=0 := by
    apply Polynomial.ext
    intro j
    rw [coeff_zero]
    by_cases low : j≤5
    · rw [ordinate_coeff,he]
      rcases hl with rfl | rfl
      · exact h.1 0 j (by omega)
      · exact h.2 0 j (by omega)
    · apply coeff_eq_zero_of_natDegree_lt
      change (taylor y (evalXAt (F.coeff l) x)).natDegree< j
      rw [natDegree_taylor]
      exact lt_of_le_of_lt (natDegree_map_le.trans (hd l)) (by omega)
  have h1 := van 1 (Or.inr rfl)
  change taylor y (evalXAt (F.coeff 1) x)=0 at h1
  exact nonzero_slice x y F hi hs ((taylor_eq_zero _ _).mp h1) (van 0 (Or.inl rfl))


end ProximityPrize.SubmissionBinaryLower.BinaryOrderCap

end Merged_OrderCap
end UnitOfOrderCap

-- Source unit Binary6407FarkasVerifier.lean
section UnitOfBinary6407FarkasVerifier
set_option Elab.async false

-- merged module Binary6407Hybrid0
section Merged_Binary6407Hybrid0

set_option Elab.async false
set_option maxHeartbeats 800000

/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01

Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`, generalized to arbitrary `q₀ ∈ {1, 2}`,
agreement threshold `A = 1479061`, and cofactor defect budget `Δ_max`).

Key improvements over P64's standalone C7 bound:
1. Exact completed-square profile bound (`(8(w - h·wY) - (2C₀ - wY - 2))² ≥ 0`), eliminating
   any quadratic `Δ_max²` penalty and giving `2 h w - h² wY - S₂ ≤ P₀ h² + 2 Δ_max h`.
2. Retaining `+ 2 h N_z` in `mass_lower` cancels `- 2 Δ_max h` via the 1-line factorization
   `N_eff (M₀ h² - 2 h (N_eff - N_z)) - M₀ h² N_z = h (N_eff - N_z) (M₀ h - 2 N_eff) ≥ 0`,
   valid across EVERY Frobenius descent step under the invariant `N_T ≤ |A_z| - wY ∨ N_T ≤ N_eff`.
3. Tight C7 single-line aggregate `6 d + 2 q h + 2` (saving 40% vs P64's `10 d`) with `q · h = q₀ · h_orig`
   invariant under Frobenius descent!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407HybridP64

open Polynomial ReedSolomon B6401Params B6401ListAndMCA
open BCHKSSubstitutionVanish P64LineOrder P64Incidence P64Cofactor P64Charging
open P64C6Coordinates P64C6TwistTransfer P64C6Incidence P64C6Exceptional P64Found
open P64C6Bessel P64C6Finite PolynomialDifferential
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators

local notation "Fld" => BinaryIRSProfile.Field
local notation "Idx" => BinaryIRSProfile.Index
local notation "Tri" => Polynomial (Polynomial (Polynomial Fld))
local notation "wd" => P64Caps.Weighted.weightedSupportDegree
local notation "yzd" => P64Caps.YZ.yzSupportDegree

def A : ℕ := 1479061
def BadOn6407 (u₀ u₁ : Idx → Fld) (Az : Finset Idx) : Prop :=
  ¬ ∃ p₀ p₁ : Fld[X], p₀.natDegree ≤ wY ∧ p₁.natDegree ≤ wY ∧
    ∀ i ∈ Az, p₀.eval (BinaryIRSProfile.domain i) = u₀ i ∧
      p₁.eval (BinaryIRSProfile.domain i) = u₁ i

noncomputable def linePow (u₀ u₁ : Idx → Fld) (q : ℕ) (i : Idx) : Fld[X] :=
  Polynomial.C (u₀ i) + Polynomial.X ^ q * Polynomial.C (u₁ i)

lemma linePow_natDegree_le (u₀ u₁ : Idx → Fld) (q : ℕ) (i : Idx) :
    (linePow u₀ u₁ q i).natDegree ≤ q := by
  unfold linePow
  refine natDegree_add_le_of_degree_le (by simp) ?_
  exact natDegree_mul_le.trans (by simp)

lemma eval_linePow (u₀ u₁ : Idx → Fld) (q : ℕ) (i : Idx) (z : Fld) :
    (linePow u₀ u₁ q i).eval z = u₀ i + z ^ q * u₁ i := by
  simp [linePow]; ring

lemma expand_linePow (u₀ u₁ : Idx → Fld) (q : ℕ) (i : Idx) :
    Polynomial.expand Fld 2 (linePow u₀ u₁ q i) = linePow u₀ u₁ (2 * q) i := by
  unfold linePow
  simp only [map_add, map_mul, map_pow, Polynomial.expand_C, Polynomial.expand_X, ← pow_mul]

lemma linePow_one_eq_lineOf (u₀ u₁ : Idx → Fld) (i : Idx) :
    linePow u₀ u₁ 1 i = P64Light.lineOf u₀ u₁ i := by
  simp [linePow, P64Light.lineOf]

def arklibBoundPowQ (q B H : ℕ) : ℚ :=
  let theta : ℚ := ((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)
  let psi : ℚ := 1 + (2 * (wY : ℚ) - 1) * (2 * (B : ℚ) - 1) + 2 * ((B - (2 * wY + 1) : ℕ) : ℚ)
  (2 * (B : ℚ) - 1) * (H : ℚ) + theta * ((q : ℚ) * (B : ℚ) + (H : ℚ) * psi) +
    (q : ℚ) * ((N - wY - 1 : ℕ) : ℚ) * (B : ℚ)

lemma ordinaryUnifiedPowerFactorAtOrHeight_le_pow (q B H : ℕ) :
    ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY + 1) ≤
      max (H : ℚ) (arklibBoundPowQ q B H) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_zero]
    exact le_max_left _ _
  · rw [ordinaryUnifiedPowerFactorAtOrHeight_of_pos N wY q B H A (wY + 1) hB]
    rw [ordinaryUnifiedPowerFactorAt_succ_eq N wY q B H A (by norm_num [wY, A]) (by norm_num [N, A])]
    have heq : ordinaryUnifiedPowerFactorRaw (((N - wY : ℕ) : ℚ) / ((A - wY : ℕ) : ℚ)) N wY q B H =
        arklibBoundPowQ q B H := by
      unfold ordinaryUnifiedPowerFactorRaw arklibBoundPowQ ordinaryPsi
      have hsub : B - 2 * wY - 1 = B - (2 * wY + 1) := by omega
      have hB1 : 1 ≤ 2 * B := by omega
      have hw1 : 1 ≤ 2 * wY := by norm_num [wY]
      rw [hsub]
      push_cast
      rw [Nat.cast_sub hB1, Nat.cast_sub hw1]
      push_cast
      ring
    rw [heq]
    exact le_max_right _ _

theorem card_le_of_biPoly_pow
    (u₀ u₁ : Idx → Fld) (q : ℕ) (hq : 1 ≤ q)
    (R : Tri) (B H : ℕ) (hR : R ≠ 0) (hB : R.natDegree ≤ B)
    (hH : ∀ j a, ((R.coeff j).coeff a).natDegree ≤ H)
    (Vs : Finset Fld) (P : Fld → Fld[X]) (Az : Fld → Finset Idx)
    (hP : ∀ z ∈ Vs, (P z).natDegree ≤ wY)
    (hcurve : ∀ z ∈ Vs, triEval R z (P z) = 0)
    (hcard : ∀ z ∈ Vs, A ≤ (Az z).card)
    (hmatch : ∀ z ∈ Vs, ∀ i ∈ Az z, (P z).eval (BinaryIRSProfile.domain i) = u₀ i + z ^ q * u₁ i)
    (hbad : ∀ z ∈ Vs, BadOn6407 u₀ u₁ (Az z)) :
    (Vs.card : ℚ) ≤ max (H : ℚ) (arklibBoundPowQ q B H) := by
  let dom : Fin BinaryIRSProfile.domainSize ↪ Fld := BinaryIRSProfile.domain
  let u₀' : Fin BinaryIRSProfile.domainSize → Fld := u₀
  let u₁' : Fin BinaryIRSProfile.domainSize → Fld := u₁
  let values : Fin (q + 1) → Fin BinaryIRSProfile.domainSize → Fld :=
    fun t => if t.val = 0 then u₀' else if t.val = q then u₁' else 0
  have hword : ∀ z : Fld, powerBatchedWord (ℓ := q) values z = fun i => u₀' i + z ^ q * u₁' i := by
    intro z
    funext i
    unfold powerBatchedWord
    rw [Fin.sum_univ_succ]
    simp only [values, Fin.val_zero, ↓reduceIte, pow_zero, one_mul, Fin.val_succ, Nat.succ_ne_zero]
    congr 1
    let last : Fin q := ⟨q - 1, by omega⟩
    rw [Finset.sum_eq_single last]
    · have hval : last.val + 1 = q := by dsimp [last]; omega
      simp [hval]
    · intro b _ hb
      have hne : b.val + 1 ≠ q := by
        intro h; apply hb; exact Fin.ext (by dsimp [last]; omega)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ last) h
  have hQne : biPolyToDiffPoly R ≠ 0 := biPolyToDiffPoly_ne_zero hR
  have hdeg : (biPolyToDiffPoly R).degreeOf (some 0) ≤ B :=
    (degreeOf_biPolyToDiffPoly_le R).trans hB
  have hht : MvPolynomial.CoeffNatDegreeLE (biPolyToDiffPoly R) H :=
    coeffNatDegreeLE_biPolyToDiffPoly R hH
  obtain ⟨ex, hexcard, hgood⟩ := ReedSolomon.exists_baseExceptional_ordinaryPowerEquation
    (n := BinaryIRSProfile.domainSize) (ℓ := q) dom values
    (biPolyToDiffPoly R) wY H B (wY + 1) A
    hQne (by norm_num [wY]) (by norm_num [wY]) (by norm_num [wY, A]) hht hdeg
  have hsub : Vs ⊆ ex := by
    intro z hz
    by_contra hzex
    have hPdeg : (P z).degree < (wY + 1 : ℕ) := by
      by_cases h0 : P z = 0
      · simp [h0]
      · exact (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm =>
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP z hz) (by omega))
    have hdiff : differentialSpecialization (challengeSpecialization (biPolyToDiffPoly R) z) (P z) = 0 := by
      rw [differentialSpecialization_biPolyToDiffPoly]
      exact hcurve z hz
    have hagree : A ≤ (polynomialAgreementSet dom
        (powerBatchedWord (ℓ := q) values z) (P z)).card := by
      refine (hcard z hz).trans (Finset.card_le_card ?_)
      intro i hi
      exact (ReedSolomon.mem_polynomialAgreementSet dom
        (powerBatchedWord (ℓ := q) values z) (P z) i).mpr (by rw [hword]; exact hmatch z hz i hi)
    obtain ⟨Pvec, hPvec_deg, _, hPvec_ag⟩ := hgood z hzex (P z) hPdeg hdiff hagree
    apply hbad z hz
    refine ⟨Pvec 0, Pvec ⟨q, by omega⟩, ?_, ?_, ?_⟩
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg 0) le_rfl
    · exact P64Shorten.natDegree_le_of_degree_lt_nat (hPvec_deg ⟨q, by omega⟩) le_rfl
    · intro i hi
      have hmem : (i : Fin BinaryIRSProfile.domainSize) ∈ polynomialAgreementSet dom
          (powerBatchedWord (ℓ := q) values z) (P z) :=
        (ReedSolomon.mem_polynomialAgreementSet dom
          (powerBatchedWord (ℓ := q) values z) (P z) i).mpr (by rw [hword]; exact hmatch z hz i hi)
      have hdom_eq : ∀ h, dom.trans ⟨RingHom.id Fld, h⟩ = dom := fun _ => by ext j; rfl
      have hval_eq : (fun t j => (RingHom.id Fld) (values t j)) = values := rfl
      rw [hdom_eq, hval_eq] at hPvec_ag
      rw [hPvec_ag] at hmem
      have hmem' := (ReedSolomon.mem_commonCurveAgreementSet dom values Pvec i).mp hmem
      have h0 := hmem' 0
      have hq' := hmem' ⟨q, by omega⟩
      simp only [values, Fin.val_zero, ↓reduceIte, show q ≠ 0 by omega] at h0 hq'
      exact ⟨h0, hq'⟩
  have hle : (Vs.card : ℚ) ≤ (ex.card : ℚ) := by exact_mod_cast Finset.card_le_card hsub
  have hexcard' : (ex.card : ℚ) ≤ ordinaryUnifiedPowerFactorAtOrHeight N wY q B H A (wY + 1) := by
    simpa only [show BinaryIRSProfile.domainSize = N from rfl] using hexcard
  exact hle.trans (hexcard'.trans (ordinaryUnifiedPowerFactorAtOrHeight_le_pow q B H))

theorem cert220000_6407 :
    ReedSolomon.HiddenDerivative.IsJohnsonWeightedCertificate 1865986 817409 1247895 24 36 610 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [ReedSolomon.HiddenDerivative.johnsonWeightedR,
      ReedSolomon.HiddenDerivative.johnsonWeightedU,
      ReedSolomon.HiddenDerivative.johnsonWeightedN,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · simp only [ReedSolomon.HiddenDerivative.johnsonWeightedHeight,
      ReedSolomon.HiddenDerivative.johnsonWeightedHeightInt,
      ReedSolomon.HiddenDerivative.johnsonWeightedMoment,
      ReedSolomon.HiddenDerivative.johnsonWeightedSlope,
      ReedSolomon.HiddenDerivative.johnsonWeightedR,
      ReedSolomon.HiddenDerivative.johnsonWeightedU,
      ReedSolomon.HiddenDerivative.johnsonWeightedN,
      ReedSolomon.HiddenDerivative.johnsonWeightedW,
      ReedSolomon.HiddenDerivative.johnsonWeightedT,
      Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num

theorem count220000_6407 :
    ReedSolomon.HiddenDerivative.johnsonWeightedRefinedExceptionCount 1865986 817409 1247895 36 610 ≤
      174467966062 := by
  simp only [ReedSolomon.HiddenDerivative.johnsonWeightedRefinedExceptionCount]
  norm_num
end B6407HybridP64
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407Hybrid0

-- merged module Binary6407FarkasVerifier
section Merged_Binary6407FarkasVerifier

set_option Elab.async false

/-!
# Exact multi-`(m, s)` pigeonhole Farkas verifier & ArkLib budget checker

This module provides ONE unified, 100% kernel-verified Farkas + pigeonhole + ArkLib checker
used by all four certificate tables (`B6401CertsT1`, `T2`, `T3`, `T4`).

Mathematical theorem (`exists_active_ms_of_farkas`):
Suppose on an interval `c ∈ [cLo, cHi]` we have:
- a nonnegative class distribution `μ : Fin P → ℚ` with `∑ p, μ p = 1`,
- an optional nonnegative tail excess `T_tail ≥ 0`,
- `R` linear upper-bound constraints `∑ p, B6407HybridP64.A[r, p] * μ p + Atail[r] * T_tail ≤ B0[r] + B1[r] * c`,
- `J` candidate `(m_j, s_j)` pairs with weights `x_j ≥ 0` (`∑ j, x_j = 1`), thresholds `δ_j > 0`,
  affine lower bounds `V0[j] + V1[j] * c ≤ vquot(j, c)`, class costs `C[j, p]`, and tail slope `Ctail[j]`.

If the Farkas multipliers `λ : Fin R → ℚ` (`λ_r ≥ 0`) and `ν : ℚ` satisfy:
1. `∀ p, ∑ j, x_j * C[j, p] ≤ ν + ∑ r, λ_r * B6407HybridP64.A[r, p]`,
2. `∑ j, x_j * Ctail[j] ≤ ∑ r, λ_r * Atail[r]`,
3. At BOTH endpoints `c ∈ {cLo, cHi}`:
   `ν + ∑ r, λ_r * (B0[r] + B1[r] * c) < ∑ j, x_j * (V0[j] + V1[j] * c - δ_j)`,

then there exists `j : Fin J` with `x_j > 0` such that:
  `δ_j < (V0[j] + V1[j] * c) - (∑ p, C[j, p] * μ p + Ctail[j] * T_tail)`!

Every active `(m_j, s_j)` then feeds directly into `exists_quotient_contact_interpolant` with
`D_Z'` achieving `arklibBoundQ B H < cap`!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6407FarkasVerifier

open B6401Params B6401ContactKerD
open scoped BigOperators

/-! ### Exact ArkLib bound and quotient-interpolation surplus bridge -/


/-- Exact rational lower bound on `(varsKerDExact wY (2*B6407HybridP64.A*m-1) s - varsKerDExact wY (2*B6407HybridP64.A*m-1 - ⌊c*wY⌋) (s-d)) / (N * m^2)`. -/
def vquotLbQ (d m s : ℕ) (c : ℚ) : ℚ :=
  let W := 2 * B6407HybridP64.A * m - 1
  ((varsKerDExact wY W s : ℚ) - varsKerDUpperQ wY ((W : ℚ) - c * (wY : ℚ)) (s - d)) /
    ((N : ℚ) * (m : ℚ) * (m : ℚ))

/-- Concavity of `vquotLbQ d m s` in `c`: on `[cLo, cHi]`, `vquotLbQ d m s c` lies above the
secant line connecting its values at `cLo` and `cHi`! -/
theorem vquotLbQ_ge_secant (d m s : ℕ) (hm : 0 < m) {cLo cHi c : ℚ}
    (hlo : cLo ≤ c) (hhi : c ≤ cHi) (hlt : cLo < cHi) :
    let t := (c - cLo) / (cHi - cLo)
    (1 - t) * vquotLbQ d m s cLo + t * vquotLbQ d m s cHi ≤ vquotLbQ d m s c := by
  intro t
  have hden : (0 : ℚ) < cHi - cLo := sub_pos.mpr hlt
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hhi cLo)
  have hW_eq : ((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ) =
      (1 - t) * (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) +
      t * (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) := by
    have hc : c = (1 - t) * cLo + t * cHi := by
      dsimp [t]; field_simp [hden.ne']; ring
    conv_lhs => rw [hc]
    ring
  have hconv := varsKerDUpperQ_convex wY (s - d) (by norm_num [wY, D])
    (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ))
    (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) t ht0 ht1
  rw [← hW_eq] at hconv
  have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have hN : (0 : ℚ) < N := by norm_num [N]
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  unfold vquotLbQ
  rw [show (1 - t) * (((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s : ℚ) -
        varsKerDUpperQ wY (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) (s - d)) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ))) +
      t * (((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s : ℚ) -
        varsKerDUpperQ wY (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) (s - d)) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ))) =
      ((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s : ℚ) -
        ((1 - t) * varsKerDUpperQ wY (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) (s - d) +
         t * varsKerDUpperQ wY (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) (s - d))) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le

/-- `vquotLbQ d m s c` is a valid rational lower bound on the exact integer quotient difference
whenever `c * wY ≤ W_F` (in particular for `c = W_F / wY`, where equality holds)! -/
theorem vquotLbQ_le_exact (d m s W_F : ℕ) (hm : 0 < m) (hW : W_F ≤ 2 * B6407HybridP64.A * m - 1)
    {c : ℚ} (hc : c * (wY : ℚ) ≤ (W_F : ℚ)) :
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s - varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) : ℕ) : ℚ) /
      ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
  have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have hN : (0 : ℚ) < N := by norm_num [N]
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  have hwYpos : 0 < wY := by norm_num [wY, D]
  have hsub_le : ((2 * B6407HybridP64.A * m - 1 - W_F : ℕ) : ℚ) ≤ ((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ) := by
    rw [Nat.cast_sub hW]; linarith
  have hup : (varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) : ℚ) ≤
      varsKerDUpperQ wY (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ)) (s - d) :=
    varsKerDExact_le_upperQ wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d)
      (((2 * B6407HybridP64.A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ)) hwYpos hsub_le
  have hsub_nat : ((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s : ℚ) -
      (varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) : ℚ)) ≤
      ((varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s - varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) : ℕ) : ℚ) := by
    by_cases hle : varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) ≤ varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s
    · rw [Nat.cast_sub hle]
    · have h0 : varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s - varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) = 0 := by omega
      rw [h0, Nat.cast_zero]
      have : (varsKerDExact wY (2 * B6407HybridP64.A * m - 1) s : ℚ) ≤ (varsKerDExact wY (2 * B6407HybridP64.A * m - 1 - W_F) (s - d) : ℚ) := by
        exact_mod_cast le_of_not_ge hle
      linarith
  unfold vquotLbQ
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le

/-! ### Multi-`(m, s)` Farkas + Pigeonhole core theorem -/



end B6407FarkasVerifier
end ProximityPrize.SubmissionBinaryLower

end Merged_Binary6407FarkasVerifier
end UnitOfBinary6407FarkasVerifier

-- Source unit HardScalarResidual6407.lean
section UnitOfHardScalarResidual6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params hiding A
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402HardFactor B6402PrimarySystem B6402SeedCoordinates B6402MixedDegree
open B6407HybridP64 (A linePow)
open B6401FactorBound (cLiftZ G_val)

open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index

def fits (u : I → K) (P : K[X]) : Finset I :=
  Finset.univ.filter fun i => P.eval (BinaryIRSProfile.domain i)=u i

def RemainingScalar : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤ f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤ wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<20972) → S.card≤91680

def RemainingScalarOnAt (cap : ℕ) (accept : (I → K) → K[X] → Prop) : Prop :=
  ∀ (u : I → K) (F₀ : ContactPoly K) (f : Model u (fun _=>0) 1),
    f.F=cLiftZ F₀ → 5242874≤ f.WF → (f.WF:ℚ)/wY<28/5 →
    resultant (F₀.coeff 0) (F₀.coeff 1) 5 4≠0 →
    ∀ (S : Finset (K[X])), (∀ P∈S,P.natDegree≤ wY) →
      (∀ P∈S,A≤(fits u P).card) → (∀ P∈S,evalContact F₀ P=0) →
      (∀ P∈S,G_val f.WF f.k (fits u P)<20972) → (∀ P∈S,accept u P) → S.card≤ cap

abbrev RemainingScalarOn (accept : (I → K) → K[X] → Prop) : Prop :=
  RemainingScalarOnAt 91680 accept

end ProximityPrize.SubmissionBinaryLower.B6407HardScalarResidual
end UnitOfHardScalarResidual6407
