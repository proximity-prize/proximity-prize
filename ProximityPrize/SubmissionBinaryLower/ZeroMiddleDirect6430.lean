import ProximityPrize.SubmissionBinaryLower.ProfileTowerMinors6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleBootstrapNative6407
import ProximityPrize.SubmissionBinaryLower.NativePlaceDegree6407
import ProximityPrize.SubmissionBinaryLower.H16TotalNativeFailure6407

/-!
# Direct Zero-Middle Resultant Row `(Z)`

Score-independent proof of the direct resultant inequality when `D.gj 1 = 0` and `∀ i, D.k i ≤ 3`:
`8 * (D.W_F - 5242874) + 12 * D.n0 + 7 * D.n1 ≥ 2097176 + 16 * D.n3 + nativeExceptional D`.

Uses only:
1. The existing native syzygy `KerD45Syzygy D` (`ResY = H1 * Q2(X^2)^2`, `native_Wronskians`,
   `syzygy_derivative`, `gj_derivative`, `local_shifted_ords`, `native_receiver_power`,
   `natDegree_ResY_le_col1`);
2. The fourth normal form `c / a + (V / δ)^4 = M^3 * R^4 + M^4 * T^4`.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6430ZeroMiddleDirect

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY N Ndom)
open B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407Table4Common.KerD45Syzygy
open B6407ExteriorNative B6407TerminalResultant B6407ProfileTowerMinors B6407ZeroMiddle
open B6407NativePlace (sum_multiplicities_le_degree sum_multiplicities_eq_degree)
open B6407H16Total (nativeExceptional)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

private theorem char2_pow4_add {R : Type*} [CommRing R] [CharP R 2] (u v : R) :
    (u + v) ^ 4 = u ^ 4 + v ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, add_pow_char _ _ 2, add_pow_char _ _ 2,
    ← pow_mul, ← pow_mul]

private theorem char2_derivative_sq {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    (p ^ 2).derivative = 0 := by
  have h2 : ((2 : ℕ) : R) = 0 := CharP.cast_eq_zero R 2
  rw [derivative_pow, h2, map_zero, zero_mul, zero_mul]

private theorem char2_derivative_pow4 {R : Type*} [CommRing R] [CharP R 2] (p : R[X]) :
    (p ^ 4).derivative = 0 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact char2_derivative_sq _

private theorem delta_ne_zero {D : KerD45Data} (S : KerD45Syzygy D) :
    S.p.comp (X ^ 2) ≠ 0 :=
  fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z)

private theorem zero_middle_M21_M10_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) :
    S.M21 = 0 ∧ S.M10 = 0 := by
  have dn : S.p.comp (X ^ 2) ≠ 0 := delta_ne_zero S
  obtain ⟨ab, _, bc⟩ := native_Wronskians S
  rw [mid, mul_zero, derivative_zero] at ab
  rw [mid, zero_mul, derivative_zero] at bc
  exact ⟨(comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp ab.symm).resolve_left dn),
    (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp bc.symm).resolve_left dn)⟩

private theorem zero_middle_Pj1_Bj1_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) :
    D.Pj 1 = 0 ∧ D.Bj 1 = 0 := by
  have hb : D.Bj 1 = 0 := by
    have h := gj_derivative D 1
    rw [mid, derivative_zero] at h
    exact (comp_X_sq_eq_zero_iff _).mp h.symm
  have hp : D.Pj 1 = 0 := by
    have h := syzygy_derivative S 1
    rw [mid, zero_mul, derivative_zero] at h
    exact (comp_X_sq_eq_zero_iff _).mp ((mul_eq_zero.mp h.symm).resolve_left (delta_ne_zero S))
  exact ⟨hp, hb⟩

/-- Core polynomial identities `(1)` at any shift `y : K` when `D.gj 1 = 0`. -/
theorem zero_middle_resultant_identity {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (y : K) :
    let a := D.gj 2
    let C₀ := D.gj 0 + a * C (y ^ 4)
    let B := (D.A0sh y 2).comp (X ^ 2)
    let L₀ := (D.A0sh y 0).comp (X ^ 2)
    let W := (a * D.gj 0).derivative
    let δ := S.p.comp (X ^ 2)
    let U := S.M20.comp (X ^ 2)
    W = δ * U ∧
    (a * C₀).derivative = W ∧
    W ≠ 0 ∧
    C₀ ≠ 0 ∧
    a * L₀ + C₀ * B = (S.R + C y * δ) * U ∧
    D.ResY = a * (a * L₀ + C₀ * B) ^ 4 + C₀ * W ^ 4 := by
  dsimp only
  set a := D.gj 2
  set c := D.gj 0
  set C₀ := c + a * C (y ^ 4)
  set B := (D.A0sh y 2).comp (X ^ 2)
  set L₀ := (D.A0sh y 0).comp (X ^ 2)
  set W := (a * c).derivative
  set δ := S.p.comp (X ^ 2)
  set U := S.M20.comp (X ^ 2)
  have dn : δ ≠ 0 := delta_ne_zero S
  have hW : W = δ * U := (native_Wronskians S).2.1
  have hAC : (a * C₀).derivative = W := by
    have h1 : a * C₀ = a * c + a ^ 2 * C (y ^ 4) := by dsimp [C₀]; ring
    have h2 : (a ^ 2 * C (y ^ 4)).derivative = 0 := by
      rw [derivative_mul, char2_derivative_sq, derivative_C, zero_mul, mul_zero, add_zero]
    rw [h1, derivative_add, h2, add_zero]
  obtain ⟨hM21, hM10⟩ := zero_middle_M21_M10_zero S mid
  have hQ2 : S.Q2 = S.M20 ^ 2 := by
    unfold KerD45Syzygy.Q2
    rw [hM21, hM10, mul_zero, add_zero]
  have hResU : D.ResY = S.H1 * U ^ 4 := by
    rw [S.ResY_eq_H1_mul_Q2_sq, hQ2, pow_comp]
    dsimp [U]
    ring
  have hUn : U ≠ 0 := by
    intro z
    apply D.ResY_ne_zero
    rw [hResU, z, zero_pow (by decide), mul_zero]
  have hWn : W ≠ 0 := by
    rw [hW]
    exact mul_ne_zero dn hUn
  have hCn : C₀ ≠ 0 := by
    intro z
    apply hWn
    rw [← hAC, z, mul_zero, derivative_zero]
  obtain ⟨hP1, hB1⟩ := zero_middle_Pj1_Bj1_zero S mid
  have hB : B = (D.Pj 2).comp (X ^ 2) + C y * a.derivative := by
    dsimp [B, a]
    unfold KerD45Data.A0sh KerD45Data.Bsh
    simp only [Fin.val_two, add_comp, mul_comp, C_comp, ← gj_derivative D 2]
  have hCderiv : C₀.derivative = c.derivative + C (y ^ 4) * a.derivative := by
    dsimp [C₀]
    rw [derivative_add, derivative_mul, derivative_C, mul_zero, add_zero]
    ring
  have hL : L₀ = (D.Pj 0).comp (X ^ 2) + C (y ^ 4) * (D.Pj 2).comp (X ^ 2) +
      C y * C₀.derivative := by
    dsimp [L₀]
    rw [hCderiv]
    unfold KerD45Data.A0sh KerD45Data.Bsh
    simp only [Fin.val_zero, hP1, hB1, mul_zero, add_zero, add_comp, mul_comp, C_comp,
      ← gj_derivative D 0, ← gj_derivative D 2]
    dsimp [a, c]
  have hMid : a * L₀ + C₀ * B = (S.R + C y * δ) * U := by
    apply mul_left_cancel₀ dn
    have hP0 : δ * (D.Pj 0).comp (X ^ 2) = c.derivative * S.R + c * S.R.derivative := by
      have h := syzygy_derivative S 0
      rw [derivative_mul] at h
      exact h.symm
    have hP2 : δ * (D.Pj 2).comp (X ^ 2) = a.derivative * S.R + a * S.R.derivative := by
      have h := syzygy_derivative S 2
      rw [derivative_mul] at h
      exact h.symm
    have hWexp : δ * U = a.derivative * C₀ + a * C₀.derivative := by
      rw [← hW, ← hAC, derivative_mul]
    have hδL : δ * L₀ = C₀.derivative * S.R + C₀ * S.R.derivative + C y * δ * C₀.derivative := by
      rw [hL]
      have hmul : δ * ((D.Pj 0).comp (X ^ 2) + C (y ^ 4) * (D.Pj 2).comp (X ^ 2) +
          C y * C₀.derivative) =
          (δ * (D.Pj 0).comp (X ^ 2)) + C (y ^ 4) * (δ * (D.Pj 2).comp (X ^ 2)) +
          C y * δ * C₀.derivative := by ring
      rw [hmul, hP0, hP2, hCderiv]
      dsimp [C₀]
      ring
    have hδB : δ * B = a.derivative * S.R + a * S.R.derivative + C y * δ * a.derivative := by
      rw [hB]
      have hmul : δ * ((D.Pj 2).comp (X ^ 2) + C y * a.derivative) =
          (δ * (D.Pj 2).comp (X ^ 2)) + C y * δ * a.derivative := by ring
      rw [hmul, hP2]
    have hLHS : δ * (a * L₀ + C₀ * B) = a * (δ * L₀) + C₀ * (δ * B) := by ring
    have hRHS : δ * ((S.R + C y * δ) * U) = (S.R + C y * δ) * (δ * U) := by ring
    rw [hLHS, hRHS, hδL, hδB, hWexp]
    have h2 : (2 : K[X]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination h2 * (a * C₀ * S.R.derivative)
  have hH1 : S.H1 = a * (S.R + C y * δ) ^ 4 + C₀ * δ ^ 4 := by
    unfold KerD45Syzygy.H1
    rw [mid, mul_zero, add_zero, char2_pow4_add, mul_pow, ← map_pow]
    dsimp [C₀, δ, a, c]
    have h2 : (2 : K[X]) = 0 := CharP.cast_eq_zero _ 2
    linear_combination -h2 * (a * C (y ^ 4) * δ ^ 4)
  have hRes : D.ResY = a * (a * L₀ + C₀ * B) ^ 4 + C₀ * W ^ 4 := by
    rw [hResU, hH1, hMid, hW]
    ring
  exact ⟨hW, hAC, hWn, hCn, hMid, hRes⟩

/-- Polynomial consequence of differentiating the fourth normal form when `D.gj 1 = 0`:
`W * d^4 = C μ * a^2 * Ndom^2 * r^4` for nonzero `d, r : K[X]` and `μ ≠ 0`. -/
theorem zero_middle_normal_form_derivative {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4) :
    ∃ (μ : K) (d r : K[X]), μ ≠ 0 ∧ d ≠ 0 ∧ r ≠ 0 ∧
      (D.gj 2 * D.gj 0).derivative * d ^ 4 = C μ * (D.gj 2) ^ 2 * Ndom ^ 2 * r ^ 4 := by
  set a := D.gj 2
  set c := D.gj 0
  set δ := S.p.comp (X ^ 2)
  set M := Ndom
  set W := (a * c).derivative
  have hWn : W ≠ 0 := (zero_middle_resultant_identity S mid 0).2.2.1
  have dn : δ ≠ 0 := delta_ne_zero S
  have an : a ≠ 0 := D.g2_ne_zero
  obtain ⟨rN, rD, hrD, hR⟩ := IsFractionRing.div_surjective (A := K[X]) R
  obtain ⟨tN, tD, htD, hT⟩ := IsFractionRing.div_surjective (A := K[X]) T
  have hrDn : rD ≠ 0 := nonZeroDivisors.ne_zero hrD
  have htDn : tD ≠ 0 := nonZeroDivisors.ne_zero htD
  set d := rD * tD
  set r' := rN * tD
  set t' := tN * rD
  have hdn : d ≠ 0 := mul_ne_zero hrDn htDn
  have inj : Function.Injective planeMap := IsFractionRing.injective K[X] E
  have nz (p : K[X]) (hp : p ≠ 0) : planeMap p ≠ 0 :=
    fun h => hp (inj (h.trans (map_zero planeMap).symm))
  have hR' : R = planeMap r' / planeMap d := by
    rw [← hR]
    dsimp [r', d]
    rw [map_mul, map_mul]
    have h1 := nz rD hrDn
    have h2 := nz tD htDn
    field_simp
  have hT' : T = planeMap t' / planeMap d := by
    rw [← hT]
    dsimp [t', d]
    rw [map_mul, map_mul]
    have h1 := nz rD hrDn
    have h2 := nz tD htDn
    field_simp
  have hEval : (D.f1.map planeMap).eval (planeValue S) =
      planeMap a * (planeMap S.R / planeMap δ) ^ 4 + planeMap c := by
    rw [(mapped_native_contact_forms S).1]
    simp only [quartic, eval_add, eval_mul, eval_C, eval_pow, eval_X, mid, map_zero, zero_mul,
      add_zero]
    rfl
  rw [hEval, hR', hT'] at normal
  have hClearE : planeMap (a * c * (δ * d) ^ 4 + a ^ 2 * (S.R * d) ^ 4) =
      planeMap (a ^ 2 * M ^ 3 * (r' * δ) ^ 4 + a ^ 2 * M ^ 4 * (t' * δ) ^ 4) := by
    have han := nz a an
    have hdnE := nz d hdn
    have hδn := nz δ dn
    simp only [map_add, map_mul, map_pow]
    field_simp at normal
    linear_combination planeMap a * normal
  have hClear : a * c * (δ * d) ^ 4 + a ^ 2 * (S.R * d) ^ 4 =
      a ^ 2 * M ^ 3 * (r' * δ) ^ 4 + a ^ 2 * M ^ 4 * (t' * δ) ^ 4 :=
    inj hClearE
  have hDeriv := congrArg Polynomial.derivative hClear
  have hM3 : (M ^ 3).derivative = M ^ 2 * M.derivative := by
    rw [show M ^ 3 = M ^ 2 * M by ring, derivative_mul, char2_derivative_sq M, zero_mul, zero_add]
  simp only [derivative_add, derivative_mul, char2_derivative_pow4, char2_derivative_sq,
    hM3, mul_zero, zero_mul, add_zero, zero_add] at hDeriv
  obtain ⟨hMd, hμn, _⟩ := B6407ExteriorNative.locator_structure
  rw [hMd] at hDeriv
  have hWdef : W = a.derivative * c + a * c.derivative := derivative_mul
  have hFactor : δ ^ 4 * (W * d ^ 4) = δ ^ 4 * (C (Ndom.coeff 1) * a ^ 2 * M ^ 2 * r' ^ 4) := by
    rw [hWdef]
    linear_combination hDeriv
  have hEq : W * d ^ 4 = C (Ndom.coeff 1) * a ^ 2 * M ^ 2 * r' ^ 4 :=
    mul_left_cancel₀ (pow_ne_zero 4 dn) hFactor
  have hr'n : r' ≠ 0 := by
    intro z
    have h0 : W * d ^ 4 = 0 := by rw [hEq, z, zero_pow (by decide), mul_zero]
    exact mul_ne_zero hWn (pow_ne_zero 4 hdn) h0
  exact ⟨Ndom.coeff 1, d, r', hμn, hdn, hr'n, hEq⟩

section PolyHelpers

variable {F : Type*} [Field F]

private theorem rootMultiplicity_pow_eq (p : F[X]) (hp : p ≠ 0) (x : F) (n : ℕ) :
    (p ^ n).rootMultiplicity x = n * p.rootMultiplicity x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih,
      Nat.succ_mul]

private theorem rootMultiplicity_derivative_ge (p : F[X]) (x : F) (hp' : p.derivative ≠ 0) :
    p.rootMultiplicity x - 1 ≤ p.derivative.rootMultiplicity x := by
  set k := p.rootMultiplicity x with hk
  by_cases h0 : k = 0
  · omega
  · have hdvd : (X - C x) ^ k ∣ p := hk ▸ pow_rootMultiplicity_dvd p x
    rcases hdvd with ⟨q, hq⟩
    have hpow : (X - C x) ^ k = (X - C x) ^ (k - 1) * (X - C x) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), pow_succ]
    have hderiv : (X - C x) ^ (k - 1) ∣ p.derivative := by
      rw [hq, derivative_mul, derivative_pow]
      refine dvd_add ?_ ?_
      · refine ⟨C (k : F) * (X - C x).derivative * q, ?_⟩
        ring
      · rw [hpow]
        exact ⟨(X - C x) * q.derivative, by ring⟩
    exact (Polynomial.le_rootMultiplicity_iff hp').mpr hderiv

private theorem rootMultiplicity_derivative_eq_zero_of_one (p : F[X]) (x : F)
    (hp : p ≠ 0) (h1 : p.rootMultiplicity x = 1) :
    p.derivative.rootMultiplicity x = 0 := by
  have hdvd : (X - C x) ^ 1 ∣ p := h1 ▸ pow_rootMultiplicity_dvd p x
  rw [pow_one] at hdvd
  rcases hdvd with ⟨q, hq⟩
  have hqn : q.eval x ≠ 0 := by
    intro hqz
    have hqdvd : X - C x ∣ q := dvd_iff_isRoot.mpr hqz
    have h2 : (X - C x) ^ 2 ∣ p := by
      rw [hq, sq]
      exact mul_dvd_mul_left _ hqdvd
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr h2
    omega
  have hev : p.derivative.eval x ≠ 0 := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    exact hqn
  exact Polynomial.rootMultiplicity_eq_zero hev

private theorem rootMultiplicity_C_ne_zero (u : F) (hu : u ≠ 0) (x : F) :
    (C u).rootMultiplicity x = 0 :=
  Polynomial.rootMultiplicity_eq_zero (by simpa using hu)

private theorem rootMultiplicity_eq_one_of_deriv_ne_zero [CharP F 2] (p : F[X]) (x : F)
    (hp : p ≠ 0) (hroot : p.IsRoot x) (hderiv : p.derivative.eval x ≠ 0) :
    p.rootMultiplicity x = 1 := by
  have hge : 1 ≤ p.rootMultiplicity x := (rootMultiplicity_pos hp).mpr hroot
  have hle : p.rootMultiplicity x ≤ 1 := by
    by_contra hgt
    have h2 : (X - C x) ^ 2 ∣ p :=
      (pow_dvd_pow _ (by omega : 2 ≤ p.rootMultiplicity x)).trans (pow_rootMultiplicity_dvd p x)
    rcases h2 with ⟨q, hq⟩
    apply hderiv
    rw [hq, derivative_mul, char2_derivative_sq, zero_mul, zero_add,
      eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by decide), zero_mul]
  omega

end PolyHelpers

private theorem Ndom_ne_zero : Ndom ≠ 0 := by
  obtain ⟨hMd, hμn, _⟩ := B6407ExteriorNative.locator_structure
  intro z
  have hz : Ndom.derivative = 0 := by rw [z, derivative_zero]
  exact hμn (C_eq_zero.mp (hMd.symm.trans hz))

private theorem rootMultiplicity_Ndom_node (i : I) :
    (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i)) = 1 := by
  have hMn : Ndom.map ι ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr Ndom_ne_zero
  have hroot : (Ndom.map ι).IsRoot (ι (BinaryIRSProfile.domain i)) := by
    rw [IsRoot, eval_map_apply, B6407ExteriorNative.locator_root i, map_zero]
  have hderiv : (Ndom.map ι).derivative.eval (ι (BinaryIRSProfile.domain i)) ≠ 0 := by
    obtain ⟨hMd, hμn, _⟩ := B6407ExteriorNative.locator_structure
    rw [derivative_map, hMd, Polynomial.map_C, eval_C]
    exact fun z => hμn (ι.injective (z.trans (map_zero ι).symm))
  exact rootMultiplicity_eq_one_of_deriv_ne_zero (Ndom.map ι) _ hMn hroot hderiv

private theorem rootMultiplicity_Ndom_outside (x : L)
    (away : ∀ i : I, ι (BinaryIRSProfile.domain i) ≠ x) :
    (Ndom.map ι).rootMultiplicity x = 0 :=
  Polynomial.rootMultiplicity_eq_zero (B6407ExteriorNative.map_locator_at x away)

private theorem pow_dvd_map_comp_X_sq {p : K[X]} {x₀ : K} {n : ℕ}
    (hdvd : (X - C (x₀ ^ 2)) ^ n ∣ p) :
    (X - C (ι x₀)) ^ (2 * n) ∣ (p.comp (X ^ 2)).map ι := by
  rcases hdvd with ⟨q, hq⟩
  have hcomp : p.comp (X ^ 2) = (X - C x₀) ^ (2 * n) * q.comp (X ^ 2) := by
    rw [hq, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    have hsq : X ^ 2 - C (x₀ ^ 2) = (X - C x₀) ^ 2 := by
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_pow_char _ _ 2, map_pow]
    rw [hsq, ← pow_mul]
  rw [hcomp, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  exact dvd_mul_right _ _

private theorem zero_middle_leading_eval_zero_of_k3 (D : KerD45Data) (mid : D.gj 1 = 0)
    (i : I) (hk : D.k i = 3) :
    (D.gj 2).eval (BinaryIRSProfile.domain i) = 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have hbi := (D.local_biMult_f0_f1 i).2 0 4 (by omega)
  change ((shiftBi x y D.f1).coeff 4).coeff 0 = 0 at hbi
  have hshift : shiftBi x y D.f1 =
      C ((D.gj 2).comp (C x + X)) * X ^ 4 +
      C ((D.gj 2 * (C y) ^ 4 + D.gj 0).comp (C x + X)) := by
    have t : (C (C y) + X : BiPoly K) ^ 4 = (C (C y)) ^ 4 + X ^ 4 := char2_pow4_add _ _
    rw [native_zero_middle_slope D mid, shiftBi_add, shiftBi_mul, shiftBi_C, shiftBi_pow,
      shiftBi_X, t, shiftBi_C, mul_add]
    simp only [← map_pow, ← map_mul, add_comp, mul_comp, C_comp]
    rw [map_add]
    ring
  rw [hshift, coeff_add, coeff_C_mul_X_pow, ite_eq_left rfl, coeff_C,
    ite_eq_right (by decide : (4 : ℕ) ≠ 0), add_zero] at hbi
  simpa [Polynomial.coeff_zero_eq_eval_zero, eval_comp] using hbi

private theorem zero_middle_leading_eval_zero_of_exc (D : KerD45Data) (mid : D.gj 1 = 0)
    (i : I) (hexc : D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0) :
    (D.gj 2).eval (BinaryIRSProfile.domain i) = 0 := by
  have hc := congrArg (fun p : K[X] => p.coeff 4) hexc
  rw [native_zero_middle_slope D mid] at hc
  simpa [coeff_add, coeff_C_mul_X_pow, coeff_C] using hc

private theorem ord_sum_bound_poly {F : Type*} [Field F]
    (Res a C₀ L₀ B W : F[X]) (x : F) (ℓ b : ℕ)
    (hResNe : Res ≠ 0) (hRes : Res = a * (a * L₀ + C₀ * B) ^ 4 + C₀ * W ^ 4)
    (hL : (X - C x) ^ ℓ ∣ L₀) (hB : (X - C x) ^ b ∣ B) :
    min (5 * a.rootMultiplicity x + 4 * ℓ)
      (min (a.rootMultiplicity x + 4 * C₀.rootMultiplicity x + 4 * b)
           (C₀.rootMultiplicity x + 4 * W.rootMultiplicity x)) ≤
      Res.rootMultiplicity x := by
  set A₀ := a.rootMultiplicity x
  set C₀m := C₀.rootMultiplicity x
  set m := W.rootMultiplicity x
  have haD : (X - C x) ^ A₀ ∣ a := pow_rootMultiplicity_dvd a x
  have hCD : (X - C x) ^ C₀m ∣ C₀ := pow_rootMultiplicity_dvd C₀ x
  have hWD : (X - C x) ^ m ∣ W := pow_rootMultiplicity_dvd W x
  have hAL : (X - C x) ^ (A₀ + ℓ) ∣ a * L₀ := by rw [pow_add]; exact mul_dvd_mul haD hL
  have hCB : (X - C x) ^ (C₀m + b) ∣ C₀ * B := by rw [pow_add]; exact mul_dvd_mul hCD hB
  set t := min (A₀ + ℓ) (C₀m + b)
  have hSum : (X - C x) ^ t ∣ a * L₀ + C₀ * B :=
    dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans hAL)
      ((pow_dvd_pow _ (min_le_right _ _)).trans hCB)
  have hTerm1 : (X - C x) ^ (A₀ + 4 * t) ∣ a * (a * L₀ + C₀ * B) ^ 4 := by
    rw [pow_add, mul_comm 4 t, pow_mul]
    exact mul_dvd_mul haD (pow_dvd_pow_of_dvd hSum 4)
  have hTerm2 : (X - C x) ^ (C₀m + 4 * m) ∣ C₀ * W ^ 4 := by
    rw [pow_add, mul_comm 4 m, pow_mul]
    exact mul_dvd_mul hCD (pow_dvd_pow_of_dvd hWD 4)
  set bound := min (5 * A₀ + 4 * ℓ) (min (A₀ + 4 * C₀m + 4 * b) (C₀m + 4 * m))
  have hb1 : bound ≤ A₀ + 4 * t := by dsimp [bound, t]; omega
  have hb2 : bound ≤ C₀m + 4 * m := by dsimp [bound]; omega
  have hResDvd : (X - C x) ^ bound ∣ Res := by
    rw [hRes]
    exact dvd_add ((pow_dvd_pow _ hb1).trans hTerm1) ((pow_dvd_pow _ hb2).trans hTerm2)
  exact (Polynomial.le_rootMultiplicity_iff hResNe).mpr hResDvd

private theorem ord_ResY_lower_bound {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (y : K) (x : L) (ℓ b : ℕ)
    (hL : (X - C x) ^ ℓ ∣ ((D.A0sh y 0).comp (X ^ 2)).map ι)
    (hB : (X - C x) ^ b ∣ ((D.A0sh y 2).comp (X ^ 2)).map ι) :
    min (5 * ((D.gj 2).map ι).rootMultiplicity x + 4 * ℓ)
      (min (((D.gj 2).map ι).rootMultiplicity x +
            4 * ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x + 4 * b)
           (((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x +
            4 * ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x)) ≤
      (D.ResY.map ι).rootMultiplicity x := by
  have hRes := (zero_middle_resultant_identity S mid y).2.2.2.2.2
  have hResM : D.ResY.map ι =
      ((D.gj 2).map ι) *
        (((D.gj 2).map ι) * (((D.A0sh y 0).comp (X ^ 2)).map ι) +
         ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι) * (((D.A0sh y 2).comp (X ^ 2)).map ι)) ^ 4 +
      ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι) * ((D.gj 2 * D.gj 0).derivative.map ι) ^ 4 := by
    have e := congrArg (Polynomial.map ι) hRes
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow] using e
  exact ord_sum_bound_poly (D.ResY.map ι) ((D.gj 2).map ι)
    ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι) (((D.A0sh y 0).comp (X ^ 2)).map ι)
    (((D.A0sh y 2).comp (X ^ 2)).map ι) ((D.gj 2 * D.gj 0).derivative.map ι) x ℓ b
    ((Polynomial.map_ne_zero_iff ι.injective).mpr D.ResY_ne_zero) hResM hL hB

private theorem arith_outside (A₀ C₀ m : ℕ) (hm_ge : A₀ + C₀ - 1 ≤ m)
    (hmod : m % 4 = (2 * A₀) % 4) (h1 : A₀ + C₀ = 1 → m = 0) :
    A₀ ≤ min (5 * A₀) (min (A₀ + 4 * C₀) (C₀ + 4 * m)) := by
  by_cases hA : A₀ = 0
  · subst hA; omega
  · by_cases hA1 : A₀ = 1
    · subst hA1
      by_cases hC0 : C₀ = 0
      · subst hC0
        have := h1 rfl
        omega
      · omega
    · omega

private theorem arith_k0 (A₀ C₀ m : ℕ) (hm_ge : A₀ + C₀ - 1 ≤ m) :
    A₀ ≤ min (5 * A₀) (min (A₀ + 4 * C₀) (C₀ + 4 * m)) + 1 := by
  omega

private theorem arith_k1 (A₀ C₀ m : ℕ) (hC : 1 ≤ C₀) (hm_ge : A₀ + C₀ - 1 ≤ m)
    (hmod : m % 4 = (2 * A₀ + 2) % 4) (h1 : A₀ + C₀ = 1 → m = 0) :
    A₀ + 4 ≤ min (5 * A₀ + 8) (min (A₀ + 4 * C₀) (C₀ + 4 * m)) := by
  by_cases hA : A₀ = 0
  · subst hA
    by_cases hC1 : C₀ = 1
    · subst hC1
      have := h1 rfl
      omega
    · omega
  · omega

private theorem arith_k2 (A₀ C₀ m : ℕ) (hC : 3 ≤ C₀) (hm_ge : A₀ + C₀ - 1 ≤ m)
    (hmod : m % 4 = (2 * A₀ + 2) % 4) :
    A₀ + 11 ≤ min (5 * A₀ + 16) (min (A₀ + 4 * C₀) (C₀ + 4 * m)) := by
  omega

private theorem arith_k2_exc (A₀ C₀ m : ℕ) (hA : 1 ≤ A₀) (hC : 3 ≤ C₀)
    (hm_ge : A₀ + C₀ - 1 ≤ m) (hmod : m % 4 = (2 * A₀ + 2) % 4) :
    A₀ + 12 ≤ min (5 * A₀ + 16) (min (A₀ + 4 * C₀) (C₀ + 4 * m)) := by
  omega

private theorem arith_k3 (A₀ C₀ m : ℕ) (hA : 1 ≤ A₀) (hC : 5 ≤ C₀)
    (hm_ge : A₀ + C₀ - 1 ≤ m) (hmod : m % 4 = (2 * A₀ + 2) % 4) :
    A₀ + 27 ≤ min (5 * A₀ + 24) (min (A₀ + 4 * C₀ + 8) (C₀ + 4 * m)) := by
  omega

/-- Strengthen the direct resultant row by four for each distinct exterior common root. -/
theorem zero_middle_exterior_row {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4)
    (B : Finset L) (common : ∀ x ∈ B, (∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
      ((D.gj 2).map ι).eval x=0 ∧ ((D.gj 0).map ι).eval x=0) :
    2097176 + 16 * D.n3 + nativeExceptional D + 4*B.card ≤
      8 * (D.W_F - 5242874) + 12 * D.n0 + 7 * D.n1 := by
  obtain ⟨μ, d, r, hμn, hdn, hrn, hWform⟩ := zero_middle_normal_form_derivative S mid R T normal
  have hWn : (D.gj 2 * D.gj 0).derivative ≠ 0 := (zero_middle_resultant_identity S mid 0).2.2.1
  have hmap_ne : ∀ p : K[X], p ≠ 0 → p.map ι ≠ 0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
  have hW_mod : ∀ x : L,
      ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x % 4 =
        (2 * ((D.gj 2).map ι).rootMultiplicity x + 2 * (Ndom.map ι).rootMultiplicity x) % 4 := by
    intro x
    have hM := congrArg (Polynomial.map ι) hWform
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hM
    have hrm := congrArg (fun p : L[X] => p.rootMultiplicity x) hM
    have hLne : (D.gj 2 * D.gj 0).derivative.map ι ≠ 0 := hmap_ne _ hWn
    have hdne : (d.map ι) ^ 4 ≠ 0 := pow_ne_zero 4 (hmap_ne d hdn)
    have hμL : ι μ ≠ 0 := fun z => hμn (ι.injective (z.trans (map_zero ι).symm))
    have hcne : C (ι μ) ≠ 0 := C_ne_zero.mpr hμL
    have hane : ((D.gj 2).map ι) ^ 2 ≠ 0 := pow_ne_zero 2 (hmap_ne _ D.g2_ne_zero)
    have hMne : (Ndom.map ι) ^ 2 ≠ 0 := pow_ne_zero 2 (hmap_ne Ndom Ndom_ne_zero)
    have hrne : (r.map ι) ^ 4 ≠ 0 := pow_ne_zero 4 (hmap_ne r hrn)
    rw [rootMultiplicity_mul (mul_ne_zero hLne hdne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hcne hane) hMne) hrne),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hcne hane) hMne),
      rootMultiplicity_mul (mul_ne_zero hcne hane),
      rootMultiplicity_pow_eq _ (hmap_ne d hdn),
      rootMultiplicity_pow_eq _ (hmap_ne _ D.g2_ne_zero),
      rootMultiplicity_pow_eq _ (hmap_ne Ndom Ndom_ne_zero),
      rootMultiplicity_pow_eq _ (hmap_ne r hrn),
      rootMultiplicity_C_ne_zero _ hμL, zero_add] at hrm
    omega
  have hW_deriv_prop : ∀ (y : K) (x : L),
      ((D.gj 2).map ι).rootMultiplicity x +
        ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x - 1 ≤
        ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x ∧
      (((D.gj 2).map ι).rootMultiplicity x +
        ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x = 1 →
        ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity x = 0) := by
    intro y x
    have hAC := (zero_middle_resultant_identity S mid y).2.1
    have hCn := (zero_middle_resultant_identity S mid y).2.2.2.1
    have hPne : (D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι ≠ 0 :=
      hmap_ne _ (mul_ne_zero D.g2_ne_zero hCn)
    have hPmul : ((D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι).rootMultiplicity x =
        ((D.gj 2).map ι).rootMultiplicity x + ((D.gj 0 + D.gj 2 * C (y ^ 4)).map ι).rootMultiplicity x := by
      rw [Polynomial.map_mul,
        rootMultiplicity_mul (mul_ne_zero (hmap_ne _ D.g2_ne_zero) (hmap_ne _ hCn))]
    have hPd : ((D.gj 2 * (D.gj 0 + D.gj 2 * C (y ^ 4))).map ι).derivative =
        (D.gj 2 * D.gj 0).derivative.map ι := by
      rw [derivative_map, hAC]
    refine ⟨?_, ?_⟩
    · rw [← hPmul, ← hPd]
      exact rootMultiplicity_derivative_ge _ x (hPd.symm ▸ hmap_ne _ hWn)
    · intro h1
      rw [← hPd]
      exact rootMultiplicity_derivative_eq_zero_of_one _ x hPne (hPmul.trans h1)
  let node : I ↪ L := ⟨fun i => ι (BinaryIRSProfile.domain i),
    fun _ _ e => BinaryIRSProfile.domain.injective (ι.injective e)⟩
  let orig : Finset L := (Finset.univ : Finset I).map node
  let ext : Finset L := ((D.gj 2).map ι).roots.toFinset \ orig
  let U : Finset L := orig ∪ ext
  have hDisj : Disjoint orig ext := Finset.disjoint_sdiff
  have hCover : ((D.gj 2).map ι).roots.toFinset ⊆ U := by
    intro x hx
    by_cases h : x ∈ orig
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  have sub : B ⊆ ext := by
    intro x hx
    obtain ⟨away,ax,_⟩ := common x hx
    refine Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr
      ((mem_roots (hmap_ne _ D.g2_ne_zero)).mpr ax),?_⟩
    intro hin
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp hin
    exact away i eq
  have hExt : ∀ x ∈ ext, ((D.gj 2).map ι).rootMultiplicity x + (if x ∈ B then 4 else 0) ≤
      (D.ResY.map ι).rootMultiplicity x := by
    intro x hx
    have hAway : ∀ i : I, ι (BinaryIRSProfile.domain i) ≠ x := by
      intro i hi
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hmod := hW_mod x
    rw [rootMultiplicity_Ndom_outside x hAway, mul_zero, add_zero] at hmod
    obtain ⟨hm_ge, h1⟩ := hW_deriv_prop 0 x
    have hord := ord_ResY_lower_bound S mid 0 x 0 0 (by simp) (by simp)
    by_cases hb : x ∈ B
    · rw [if_pos hb]
      obtain ⟨_,ax,cx⟩ := common x hb
      have apos := (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr ax
      have cp : 0 < ((D.gj 0 + D.gj 2 * C ((0 : K) ^ 4)).map ι).rootMultiplicity x := by
        apply (rootMultiplicity_pos (hmap_ne _ (zero_middle_resultant_identity S mid 0).2.2.2.1)).mpr
        simpa [Polynomial.IsRoot] using cx
      omega
    · rw [if_neg hb, add_zero]
      exact (arith_outside _ _ _ hm_ge hmod h1).trans (by simpa using hord)
  let exc (i : I) : Prop :=
    D.k i = 2 ∧ D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0
  let floor (i : I) : ℕ :=
    if D.k i = 0 then 0
    else if D.k i = 1 then 4
    else if D.k i = 2 then (if exc i then 12 else 11)
    else 27
  let bump (i : I) : ℕ := if D.k i = 0 then 1 else 0
  have hNode : ∀ i : I,
      ((D.gj 2).map ι).rootMultiplicity (node i) + floor i ≤
        (D.ResY.map ι).rootMultiplicity (node i) + bump i := by
    intro i
    have hmod := hW_mod (node i)
    change ((D.gj 2 * D.gj 0).derivative.map ι).rootMultiplicity (node i) % 4 =
        (2 * ((D.gj 2).map ι).rootMultiplicity (node i) +
          2 * (Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))) % 4 at hmod
    rw [rootMultiplicity_Ndom_node i, mul_one] at hmod
    obtain ⟨hm_ge, h1⟩ := hW_deriv_prop (D.y i) (node i)
    have hnode : node i = ι (BinaryIRSProfile.domain i) := rfl
    have hL : (X - C (node i)) ^ (2 * D.k i) ∣ ((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι := by
      rw [hnode]
      simpa only [Fin.val_zero, Nat.sub_zero] using
        pow_dvd_map_comp_X_sq (D.local_shifted_ords i 0).1
    have hB : (X - C (node i)) ^ (2 * (D.k i - 2)) ∣ ((D.A0sh (D.y i) 2).comp (X ^ 2)).map ι :=
      pow_dvd_map_comp_X_sq (D.local_shifted_ords i 2).1
    have hord := ord_ResY_lower_bound S mid (D.y i) (node i) (2 * D.k i) (2 * (D.k i - 2)) hL hB
    have hC_dvd : (X - C (node i)) ^ (2 * D.k i - 1) ∣ (D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι := by
      have hrec := native_receiver_power D mid i
      have heq : D.gj 2 * C (D.y i) ^ 4 + D.gj 0 = D.gj 0 + D.gj 2 * C ((D.y i) ^ 4) := by
        rw [← map_pow]; ring
      rw [heq] at hrec
      have hm := _root_.map_dvd (Polynomial.mapRingHom ι) hrec
      rw [hnode]
      simpa only [Polynomial.coe_mapRingHom, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hm
    have hCne : (D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι ≠ 0 :=
      hmap_ne _ (zero_middle_resultant_identity S mid (D.y i)).2.2.2.1
    have hCge : 2 * D.k i - 1 ≤ ((D.gj 0 + D.gj 2 * C ((D.y i) ^ 4)).map ι).rootMultiplicity (node i) :=
      (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
    have hcap := cap i
    have hcases : D.k i = 0 ∨ D.k i = 1 ∨ D.k i = 2 ∨ D.k i = 3 := by omega
    rcases hcases with hk | hk | hk | hk
    · simp only [floor, bump, hk, ↓reduceIte, add_zero]
      have ha := arith_k0 _ _ _ hm_ge
      rw [hk] at hord
      omega
    · simp only [floor, bump, hk, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
      rw [hk] at hord hCge
      have ha := arith_k1 _ _ _ (by omega) hm_ge hmod h1
      omega
    · simp only [floor, bump, hk, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        ↓reduceIte, add_zero]
      rw [hk] at hord hCge
      by_cases he : exc i
      · simp only [he, ↓reduceIte]
        have hAz : ((D.gj 2).map ι).IsRoot (node i) := by
          rw [IsRoot, hnode, eval_map_apply, zero_middle_leading_eval_zero_of_exc D mid i he.2, map_zero]
        have hAge : 1 ≤ ((D.gj 2).map ι).rootMultiplicity (node i) :=
          (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
        have ha := arith_k2_exc _ _ _ hAge (by omega) hm_ge hmod
        omega
      · simp only [he, ↓reduceIte]
        have ha := arith_k2 _ _ _ (by omega) hm_ge hmod
        omega
    · simp only [floor, bump, hk, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
      rw [hk] at hord hCge
      have hAz : ((D.gj 2).map ι).IsRoot (node i) := by
        rw [IsRoot, hnode, eval_map_apply, zero_middle_leading_eval_zero_of_k3 D mid i hk, map_zero]
      have hAge : 1 ≤ ((D.gj 2).map ι).rootMultiplicity (node i) :=
        (rootMultiplicity_pos (hmap_ne _ D.g2_ne_zero)).mpr hAz
      have ha := arith_k3 _ _ _ hAge (by omega) hm_ge hmod
      omega
  have hOrigSum :
      (∑ x ∈ orig, ((D.gj 2).map ι).rootMultiplicity x) + (∑ i : I, floor i) ≤
        (∑ x ∈ orig, (D.ResY.map ι).rootMultiplicity x) + (∑ i : I, bump i) := by
    simp only [orig, Finset.sum_map, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hNode i)
  have hExtSum := Finset.sum_le_sum hExt
  rw [Finset.sum_add_distrib, ← Finset.sum_filter,
      show ext.filter (fun x => x ∈ B) = B from
        Finset.ext (fun x => by simp only [Finset.mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩),
      Finset.sum_const, smul_eq_mul] at hExtSum
  have hUSum :
      (∑ x ∈ U, ((D.gj 2).map ι).rootMultiplicity x) + (∑ i : I, floor i) + 4 * B.card ≤
        (∑ x ∈ U, (D.ResY.map ι).rootMultiplicity x) + (∑ i : I, bump i) := by
    rw [Finset.sum_union hDisj, Finset.sum_union hDisj]
    omega
  have hAdeg : (∑ x ∈ U, ((D.gj 2).map ι).rootMultiplicity x) = (D.gj 2).natDegree := by
    rw [sum_multiplicities_eq_degree _ _ hCover, natDegree_map_eq_of_injective ι.injective]
  have hRdeg : (∑ x ∈ U, (D.ResY.map ι).rootMultiplicity x) ≤ D.ResY.natDegree := by
    have h := sum_multiplicities_le_degree (D.ResY.map ι) U
    rwa [natDegree_map_eq_of_injective ι.injective] at h
  have hResCol := D.natDegree_ResY_le_col1
  have hBump : (∑ i : I, bump i) = D.n0 := by
    unfold bump KerD45Data.n0
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hFloor : (∑ i : I, floor i) =
      4 * D.n1 + 11 * D.n2 + nativeExceptional D + 27 * D.n3 := by
    have hpt : ∀ i ∈ (Finset.univ : Finset I), floor i =
        (if D.k i = 1 then 4 else 0) + (if D.k i = 2 then 11 else 0) +
        (if exc i then 1 else 0) + (if 3 ≤ D.k i then 27 else 0) := by
      intro i _
      have hcap := cap i
      dsimp only [floor, exc]
      by_cases h0 : D.k i = 0
      · simp [h0]
      · by_cases h1 : D.k i = 1
        · simp [h1]
        · by_cases h2 : D.k i = 2
          · by_cases hf : D.f1.map (evalRingHom (BinaryIRSProfile.domain i)) = 0
            · simp [h2, hf]
            · simp [h2, hf]
          · have h3 : D.k i = 3 := by omega
            simp [h3]
    rw [Finset.sum_congr rfl hpt]
    simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one]
    unfold KerD45Data.n1 KerD45Data.n2 KerD45Data.n3 nativeExceptional
    dsimp only [exc]
    ring
  have hNsum := D.n_sum_eq_N
  have hWlo := D.hWF_lo
  change D.n0 + D.n1 + D.n2 + D.n3 = 2097152 at hNsum
  change 5 * 1048575 ≤ D.W_F + 1 at hWlo
  change D.ResY.natDegree ≤ 8 * D.W_F - 20 * 1048575 + 4 + (D.gj 2).natDegree at hResCol
  rw [hAdeg, hBump, hFloor] at hUSum
  omega

theorem zero_middle_direct_row {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4) :
    2097176 + 16 * D.n3 + nativeExceptional D ≤
      8 * (D.W_F - 5242874) + 12 * D.n0 + 7 * D.n1 := by
  simpa using zero_middle_exterior_row S mid cap R T normal ∅ (by simp)

/-- Integer-cast version of `(Z)` for direct use in linear combination payers. -/
theorem zero_middle_direct_row_int {D : KerD45Data} (S : KerD45Syzygy D)
    (mid : D.gj 1 = 0) (cap : ∀ i, D.k i ≤ 3)
    (R T : E)
    (normal : (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom) ^ 3 * R ^ 4 + (planeMap Ndom) ^ 4 * T ^ 4) :
    (2097176 : ℤ) + 16 * (D.n3 : ℤ) + (nativeExceptional D : ℤ) ≤
      8 * ((D.W_F : ℤ) - 5242874) + 12 * (D.n0 : ℤ) + 7 * (D.n1 : ℤ) := by
  have h := zero_middle_direct_row S mid cap R T normal
  have hWlo : 5242874 ≤ D.W_F := by
    have := D.hWF_lo
    change 5 * 1048575 ≤ D.W_F + 1 at this
    omega
  have hi : ((2097176 + 16 * D.n3 + nativeExceptional D : ℕ) : ℤ) ≤
      ((8 * (D.W_F - 5242874) + 12 * D.n0 + 7 * D.n1 : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast [Nat.cast_sub hWlo] at hi
  linarith

end ProximityPrize.SubmissionBinaryLower.B6430ZeroMiddleDirect
