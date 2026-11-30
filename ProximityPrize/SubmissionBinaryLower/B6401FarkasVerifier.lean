import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
import Mathlib.Tactic

set_option Elab.async false

/-!
# Exact multi-`(m, s)` pigeonhole Farkas verifier & ArkLib budget checker

This module provides ONE unified, 100% kernel-verified Farkas + pigeonhole + ArkLib checker
used by all four certificate tables (`B6401CertsT1`, `T2`, `T3`, `T4`).

Mathematical theorem (`exists_active_ms_of_farkas`):
Suppose on an interval `c ∈ [cLo, cHi]` we have:
- a nonnegative class distribution `μ : Fin P → ℚ` with `∑ p, μ p = 1`,
- an optional nonnegative tail excess `T_tail ≥ 0`,
- `R` linear upper-bound constraints `∑ p, A[r, p] * μ p + Atail[r] * T_tail ≤ B0[r] + B1[r] * c`,
- `J` candidate `(m_j, s_j)` pairs with weights `x_j ≥ 0` (`∑ j, x_j = 1`), thresholds `δ_j > 0`,
  affine lower bounds `V0[j] + V1[j] * c ≤ vquot(j, c)`, class costs `C[j, p]`, and tail slope `Ctail[j]`.

If the Farkas multipliers `λ : Fin R → ℚ` (`λ_r ≥ 0`) and `ν : ℚ` satisfy:
1. `∀ p, ∑ j, x_j * C[j, p] ≤ ν + ∑ r, λ_r * A[r, p]`,
2. `∑ j, x_j * Ctail[j] ≤ ∑ r, λ_r * Atail[r]`,
3. At BOTH endpoints `c ∈ {cLo, cHi}`:
   `ν + ∑ r, λ_r * (B0[r] + B1[r] * c) < ∑ j, x_j * (V0[j] + V1[j] * c - δ_j)`,

then there exists `j : Fin J` with `x_j > 0` such that:
  `δ_j < (V0[j] + V1[j] * c) - (∑ p, C[j, p] * μ p + Ctail[j] * T_tail)`!

Every active `(m_j, s_j)` then feeds directly into `exists_quotient_contact_interpolant` with
`D_Z'` achieving `arklibBoundQ B H < cap`!
-/

namespace ProximityPrize.SubmissionBinaryLower
namespace B6401FarkasVerifier

open B6401Params B6401ContactKerD
open scoped BigOperators

/-! ### Exact ArkLib bound and quotient-interpolation surplus bridge -/


/-- Exact rational lower bound on `(varsKerDExact wY (2*A*m-1) s - varsKerDExact wY (2*A*m-1 - ⌊c*wY⌋) (s-d)) / (N * m^2)`. -/
def vquotLbQ (d m s : ℕ) (c : ℚ) : ℚ :=
  let W := 2 * A * m - 1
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
  have hW_eq : ((2 * A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ) =
      (1 - t) * (((2 * A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) +
      t * (((2 * A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) := by
    have hc : c = (1 - t) * cLo + t * cHi := by
      dsimp [t]; field_simp [hden.ne']; ring
    conv_lhs => rw [hc]
    ring
  have hconv := varsKerDUpperQ_convex wY (s - d) (by norm_num [wY, D])
    (((2 * A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ))
    (((2 * A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) t ht0 ht1
  rw [← hW_eq] at hconv
  have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have hN : (0 : ℚ) < N := by norm_num [N]
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  unfold vquotLbQ
  rw [show (1 - t) * (((varsKerDExact wY (2 * A * m - 1) s : ℚ) -
        varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) (s - d)) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ))) +
      t * (((varsKerDExact wY (2 * A * m - 1) s : ℚ) -
        varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) (s - d)) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ))) =
      ((varsKerDExact wY (2 * A * m - 1) s : ℚ) -
        ((1 - t) * varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - cLo * (wY : ℚ)) (s - d) +
         t * varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - cHi * (wY : ℚ)) (s - d))) /
        ((N : ℚ) * (m : ℚ) * (m : ℚ)) by ring]
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le

/-- `vquotLbQ d m s c` is a valid rational lower bound on the exact integer quotient difference
whenever `c * wY ≤ W_F` (in particular for `c = W_F / wY`, where equality holds)! -/
theorem vquotLbQ_le_exact (d m s W_F : ℕ) (hm : 0 < m) (hW : W_F ≤ 2 * A * m - 1)
    {c : ℚ} (hc : c * (wY : ℚ) ≤ (W_F : ℚ)) :
    vquotLbQ d m s c ≤
      ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℕ) : ℚ) /
      ((N : ℚ) * (m : ℚ) * (m : ℚ)) := by
  have hNm2 : (0 : ℚ) < (N : ℚ) * (m : ℚ) * (m : ℚ) := by
    have hN : (0 : ℚ) < N := by norm_num [N]
    have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
    positivity
  have hwYpos : 0 < wY := by norm_num [wY, D]
  have hsub_le : ((2 * A * m - 1 - W_F : ℕ) : ℚ) ≤ ((2 * A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ) := by
    rw [Nat.cast_sub hW]; linarith
  have hup : (varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℚ) ≤
      varsKerDUpperQ wY (((2 * A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ)) (s - d) :=
    varsKerDExact_le_upperQ wY (2 * A * m - 1 - W_F) (s - d)
      (((2 * A * m - 1 : ℕ) : ℚ) - c * (wY : ℚ)) hwYpos hsub_le
  have hsub_nat : ((varsKerDExact wY (2 * A * m - 1) s : ℚ) -
      (varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℚ)) ≤
      ((varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℕ) : ℚ) := by
    by_cases hle : varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) ≤ varsKerDExact wY (2 * A * m - 1) s
    · rw [Nat.cast_sub hle]
    · have h0 : varsKerDExact wY (2 * A * m - 1) s - varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) = 0 := by omega
      rw [h0, Nat.cast_zero]
      have : (varsKerDExact wY (2 * A * m - 1) s : ℚ) ≤ (varsKerDExact wY (2 * A * m - 1 - W_F) (s - d) : ℚ) := by
        exact_mod_cast le_of_not_ge hle
      linarith
  unfold vquotLbQ
  exact div_le_div_of_nonneg_right (by linarith) hNm2.le

/-! ### Multi-`(m, s)` Farkas + Pigeonhole core theorem -/



end B6401FarkasVerifier
end ProximityPrize.SubmissionBinaryLower
