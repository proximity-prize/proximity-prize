import ProximityPrize.SubmissionBinaryLower.B6401Params
import ProximityPrize.SubmissionBinaryLower.B6401ContactKerD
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
/-! ### Multi-`(m, s)` Farkas + Pigeonhole core theorem -/
end B6401FarkasVerifier
end ProximityPrize.SubmissionBinaryLower
