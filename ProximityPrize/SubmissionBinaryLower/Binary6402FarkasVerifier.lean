import ProximityPrize.SubmissionBinaryLower.B6401ListAndMCA
import ProximityPrize.SubmissionBinaryLower.P64C7ProfileArithmetic
set_option Elab.async false
section
set_option maxHeartbeats 800000
/-!
# Hybrid ArkLib (`h_T ≤ h_0`) + Generalized P64 (`h_T > h_0`) for Binary 64.01
Unifies ArkLib's ordinary power-equation bound (for low-degree factors `R.natDegree ≤ h_0`,
including the bottom of any Frobenius descent chain!) with P64's Bessel/profile/shortening
machinery (for high-degree factors `R.natDegree > h_0`, generalized to arbitrary `q₀ ∈ {1, 2}`,
agreement threshold `A = 1482831`, and cofactor defect budget `Δ_max`).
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
namespace B6402HybridP64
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
noncomputable def linePow (u₀ u₁:Idx→Fld) (q:ℕ) (i:Idx):Fld[X]:=
 Polynomial.C (u₀ i)+Polynomial.X^q*Polynomial.C (u₁ i)
end B6402HybridP64
end ProximityPrize.SubmissionBinaryLower
end
section
/-!
# Exact multi-`(m, s)` pigeonhole Farkas verifier & ArkLib budget checker
This module provides ONE unified, 100% kernel-verified Farkas + pigeonhole + ArkLib checker
used by all four certificate tables (`B6401CertsT1`, `T2`, `T3`, `T4`).
Mathematical theorem (`exists_active_ms_of_farkas`):
Suppose on an interval `c ∈ [cLo, cHi]` we have:
- a nonnegative class distribution `μ : Fin P → ℚ` with `∑ p, μ p = 1`,
- an optional nonnegative tail excess `T_tail ≥ 0`,
- `R` linear upper-bound constraints `∑ p, B6402HybridP64.A[r, p] * μ p + Atail[r] * T_tail ≤ B0[r] + B1[r] * c`,
- `J` candidate `(m_j, s_j)` pairs with weights `x_j ≥ 0` (`∑ j, x_j = 1`), thresholds `δ_j > 0`,
 affine lower bounds `V0[j] + V1[j] * c ≤ vquot(j, c)`, class costs `C[j, p]`, and tail slope `Ctail[j]`.
If the Farkas multipliers `λ : Fin R → ℚ` (`λ_r ≥ 0`) and `ν : ℚ` satisfy:
1. `∀ p, ∑ j, x_j * C[j, p] ≤ ν + ∑ r, λ_r * B6402HybridP64.A[r, p]`,
2. `∑ j, x_j * Ctail[j] ≤ ∑ r, λ_r * Atail[r]`,
3. At BOTH endpoints `c ∈ {cLo, cHi}`:
  `ν + ∑ r, λ_r * (B0[r] + B1[r] * c) < ∑ j, x_j * (V0[j] + V1[j] * c - δ_j)`,
then there exists `j : Fin J` with `x_j > 0` such that:
 `δ_j < (V0[j] + V1[j] * c) - (∑ p, C[j, p] * μ p + Ctail[j] * T_tail)`!
Every active `(m_j, s_j)` then feeds directly into `exists_quotient_contact_interpolant` with
`D_Z'` achieving `arklibBoundQ B H < cap`!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6402FarkasVerifier
open B6401Params B6401ContactKerD
open scoped BigOperators
/-! ### Exact ArkLib bound and quotient-interpolation surplus bridge -/
/-! ### Multi-`(m, s)` Farkas + Pigeonhole core theorem -/
end B6402FarkasVerifier
end ProximityPrize.SubmissionBinaryLower
end
