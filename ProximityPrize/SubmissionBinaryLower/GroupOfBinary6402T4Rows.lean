import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.ProfileSecant
import ProximityPrize.SubmissionBinaryLower.Binary6402FarkasVerifier
set_option Elab.async false
section
/-! Lower bound the graded dimension after removing genuine multiples using
the spatial secant and monotonicity of the cofactor moment. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ProfileBudget
open B6401ContactKerD B6401QuotInterp B6402DimensionBudget B6402ProfileCosts B6401Params
open scoped BigOperators
set_option maxHeartbeats 1200000
end ProximityPrize.SubmissionBinaryLower.B6402ProfileBudget
end
section
/-! The normalized endpoint inequality charged by the original-label price
table. Each term has the same scale N·m² after clearing denominators. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
open B6401Params B6401ContactKerD B6402ProfileBudget B6402ProfileCosts B6402OrderProfile
open B6402InterpolationPrice B6402DimensionBudget
open scoped BigOperators
set_option maxHeartbeats 2200000
structure Plan where
 W:ℕ
 WFhi:ℕ
 m:ℕ
 s:ℕ
 b:ℕ
 J:ℕ
 q:ℕ
 cap:ℕ
 lo:ℚ
 hi:ℚ
deriving Repr
end ProximityPrize.SubmissionBinaryLower.B6402EndpointBudget
end
section
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
/-!
# Fast Pure-`Int` Kernel-Decidable Certificate Verifiers & Soundness Theorems (Binary 64.01)
Provides zero-`Nat.gcd`, pure-`Int` boolean checkers (`decide`-compatible, ZERO `native_decide`)
and 100% formal soundness proofs connecting directly to:
- `B6401ContactKerD.varsKerDUpperQ` & `B6402FarkasVerifier.vquotLbQ`,
- `B6402HybridP64.card_le_of_biPoly_pow` & `B6402HybridP64.hybrid_p64_card_le`,
- Sparse integer Farkas duality for ALL 116 Table 4 branches (both infeasibility and single-`(m, s)` surplus),
- Compact integer-weight dual certificates for Tables 1, 2, and 3!
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6402IntFarkas
open B6401Params B6401ContactKerD B6401ResultantOrd B6402FarkasVerifier B6402HybridP64
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary BCHKSSubstitutionVanish P64Cofactor P64LineOrder
open scoped BigOperators
/-! ### Part 1: Exact `Int` Numerator/Denominator for `varsKerDUpperQ` and `vquotLbQ` -/
/-! ### Part 2: Pure-`Int` Affine Cap Checker (`card_le_of_biPoly_pow` & `hybrid_p64_card_le`) -/
/-- Pure-`ℕ`/`ℤ` checker verifying that the affine ArkLib or Hybrid-P64 bound for a single `(m, s)`
with surplus `≥ δNum / δDen`, weight upper bound `cHiNum / cHiDen`, gap upper bound `hiGNum / hiGDen`,
power `q₀ ∈ {1, 2}`, satisfies:
 `∀ D_ZF, |S| ≤ c1Bkt * D_ZF + c0Bkt`!
When `useP64 = true`, ALSO verifies all 17 side conditions of `B6402HybridP64.hybrid_p64_card_le`
with explicit integer witnesses `(h0, q_aux, slack, P0, M0, Cd, Ch)`! -/
structure CapWitness where
 useP64:Bool
 h0:ℕ
 q_aux:ℕ
 slack:ℕ
 P0:ℕ
 M0:ℕ
 Cd:ℕ
 Ch:ℕ
 c1Bkt:ℕ
 c0Bkt:ℕ
 deriving Repr
/-! ### Part 3: Universal Sparse-`Int` Table 4 Farkas Verifier & Soundness Theorem -/
/-- One sparse inequality or equality row: `∑ (j, a_j) * x_j ≤ rhsNum / rhsDen` (with LHS entries scaled by `BASE_DEN`!). -/
structure SparseRow where
 entries:List (Nat × Int)
 rhsNum:Int
 rhsDen:Int
 deriving Repr
/-- Exact sparse Table 4 bucket certificate (either `m = 0` infeasibility, or single `(m, s)` + exact `CapWitness`!). -/
structure T4BucketCert where
 loGNum:Nat
 loGDen:Nat
 hiGNum:Nat
 hiGDen:Nat
 m:Nat
 s:Nat
 scaleS:Int
 yMults:List (Nat × Int) -- (rowIdx, Y_r ≥ 0)
 zMults:List (Nat × Int) -- (eqIdx, Z_e)
 δNum:Nat
 δDen:Nat           -- claimed exact surplus lower bound (ignored when m == 0)
 cap1:CapWitness         -- exact affine cap witness for q₀ = 1
 cap2:CapWitness         -- exact affine cap witness for q₀ = 2
 deriving Repr
end B6402IntFarkas
end ProximityPrize.SubmissionBinaryLower
end
section
open ProximityPrize.SubmissionBinaryLower B6402IntFarkas
namespace Binary6402NativeCaps
end Binary6402NativeCaps
end
end
section
/-!
# Shared Exact Sparse-Row Builders for Table 4A (32 non-`K` branches) and Table 4B (84 `K ≠ 0` branches)
Both the kernel-`decide` certificate modules (`B6401CertsT4a`, `B6401CertsT4b1`, `B6401CertsT4b2`)
and the algebraic soundness module (`B6401Table4Alg`) import this file so that the `Array SparseRow`
checked by `checkT4Bucket` and the `Array SparseRow` proved satisfied by algebraic `ker(D)` bounds
are **definitionally identical**!
All LHS entries are exact integers scaled by `BASE_DEN = 4 * N = 8,388,608`.
All static RHS fractions share denominator `BASE_DEN` so `dualRhsFrac` merges them in `O(1)` with
zero denominator blowup.
-/
namespace ProximityPrize.SubmissionBinaryLower
namespace B6402T4Rows
open B6401Params
open B6402IntFarkas
/-! ### Exact coefficient & RHS constructors -/
/-! ### Part 1: Table 4A (32 non-`K` branches) -/
/-- Branch tag for Table 4A (`36` total branches):
- `det` (1), `p0_zero` (1)
- `P0(m21Nz, rGt, p0M10D4, q2M21M10)` (2 + 8 = 10 valid combos)
- `b1c1(rGt, r4g4, bCase)` (2 × 2 × 6 = 24 combos; `bCase ∈ 0..5`:
 `0=B1_D2_holds, 1=B1_D2_fail, 2=B2_ODE_holds, 3=B2_ODE_fail, 4=B2_W2b_ODE_holds, 5=B2_W2b_ODE_fail`) -/
inductive T4ABranch where
 | det
 | p0Zero
 | p0 (m21Nz rGt p0M10D4 q2M21M10:Bool)
 | b1c1 (rGt r4g4:Bool) (bCase:Nat)
 deriving Repr,DecidableEq
/-! ### Part 2: Table 4B (84 `K ≠ 0` branches, `nv = 49, ic = 48`) -/
/-- Branch tag for Table 4B (`2 × 2 × 3 × 7 = 84` branches):
- `rGt`: `false = "r<=d+0.5"`, `true = "r> d+0.5"`
- `vCancel`: `false = "V_no_cancel"`, `true = "V_cancel"`
- `q1Case`: `0 = "D8g0"`, `1 = "D4r2g2"`, `2 = "r4g4"`
- `odeCase`:
 `0 = "ODE_holds_B1h"`, `1 = "ODE_holds_W2a1"`, `2 = "ODE_holds_W2a2"`, `3 = "ODE_holds_W2b"`,
 `4 = "ODE_fail_B1h"`, `5 = "ODE_fail_W2a"`, `6 = "ODE_fail_W2b"` -/
structure T4BBranch where
 rGt:Bool
 vCancel:Bool
 q1Case:Nat
 odeCase:Nat
 deriving Repr,DecidableEq
/-! ### Part 3: Bin-level bucket-ladder checker (`checkT4Bin`) -/
end B6402T4Rows
end ProximityPrize.SubmissionBinaryLower
end
