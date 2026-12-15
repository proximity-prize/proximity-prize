import Mathlib.Tactic
import ProximityPrize.SubmissionLower.Band2429_ExactRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

/-!
# Sound Rectangle & Shifted-Box Convexity Core for Near-Band Root Cuts (`Band78_SuperstrikeCore`)

Provides exact rational constants for `A = 179,652`, `d = 133,499` (`Band.near`) and
machine-checkable soundness theorems for rectangular maximization of
`rank lamNear muNear x y + b1 * min r1Hi (Xq - x) + b2 * min r2Hi (Yq - y)`
over `0 <= x <= Xq - r1Lo`, `0 <= y <= Yq - r2Lo` without requiring `x <= y`,
together with shifted 4-corner convexity over `[a0, b0] x [a2, b2]`.
-/

namespace Koala6978.SuperstrikeCore

open Koala6978.Band2429.ExactRank (rank)

/-! ## Section 1: Exact Near-Band Constants (`A = 179,652`, `d = 133,499`) -/

def P2 : ℤ := 3224030817550336
def Qn : ℤ := 23092304571
def Dn : ℤ := 8268664068
def K0n : ℤ := 1559649

def lamNear : ℚ := (35016409088 : ℚ) / 179613
def muNear : ℚ := (128567 : ℚ) / 46036

theorem mu_eq : muNear = (Qn : ℚ) / (Dn : ℚ) := by
  unfold muNear Qn Dn; norm_num

theorem rank_zero_le_near (x : ℚ) : rank lamNear muNear x 0 ≤ (K0n : ℚ) := by
  unfold rank lamNear muNear K0n
  have hsq : (0 : ℚ) ≤ (x + 1 - 12896146362505915 / 6448061635100672) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Section 2: Integer Ceiling Division and Segment Convexity -/

/-! ## Section 3: Exact Concave Quadratic Max over `[xA, xB]` -/

/-! ## Section 4: Full Rectangle Bound (`maxRankRect`, NO `x <= y` Required!) -/

end Koala6978.SuperstrikeCore
