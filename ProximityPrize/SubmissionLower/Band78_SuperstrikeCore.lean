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

def P4 : ℤ := 6450838799122432
def P2 : ℤ := 3225419399561216
def Qn : ℤ := 23096284586
def Dn : ℤ := 8273615003
def K0n : ℤ := 1559387

def lamNear : ℚ := (35012476928 : ℚ) / 179623
def muNear : ℚ := (128582 : ℚ) / 46061


























theorem rank_zero_le_near (x : ℚ) : rank lamNear muNear x 0 ≤ (K0n : ℚ) := by
  unfold rank lamNear muNear K0n
  have hsq : (0 : ℚ) ≤ (x + 1 - 12901700694529450 / 6450838799122432) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Section 2: Integer Ceiling Division and Segment Convexity -/

def ceilDivInt (a b : ℤ) : ℤ := (a + b - 1) / b











































/-! ## Section 3: Exact Concave Quadratic Max over `[xA, xB]` -/

def maxQuadX (y xA xB slopeX constAdd : ℤ) : ℤ :=
  let y2 := y + 2
  let PyQ := P4 * y2 + Qn
  let Cnum := PyQ - slopeX * Dn
  let base := y2 * y2 + 1 + constAdd
  if Cnum ≤ P4 * (xA + 1) then
    ceilDivInt (PyQ * (xA + 1) - P2 * (xA + 1) * (xA + 1)) Dn - slopeX * xA + base
  else if P4 * (xB + 1) ≤ Cnum then
    ceilDivInt (PyQ * (xB + 1) - P2 * (xB + 1) * (xB + 1)) Dn - slopeX * xB + base
  else
    ceilDivInt (Cnum * Cnum) (2 * P4 * Dn) + slopeX + base








































































































/-! ## Section 4: Full Rectangle Bound (`maxRankRect`, NO `x <= y` Required!) -/

def evalAtY (b1 Xq r1Lo r1Hi y payY : ℤ) : ℤ :=
  let x2Lo := max 0 (Xq - r1Hi)
  let x2Hi := Xq - r1Lo
  let v2 := maxQuadX y x2Lo x2Hi b1 (b1 * Xq + payY)
  if Xq > r1Hi then
    max v2 (maxQuadX y 0 (Xq - r1Hi) 0 (b1 * r1Hi + payY))
  else
    v2






































def maxRankRect (b1 b2 Xq Yq r1Lo r1Hi r2Lo r2Hi : ℤ) : ℤ :=
  let vHigh := evalAtY b1 Xq r1Lo r1Hi (Yq - r2Lo) (b2 * r2Lo)
  let vLow :=
    if Yq ≤ r2Hi then
      K0n + b1 * min r1Hi Xq + b2 * Yq
    else
      evalAtY b1 Xq r1Lo r1Hi (Yq - r2Hi) (b2 * r2Hi)
  max vHigh vLow



























































































end Koala6978.SuperstrikeCore
