-- Optimized kernel evaluator (strict Quad4 / pure-Nat comparisons / split certificates) over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); all mathematical statements preserved.
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.AxisBook0
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
private lemma aud0_a : inspect forest0 16 0 = true := by decide +kernel
private lemma aud0_b : inspect forest0 16 9 = true := by decide +kernel
private lemma aud0_c : inspect forest0 16 422 = true := by decide +kernel
private lemma aud0_d0 : inspect forest0 13 608 = true := by decide +kernel
private lemma aud0_d1 : inspect forest0 13 1523 = true := by decide +kernel
private lemma aud0_d2 : inspect forest0 13 2441 = true := by decide +kernel
private lemma aud0_d3 : inspect forest0 13 3358 = true := by decide +kernel
private lemma aud0_d4 : inspect forest0 13 4277 = true := by decide +kernel
private lemma aud0_d5 : inspect forest0 13 5194 = true := by decide +kernel
private lemma aud0_d6 : inspect forest0 13 6112 = true := by decide +kernel
private lemma aud0_d7 : inspect forest0 13 7029 = true := by decide +kernel
private lemma aud0_d : inspect forest0 16 605 = true :=
  inspect_branch (l := 606) (r := 4275) (by decide +kernel)
    (inspect_branch (l := 607) (r := 2440) (by decide +kernel)
      (inspect_branch (l := 608) (r := 1523) (by decide +kernel) aud0_d0 aud0_d1)
      (inspect_branch (l := 2441) (r := 3358) (by decide +kernel) aud0_d2 aud0_d3))
    (inspect_branch (l := 4276) (r := 6111) (by decide +kernel)
      (inspect_branch (l := 4277) (r := 5194) (by decide +kernel) aud0_d4 aud0_d5)
      (inspect_branch (l := 6112) (r := 7029) (by decide +kernel) aud0_d6 aud0_d7))
theorem audited0 : Licensed forest0 := ⟨aud0_a, aud0_b, aud0_c, aud0_d⟩
end Iris71.Certificate.Corridor.Auction
