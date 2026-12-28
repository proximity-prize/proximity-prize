-- Optimized kernel evaluator (strict Quad4 / pure-Nat comparisons / split certificates) over
-- iwantaname21's 71.12 submission be9d010b (commit 31573dfd5); all mathematical statements preserved.
import ProximityPrize.SubmissionLower.FarePoint7112
import ProximityPrize.SubmissionLower.AxisBook3
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
namespace Iris71.Certificate.Corridor.Auction
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000
private lemma aud3_a : inspect forest3 16 0 = true := by decide +kernel
private lemma aud3_b : inspect forest3 16 9 = true := by decide +kernel
private lemma aud3_c : inspect forest3 16 422 = true := by decide +kernel
private lemma aud3_d0 : inspect forest3 13 608 = true := by decide +kernel
private lemma aud3_d1 : inspect forest3 13 1459 = true := by decide +kernel
private lemma aud3_d2 : inspect forest3 13 2311 = true := by decide +kernel
private lemma aud3_d3 : inspect forest3 13 3162 = true := by decide +kernel
private lemma aud3_d4 : inspect forest3 13 4015 = true := by decide +kernel
private lemma aud3_d5 : inspect forest3 13 4866 = true := by decide +kernel
private lemma aud3_d6 : inspect forest3 13 5718 = true := by decide +kernel
private lemma aud3_d7 : inspect forest3 13 6569 = true := by decide +kernel
private lemma aud3_d : inspect forest3 16 605 = true :=
  inspect_branch (l := 606) (r := 4013) (by decide +kernel)
    (inspect_branch (l := 607) (r := 2310) (by decide +kernel)
      (inspect_branch (l := 608) (r := 1459) (by decide +kernel) aud3_d0 aud3_d1)
      (inspect_branch (l := 2311) (r := 3162) (by decide +kernel) aud3_d2 aud3_d3))
    (inspect_branch (l := 4014) (r := 5717) (by decide +kernel)
      (inspect_branch (l := 4015) (r := 4866) (by decide +kernel) aud3_d4 aud3_d5)
      (inspect_branch (l := 5718) (r := 6569) (by decide +kernel) aud3_d6 aud3_d7))
theorem audited3 : Licensed forest3 := ⟨aud3_a, aud3_b, aud3_c, aud3_d⟩
end Iris71.Certificate.Corridor.Auction
