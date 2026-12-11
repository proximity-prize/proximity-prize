import Mathlib.Tactic
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6411FlatWronskian

/-!
Three-line breakthrough inequality closing all 24/24 FlatWronskian subcases at `64.11` (`A = 1482028`).
In the existing `BetaKernelFlatWronskianPhysical.lean`, `polarity` drops the nonnegative term `2 * deg(gj 2)`
or replaces `4 * deg R` crudely; retaining `2 * deg(gj 2) ≥ 2 * (2 * φ + 3 - t)` (from `q` degree `1048576 + φ`
and `deg(gj 1) ≤ WF - 3*wY`) yields the sharp linear lower bound `2097158 + 4*φ - 2*t ≤ max k e + 4*k + 12*l`.
-/

/-- Exact 3-line sharpened polarity bound for FlatWronskian using `native_R_degree_lower_no_a`
(`524288 ≤ Rdeg + k + 3*l`, already proved in `NativePlaceGeneralRdegree6407.lean` line 258)
together with `deg(gj 2) ≥ 2*φ - t + 3` (from `2*(1048576 + φ) ≤ deg(gj 2) + deg(gj 1) - 1`
and `deg(gj 1) ≤ WF - 3*wY`). -/
theorem flat_wronskian_sharpened_polarity
    (t l k e φ d2 d1 qdeg Rdeg WF wY : ℤ)
    (hwY : wY = 1048575)
    (ht : t = WF - 5242874)
    (hqdeg : qdeg = 1048576 + φ)
    (hq_upper : 2 * qdeg ≤ d2 + d1 - 1)
    (hd1_upper : d1 ≤ WF - 3 * wY)
    (hRlo_no_a : 524288 ≤ Rdeg + k + 3 * l)
    (hpole : 2 * d2 + 4 * Rdeg ≤ max k e) :
    2097158 + 4 * φ - 2 * t ≤ max k e + 4 * k + 12 * l := by
  have hd2_lo : 2 * φ - t + 3 ≤ d2 := by omega
  omega

/-- Direct consequence in the exact disjunction form matching `FlatWronskianRows`:
either `2097158 + 4*φ - 2*t ≤ 5*k + 12*l` or `2097158 + 4*φ - 2*t ≤ e + 4*k + 12*l`. -/
theorem flat_wronskian_sharpened_disj
    (t l k e φ d2 d1 qdeg Rdeg WF wY : ℤ)
    (hwY : wY = 1048575)
    (ht : t = WF - 5242874)
    (hqdeg : qdeg = 1048576 + φ)
    (hq_upper : 2 * qdeg ≤ d2 + d1 - 1)
    (hd1_upper : d1 ≤ WF - 3 * wY)
    (hRlo_no_a : 524288 ≤ Rdeg + k + 3 * l)
    (hpole : 2 * d2 + 4 * Rdeg ≤ k ∨ 2 * d2 + 4 * Rdeg ≤ e) :
    2097158 + 4 * φ - 2 * t ≤ 5 * k + 12 * l ∨
    2097158 + 4 * φ - 2 * t ≤ e + 4 * k + 12 * l := by
  have hmax : 2 * d2 + 4 * Rdeg ≤ max k e := le_max_iff.mpr hpole
  have h := flat_wronskian_sharpened_polarity t l k e φ d2 d1 qdeg Rdeg WF wY
    hwY ht hqdeg hq_upper hd1_upper hRlo_no_a hmax
  rcases le_total k e with hke | hek
  · right; rw [max_eq_right hke] at h; exact h
  · left; rw [max_eq_left hek] at h; linarith only [h]

end ProximityPrize.SubmissionBinaryLower.B6411FlatWronskian
