import ProximityPrize.SubmissionBinaryLower.R3Locator21to216416
namespace ProximityPrize.SubmissionBinaryLower.R3Locator6416
open Polynomial B6401Params
attribute [local irreducible] Ndom subDomPoly
theorem locatorCoeff_ne (i : ℕ) (h : i≤21) : Ndom.coeff (2^i) ≠ 0 := by
  have hP : Ndom=L tab21 := subDomPoly_21.symm.trans id21
  rw [hP]
  have a := linCoeff tab21 0 i
  simp only [Nat.zero_add,pow_zero,pow_one] at a
  change (L tab21).coeff (2^i)≠0
  rw [a]
  apply (map_ne_zero liftB).mpr
  interval_cases i <;> decide +kernel
end ProximityPrize.SubmissionBinaryLower.R3Locator6416
