import ProximityPrize.SubmissionBinaryLower.AlphaDiscBreakerHasse2Local6430

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2

open Polynomial B6407NativePlace B6407TerminalResultant B6407Table4Common

set_option autoImplicit false

/-- At a simple pole of P/Q with J a unit, neither factor of the
denominator of the Hasse expression vanishes. -/
theorem hasse_h_simple_pole {F : Type*} [Field F] (x : F) {J E P Q : F[X]}
    (Jn : J ≠ 0) (Pn : P ≠ 0) (Qn : Q ≠ 0) (cop : IsCoprime P Q)
    (Rn : hasseR J E P Q ≠ 0) (hj0 : J.rootMultiplicity x = 0)
    (hb : (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ) = -1) :
    let b : ℤ := (P.rootMultiplicity x : ℤ) - (Q.rootMultiplicity x : ℤ)
    (-1 : ℤ) ≤ ord x (hasseR J E P Q) - |b| := by
  have hp0 : P.rootMultiplicity x = 0 := by
    by_contra h
    have dp : Polynomial.X - Polynomial.C x ∣ P := by
      rw [← pow_one (Polynomial.X - Polynomial.C x), ← le_rootMultiplicity_iff Pn]
      omega
    have dq : Polynomial.X - Polynomial.C x ∣ Q := by
      rw [← pow_one (Polynomial.X - Polynomial.C x), ← le_rootMultiplicity_iff Qn]
      omega
    exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' dp dq)
  have hnum := (hasseR_ne_zero_iff J E P Q Jn Pn).mp Rn
  dsimp only
  unfold hasseR
  rw [← map_mul, ord_fraction x hnum (mul_ne_zero Jn Pn),
    rootMultiplicity_mul (mul_ne_zero Jn Pn), hb, hj0, hp0]
  norm_num <;> omega

end ProximityPrize.SubmissionBinaryLower.B6430Wall1Hasse2
