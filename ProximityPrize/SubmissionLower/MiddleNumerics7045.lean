import ProximityPrize.SubmissionLower.Succession7039

set_option autoImplicit false

namespace Koala7039

open Koala7000.MiddleBanks Koala7014.ReverseCheck

abbrev rowWeight7045 (h : ℕ) (r : BankRow) := r.S * T7000 + 2 * h * (r.D + r.w)

abbrev sizeOK7045 (W : WindowCert) : Prop :=
  rowWeight7045 W.hi W.h0 ≤ p7000 ∧
  (W.ones 4).S * T7000 + W.hi * ((W.ones 4).D + (W.ones 4).w) < p7000

abbrev ready7045 (W : WindowCert) (s : Stage) : Prop :=
  skewCheck W.lo W.hi 25000 s.m s.r = true ∧ rowWeight7045 W.hi s.r < p7000

abbrev feasible7045 (W : WindowCert) (reserve : Reserve) (fee : ℕ) : Prop :=
  ∃ ss, (∀ s ∈ ss, ready7045 W s) ∧ listOK W reserve W.skI.A ss ∧ checks (xPlan W) reserve ∧
    payTotal W reserve ss + fee ≤ middleCap

end Koala7039
