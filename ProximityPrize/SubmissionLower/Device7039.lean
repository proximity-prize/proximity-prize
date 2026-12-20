import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false

namespace Koala7039.Projection
open Koala7000.MiddleBanks

structure Device where
  r : BankRow
  A : ℕ
  m : ℕ

def proved (lo hi : ℕ) (q : Device) := skewCheck lo hi q.A q.m q.r = true

end Koala7039.Projection
