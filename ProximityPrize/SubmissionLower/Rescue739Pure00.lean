import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace K1_13

structure Shape where
  b : ℕ
  j : ℕ
  t : ℕ
  deriving DecidableEq

abbrev taylorLength : ℕ := 133672

end K1_13
