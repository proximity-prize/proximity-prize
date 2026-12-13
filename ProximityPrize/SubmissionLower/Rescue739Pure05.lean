import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

namespace Koala6978.Jet4.Row4Bank24000

def cap24000 (q : ℕ) : ℕ := if q < 28800 then 13920 else (1041100 - 26 * q) / 25

end Koala6978.Jet4.Row4Bank24000
