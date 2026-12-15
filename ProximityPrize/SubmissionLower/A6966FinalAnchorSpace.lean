import ProximityPrize.SubmissionLower.Fast075

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace A6966FinalAnchorSpace
open K1_13 (Geom)
open PolynomialDifferential ReedSolomon.HiddenDerivative

def cap (s : ℕ) : ℕ :=
  min s (min 58 (
  if s ≤ 120 then 58 else
  if s ≤ 121 then 57 else
  if s ≤ 122 then 56 else
  if s ≤ 123 then 55 else
  if s ≤ 124 then 54 else
  if s ≤ 125 then 53 else
  if s ≤ 126 then 52 else
  if s ≤ 127 then 51 else
  if s ≤ 128 then 50 else
  if s ≤ 129 then 49 else
  if s ≤ 130 then 48 else
  if s ≤ 131 then 47 else
  if s ≤ 132 then 46 else
  if s ≤ 133 then 45 else
  if s ≤ 134 then 44 else
  if s ≤ 135 then 43 else
  if s ≤ 136 then 42 else
  if s ≤ 137 then 41 else
  if s ≤ 138 then 40 else
  if s ≤ 139 then 39 else
  if s ≤ 140 then 38 else
  if s ≤ 141 then 37 else
  if s ≤ 142 then 36 else
  36))

end A6966FinalAnchorSpace
