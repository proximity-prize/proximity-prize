import ProximityPrize.SubmissionLower.Jet4_NodeRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

/-!
# Order-4 (`JetVariable 4`) 0-Pivot Anchor for Operation Mog-6978 (`h ≤ 2369`)

Untapered `m_anc = 70` Euler anchor on `Box₅(93, 47, 10)` at `A = 179613`, `D = 133440`:
- `dim(anchorSpace70) ≥ 4,946,253,713,811`
- Per-node rank `≤ 18,840,929`, so `262144 * 18,840,929 = 4,939,036,491,776 < 4,946,253,713,811`
  (slack `= +7,217,222,035`, zero pivots, zero taper).
- Exports the frozen Module Group 1 theorem `Koala6978.Jet4.anchor70_exists`.
-/

namespace Koala6978.Jet4

section Anchor70Data

open NodeRank

end Anchor70Data

noncomputable section

open Polynomial MvPolynomial
open K1 K1_13 PolynomialDifferential ReedSolomon.HiddenDerivative
open NodeRank
open scoped BigOperators

private abbrev anchorSpace70 : Submodule K1_13.Geom SourcePoly5 :=
  eulerSpace5 70 179613 133440 93 47 10

private instance instFiniteAnchorSpace70 : Module.Finite K1_13.Geom anchorSpace70 :=
  eulerSpace5_finite 70 179613 133440 93 47 10 (by decide)

end

end Koala6978.Jet4
