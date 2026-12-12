import ProximityPrize.SubmissionLower.Jet4_Low77Flat
import ProximityPrize.SubmissionLower.Jet4_Low77Store

set_option Elab.async false

namespace Koala6977.Low.Bank
structure Point where
  b : Nat
  j : Nat
  r : Nat
  tail : Nat
  fee : Nat
  even : List Piece
  odd : List Piece
deriving Inhabited
def Point.ok (v : Point) := FlatReceipt v.b v.j v.r v.tail v.even v.odd v.fee
end Koala6977.Low.Bank
