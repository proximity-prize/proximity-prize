import ProximityPrize.SubmissionLower.Solve12Profile

/-!
The head charge is tabulated only on the possible products. A binary
split is checked whenever both summands and the sum are possible.
The individual geometric numerator comparison is in Solve12Head.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
namespace Koala6979.Solve12
noncomputable section

open Join03
theorem merge {w:Word} (H:Head w) (x y u v:ℕ)
    (hx:H.state x y) (hu:H.state u v) (ht:H.state (x+u) (y+v)) :
    price x y + price u v ≤ price (x+u) (y+v):=
  price_merge (subproduct hx) (subproduct hu) (subproduct ht)


end
end Koala6979.Solve12
