import ProximityPrize.SubmissionLower.Join80
import ProximityPrize.SubmissionLower.Focus27
import ProximityPrize.SubmissionLower.Link08Window
import ProximityPrize.SubmissionLower.Finish14Window

/-! At 179633 agreements the scalar and height costs are paid separately
for the four intervals with starts 1, 2416, 2734 and 33600. -/
set_option autoImplicit false
namespace ProximityPrize.Benchmark
theorem candidate : ProtocolClaim 6980 305 969 :=
  Koala6980.Join80.claim_of_counts (a := 2415) (b := 2733)
    (x := 273208252972435579) (y := 274168767830948827) (z := 231539364085623242)
    Koala6979.Finish14.through2415 Koala6980.Link08.middle Koala6980.Focus27.upper_tight
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms candidate
end ProximityPrize.Benchmark
