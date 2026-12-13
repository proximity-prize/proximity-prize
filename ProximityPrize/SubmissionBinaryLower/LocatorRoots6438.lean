import ProximityPrize.SubmissionBinaryLower.LocatorData6438
set_option Elab.async false
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace ProximityPrize.SubmissionBinaryLower.LocatorData6438
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def rootRow (i : ℕ) := (List.range 22).map fun j => sqn j (wd (2^i))
theorem root0 : dot coeffs (rootRow 0) = 0 := by decide +kernel
theorem root1 : dot coeffs (rootRow 1) = 0 := by decide +kernel
theorem root2 : dot coeffs (rootRow 2) = 0 := by decide +kernel
theorem root3 : dot coeffs (rootRow 3) = 0 := by decide +kernel
theorem root4 : dot coeffs (rootRow 4) = 0 := by decide +kernel
theorem root5 : dot coeffs (rootRow 5) = 0 := by decide +kernel
theorem root6 : dot coeffs (rootRow 6) = 0 := by decide +kernel
theorem root7 : dot coeffs (rootRow 7) = 0 := by decide +kernel
theorem root8 : dot coeffs (rootRow 8) = 0 := by decide +kernel
theorem root9 : dot coeffs (rootRow 9) = 0 := by decide +kernel
theorem root10 : dot coeffs (rootRow 10) = 0 := by decide +kernel
theorem root11 : dot coeffs (rootRow 11) = 0 := by decide +kernel
theorem root12 : dot coeffs (rootRow 12) = 0 := by decide +kernel
theorem root13 : dot coeffs (rootRow 13) = 0 := by decide +kernel
theorem root14 : dot coeffs (rootRow 14) = 0 := by decide +kernel
theorem root15 : dot coeffs (rootRow 15) = 0 := by decide +kernel
theorem root16 : dot coeffs (rootRow 16) = 0 := by decide +kernel
theorem root17 : dot coeffs (rootRow 17) = 0 := by decide +kernel
theorem root18 : dot coeffs (rootRow 18) = 0 := by decide +kernel
theorem root19 : dot coeffs (rootRow 19) = 0 := by decide +kernel
theorem root20 : dot coeffs (rootRow 20) = 0 := by decide +kernel
end ProximityPrize.SubmissionBinaryLower.LocatorData6438
