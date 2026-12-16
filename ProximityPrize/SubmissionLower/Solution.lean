import ProximityPrize.SubmissionLower.UpperPlan88
import ProximityPrize.SubmissionLower.Finish14Window
import ProximityPrize.SubmissionLower.Band78A1_Count

/- The scalar block certificates and low and upper ranges come from
the 316/1003 calculation. The re-partitioned middle uses the catalogue
and proof methods of gunjoh001's public PR824. -/
set_option autoImplicit false
set_option Elab.async false
namespace ProximityPrize.Benchmark

theorem candidate : ProtocolClaim 6988 316 1003 := by
  apply IRS88.of_lower_windows Koala6979.Finish14.through2415
  intro u D M Γ F lo hi
  exact (Koala6978.Band78A1.count_window M Γ F lo hi).trans (by decide)

#print axioms candidate
end ProximityPrize.Benchmark
