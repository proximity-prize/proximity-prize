import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.ScalarSource6978
import ProximityPrize.SubmissionLower.KListCore6978

set_option Elab.async false
namespace Koala6978.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6978.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6978.ProfileList
