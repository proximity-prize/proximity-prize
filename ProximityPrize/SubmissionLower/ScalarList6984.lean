import ProximityPrize.SubmissionLower.ScalarSource6984
import ProximityPrize.SubmissionLower.KListCore6984

set_option Elab.async false
namespace Koala6984.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6984.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6984.ProfileList
