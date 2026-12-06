import ProximityPrize.SubmissionLower.ScalarSource6973
import ProximityPrize.SubmissionLower.KListCore6973

set_option Elab.async false
namespace Koala6973.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6973.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6973.ProfileList
