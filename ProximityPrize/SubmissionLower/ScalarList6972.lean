import ProximityPrize.SubmissionLower.ScalarSource6972
import ProximityPrize.SubmissionLower.KListCore6972

set_option Elab.async false
namespace Koala6972.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6972.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala6972.ProfileList
