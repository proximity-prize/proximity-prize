import ProximityPrize.SubmissionLower.ScalarSource7000
import ProximityPrize.SubmissionLower.KListCore7000

set_option Elab.async false
set_option autoImplicit false
namespace Koala7000.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala7000.ScalarSource.small_equation w)

#print axioms scalar_list
end Koala7000.ProfileList
