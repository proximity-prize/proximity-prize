import ProximityPrize.SubmissionLower.ScalarTaper
import ProximityPrize.SubmissionLower.KListCore

set_option Elab.async false
namespace Koala6971.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6971.ScalarTaper.small_equation w)

#print axioms scalar_list
end Koala6971.ProfileList
