import ProximityPrize.SubmissionLower.ScalarSource6974
import ProximityPrize.SubmissionLower.KListCore6974
import ProximityPrize.SubmissionLower.Protocol6974

set_option Elab.async false
namespace Koala6974.ProfileList

theorem scalar_list : CJ0.ScalarList A Profile.listCap :=
  scalar_list_of_interpolation (fun w => Koala6974.ScalarSource.small_equation w)

end Koala6974.ProfileList
