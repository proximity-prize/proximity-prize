import ProximityPrize.SubmissionLower.CP_EarlyJoinNormal
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinBooks_b634d5ddd86726d9

set_option Elab.async false

section Z6969Source0829
set_option autoImplicit true
namespace Research6969.EarlyJoinNormalPacket.NormalCatalogue
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (UsesSeed)
open K1_14 (Equation)
open K1_14_3 (ProjectedProduct SeedField)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Lower6960 Research6966
open Mid6971RescueGeometry (Model Family word)
open scoped Classical
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

abbrev seed (i : Fin 18) : ℕ := i.val+1
def floor (i : Fin 18) : ℕ := ![308377, 308369, 308357, 308339, 308316, 308288, 308251, 308209, 308161, 308107, 308048, 307983, 307912, 307836, 307754, 307664, 307566, 307462] i
def savedMainGrade (i : Fin 18) : ℕ := ![335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] i
def savedRescueGrade (i : Fin 18) : ℕ := ![386, 387, 387, 315, 319, 319, 371, 387, 319, 315, 319, 319, 256, 293, 293, 293, 293, 246] i
def mainBook (i : Fin 18) : JointLedger.Book := ![EarlyJoinBooks.primary1, EarlyJoinBooks.primary2, EarlyJoinBooks.primary3, EarlyJoinBooks.primary4, EarlyJoinBooks.primary5, EarlyJoinBooks.primary6, EarlyJoinBooks.primary7, EarlyJoinBooks.primary8, EarlyJoinBooks.primary9, EarlyJoinBooks.primary10, EarlyJoinBooks.primary11, EarlyJoinBooks.primary12, EarlyJoinBooks.primary13, EarlyJoinBooks.primary14, EarlyJoinBooks.primary15, EarlyJoinBooks.primary16, EarlyJoinBooks.primary17, EarlyJoinBooks.primary18] i
def rescueBook (i : Fin 18) : JointLedger.Book := ![EarlyJoinBooks.rescue1, EarlyJoinBooks.rescue2, EarlyJoinBooks.rescue3, EarlyJoinBooks.rescue4, EarlyJoinBooks.rescue5, EarlyJoinBooks.rescue6, EarlyJoinBooks.rescue7, EarlyJoinBooks.rescue8, EarlyJoinBooks.rescue9, EarlyJoinBooks.rescue10, EarlyJoinBooks.rescue11, EarlyJoinBooks.rescue12, EarlyJoinBooks.rescue13, EarlyJoinBooks.rescue14, EarlyJoinBooks.rescue15, EarlyJoinBooks.rescue16, EarlyJoinBooks.rescue17, EarlyJoinBooks.rescue18] i


end
end Research6969.EarlyJoinNormalPacket.NormalCatalogue
end Z6969Source0829
