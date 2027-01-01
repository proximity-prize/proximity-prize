import ProximityPrize.SubmissionLower.Front623
import ProximityPrize.SubmissionLower.EightDone18
import ProximityPrize.SubmissionLower.WideSettled18
import ProximityPrize.SubmissionLower.DuoSettled18
import ProximityPrize.SubmissionLower.TallDone18
import ProximityPrize.SubmissionLower.River18
import ProximityPrize.SubmissionLower.TwinDone18
import ProximityPrize.SubmissionLower.DiscNine18
import ProximityPrize.SubmissionLower.Brook18
import ProximityPrize.SubmissionLower.Flow18
import ProximityPrize.SubmissionLower.Run18
import ProximityPrize.SubmissionLower.Fly12Bound
import ProximityPrize.SubmissionLower.Dale18
import ProximityPrize.SubmissionLower.Bank18
import ProximityPrize.SubmissionLower.Bay18
import ProximityPrize.SubmissionLower.Tide18
import ProximityPrize.SubmissionLower.Foam18
import ProximityPrize.SubmissionLower.Reef18
import ProximityPrize.SubmissionLower.Isle18
import ProximityPrize.SubmissionLower.Sand18
import ProximityPrize.SubmissionLower.Coral18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 26000000
set_option maxRecDepth 60000
namespace Aster71.Contact
open Swell
def good684 := (FluxEight18.prices ++ (WideSettled18.prices ++ (DuoSettled18.prices ++ (FluxTall18.prices ++ (River18.prices ++ (FluxTwin18.prices ++ (Stone18.prices ++ (Brook18.prices ++ (Flow18.prices ++ (Run18.prices ++ (FlexRows18.prices ++ (Dale18.prices ++ (Bank18.prices ++ (Bay18.prices ++ (Tide18.prices ++ (Foam18.prices ++ (Reef18.prices ++ (Isle18.prices ++ (Sand18.prices ++ (Coral18.prices ++ nem2))))))))))))))))))))
theorem all684 : Settled18 good684 := (join18 FluxEight18.settled (join18 WideSettled18.settled (join18 DuoSettled18.settled (join18 FluxTall18.settled (join18 River18.settled (join18 FluxTwin18.settled (join18 Stone18.settled (join18 Brook18.settled (join18 Flow18.settled (join18 Run18.settled (join18 FlexRows18.settled (join18 Dale18.settled (join18 Bank18.settled (join18 Bay18.settled (join18 Tide18.settled (join18 Foam18.settled (join18 Reef18.settled (join18 Isle18.settled (join18 Sand18.settled (join18 Coral18.settled all623))))))))))))))))))))
theorem nGood684 : good684.length = 684 := by decide +kernel
end Aster71.Contact
