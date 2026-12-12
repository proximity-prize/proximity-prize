import ProximityPrize.SubmissionLower.Jet4_Low77FlagsStore
import ProximityPrize.SubmissionLower.Jet4_Low77NodeStore
import ProximityPrize.SubmissionLower.Jet4_Low77PowersStore
import ProximityPrize.SubmissionLower.Jet4_Low77ProjectionStore
import ProximityPrize.SubmissionLower.Jet4_Low77SlopesStore
import ProximityPrize.SubmissionLower.Jet4_Low77Source

set_option Elab.async false

noncomputable section
namespace Koala6977.Low.Primary.Data
def inputs : Inputs := ⟨roots,nodes,FlagReceipt.flags,Alpha.slopes,Fixed.powers,Pricing.cuts,Bank.PData.points,Pricing.tails,Pricing.tails_sound,Pricing.projections⟩
end Koala6977.Low.Primary.Data
