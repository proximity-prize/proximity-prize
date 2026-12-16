import ProximityPrize.SubmissionLower.LowProbes89
import ProximityPrize.SubmissionLower.Oct86Count
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false

namespace Koala6971.Order2

noncomputable section

open K1 (I K)
open K1_14 (L FX triangle)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct crtPolynomial rawBlock otherBlock
  seedWeight)
open K1_14_1_7 (Seed SeedFrac Exponent residue SimplePoles Parameter GenericField
  specialPoint genericPoint liftAt RegularDeformation SeedWindow seedWindow_read
  specialization_rank_le)
open P0_10_1_1 (regular_deformation)
open K1_13_4_2_3 (canonical canonicalJet)
open K1_13_4_2_3_1 (canonical_C canonical_X canonical_support probe grade_probe_iff)
open scoped Polynomial BigOperators

def momentN (B J : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (B+1), ∑ k ∈ Finset.range (min q J+1),
    ((q-k)*(q-k+1)/2+k*(k+1)/2)*(min k (J-k)+1)

end
end Koala6971.Order2
