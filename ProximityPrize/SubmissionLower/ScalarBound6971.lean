import ProximityPrize.SubmissionLower.ScalarList6971
import ProximityPrize.SubmissionLower.Protocol6971

set_option Elab.async false
namespace Koala6971.Protocol

theorem claim_of_marks (h : MarkBound 274923206459015513) :
    ProximityPrize.Benchmark.ProtocolClaim 6971 194 617 :=
  claim_of_frontier_caps Koala6971.ProfileList.scalar_list h

#print axioms claim_of_marks
end Koala6971.Protocol
