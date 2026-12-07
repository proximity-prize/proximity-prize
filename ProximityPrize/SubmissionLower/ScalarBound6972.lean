import ProximityPrize.SubmissionLower.ScalarList6972
import ProximityPrize.SubmissionLower.Protocol6972

set_option Elab.async false
namespace Koala6972.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 6972 411 1307 :=
  claim_of_frontier_caps Koala6972.ProfileList.scalar_list h

#print axioms claim_of_marks
end Koala6972.Protocol
