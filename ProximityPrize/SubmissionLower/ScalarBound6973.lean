import ProximityPrize.SubmissionLower.ScalarList6973
import ProximityPrize.SubmissionLower.Protocol6973

set_option Elab.async false
namespace Koala6973.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 6973 423 1345 :=
  claim_of_frontier_caps Koala6973.ProfileList.scalar_list h

#print axioms claim_of_marks
end Koala6973.Protocol
