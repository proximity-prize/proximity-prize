import ProximityPrize.SubmissionLower.ScalarList6974
import ProximityPrize.SubmissionLower.Protocol6974

set_option Elab.async false
namespace Koala6974.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 6974 251 798 :=
  claim_of_frontier_caps Koala6974.ProfileList.scalar_list h

end Koala6974.Protocol
