import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.ScalarList6978
import ProximityPrize.SubmissionLower.Protocol6978

set_option Elab.async false
namespace Koala6978.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 6982 295 937 :=
  claim_of_frontier_caps Koala6978.ProfileList.scalar_list h

#print axioms claim_of_marks
end Koala6978.Protocol
