import ProximityPrize.SubmissionLower.ScalarList7000
import ProximityPrize.SubmissionLower.Protocol7000

set_option Elab.async false
set_option autoImplicit false
namespace Koala7000.Protocol

theorem claim_of_marks (h : MarkBound mcaCap) :
    ProximityPrize.Benchmark.ProtocolClaim 7045 1007 3175 :=
  claim_of_frontier_caps Koala7000.ProfileList.scalar_list h

#print axioms claim_of_marks
end Koala7000.Protocol
