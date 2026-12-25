import ProximityPrize.SubmissionBinaryLower.QuadraticFixed65
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
set_option linter.unusedSimpArgs false
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
def U1:Code:=[(47,(elt 6409996695464507850)),(46,(elt 1216096813108140946)),(44,(elt 6879031632830520169)),(31,(elt 13258174857415565710)),(30,(elt 15671380520380021551)),(28,(elt 16713903715833494676))]
theorem bd1:∀v∈U1,v.1<128:=by simp[U1]

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
