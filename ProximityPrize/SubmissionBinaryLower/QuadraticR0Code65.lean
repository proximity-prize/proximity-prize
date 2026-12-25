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
def U0:Code:=[(87,(elt 10214505105895464498)),(86,(elt 6437992555830216458)),(84,(elt 3795886266784864150)),(79,(elt 12391805806882531662)),(78,(elt 17086091091394316913)),(76,(elt 6114377876826743232)),(55,(elt 5793486803624413871)),(54,(elt 9196447295745849986)),(52,(elt 1093894802639988177)),(47,(elt 11168484681323372361)),(46,(elt 16124680073011168660)),(44,(elt 4217169483129062179)),(31,(elt 11680495396712376147)),(30,(elt 16405268217432406081)),(28,(elt 12449334993163139991))]
theorem bd0:∀v∈U0,v.1<128:=by simp[U0]

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
