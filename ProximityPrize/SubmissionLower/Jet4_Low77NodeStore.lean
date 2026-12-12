import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts00
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts01
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts02
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts03
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts04
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts05
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts06
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts07
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts08
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts09
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts10
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts11
import ProximityPrize.SubmissionLower.Jet4_Low77NodeFacts12

set_option Elab.async false

noncomputable section
namespace Koala6977.Low.Primary.Data
def nodes : Store TileNode (fun n => n.ok roots=true) :=
  (Store.join 1152 (Store.join 576 (Store.join 192 nodeSet0 (Store.join 192 nodeSet1 nodeSet2)) (Store.join 192 nodeSet3 (Store.join 192 nodeSet4 nodeSet5))) (Store.join 576 (Store.join 192 nodeSet6 (Store.join 192 nodeSet7 nodeSet8)) (Store.join 384 (Store.join 192 nodeSet9 nodeSet10) (Store.join 192 nodeSet11 nodeSet12))))
end Koala6977.Low.Primary.Data
