import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees00
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees01
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees02
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees03
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees04
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees05
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees06
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees07
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees08
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees09
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees10
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees11
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees12
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees13
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees14
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees15
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees16
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees17
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees18
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees19
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees20
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees21
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees22
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees23
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees24
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees25
import ProximityPrize.SubmissionLower.Jet4_Low77ProjFees26

set_option Elab.async false

noncomputable section
namespace Koala6977.Low.Primary.Pricing
def projections : Store ProjPrice (fun a => a.ok cuts Bank.PData.points tails=true) :=
  (Store.join 2496 (Store.join 1152 (Store.join 576 (Store.join 192 projPart0 (Store.join 192 projPart1 projPart2)) (Store.join 192 projPart3 (Store.join 192 projPart4 projPart5))) (Store.join 576 (Store.join 192 projPart6 (Store.join 192 projPart7 projPart8)) (Store.join 384 (Store.join 192 projPart9 projPart10) (Store.join 192 projPart11 projPart12)))) (Store.join 1344 (Store.join 576 (Store.join 192 projPart13 (Store.join 192 projPart14 projPart15)) (Store.join 384 (Store.join 192 projPart16 projPart17) (Store.join 192 projPart18 projPart19))) (Store.join 576 (Store.join 192 projPart20 (Store.join 192 projPart21 projPart22)) (Store.join 384 (Store.join 192 projPart23 projPart24) (Store.join 192 projPart25 projPart26)))))
end Koala6977.Low.Primary.Pricing
