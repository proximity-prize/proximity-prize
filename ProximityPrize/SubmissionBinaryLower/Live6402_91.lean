import ProximityPrize.SubmissionBinaryLower.Live6402_90
import ProximityPrize.SubmissionBinaryLower.KernelPriceTarget20
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source91 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 91); cell pair.1 pair.2 49 box
def w1689 : Weights := [(1,(43984156016/65976265625)),(2,(109960421641/65976265625)),(3,(175936687266/65976265625)),(4,(65976202423/131952531250)),(6,(115302035315155209/276724514816000000)),(10,(109960421641/131952531250)),(14,(43984156016/65976265625)),(15,(87968375234/65976265625)),(26,(21992078008/65976265625)),(52,(43984219218/65976265625)),(58,(21992078008/65976265625)),(62,(21992078008/65976265625)),(64,(43984156016/65976265625)),(90,(43984219218/65976265625))]
def w1690 : Weights := [(0,(130398379129039397926232949/2351353820422640000)),(1,(130398379129039397926232949/4702707640845280000)),(4,(391195137387118193778698847/9405415281690560000)),(9,(130398379129039397926232949/9405415281690560000)),(14,(117523766667199/1210000)),(46,(117523766667199/4840000)),(50,(117523766667199/1210000)),(68,(117523766667199/4840000)),(69,(117523766667199/4840000)),(70,(6722553011565109/4840000)),(82,(117523766667199/4840000)),(84,(117523766667199/1210000)),(86,(117523766667199/4840000))]
def w1691 : Weights := [(0,(19553167317412033907989241/352703073063396000)),(1,(19553167317412033907989241/705406146126792000)),(4,(19553167317412033907989241/470270764084528000)),(9,(19553167317412033907989241/1410812292253584000)),(14,(17624653106101/181500)),(46,(17624653106101/726000)),(50,(17624653106101/181500)),(68,(17624653106101/726000)),(69,(17624653106101/726000)),(70,(336111171354147/242000)),(82,(17624653106101/726000)),(84,(17624653106101/181500)),(86,(17624653106101/726000)),(97,(891926287/1210000))]
def w1692 : Weights := [(0,(782390263795032746704547267/7054061461267920000)),(1,(782390263795032746704547267/14108122922535840000)),(4,(782390263795032746704547267/9405415281690560000)),(9,(782390263795032746704547267/28216245845071680000)),(14,(705142599700417/3630000)),(46,(705142599700417/14520000)),(50,(705142599700417/3630000)),(68,(705142599700417/14520000)),(69,(705142599700417/14520000)),(70,(13445106017357101/4840000)),(82,(705142599700417/14520000)),(84,(705142599700417/3630000)),(86,(705142599700417/14520000))]
def w1693 : Weights := [(0,(195564691122651910989791771/1763515365316980000)),(1,(195564691122651910989791771/3527030730633960000)),(4,(195564691122651910989791771/2351353820422640000)),(9,(195564691122651910989791771/7054061461267920000)),(14,(176266133752321/907500)),(46,(176266133752321/3630000)),(50,(176266133752321/907500)),(68,(176266133752321/3630000)),(69,(176266133752321/3630000)),(70,(3361195180563823/1210000)),(82,(176266133752321/3630000)),(84,(176266133752321/907500)),(86,(176266133752321/3630000))]
def prepared360 : Prepared := ⟨plan668,⟨461682,629146,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared360_ok : Correct prepared360 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r91_0_1 : Receipt 49 (source91 Binary6402Cover.boxes_91[0]) Binary6402Cover.boxes_91[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared360,⟨w1689,w1586,w1690,w1691⟩,by decide +kernel,prepared360_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared361 : Prepared := ⟨plan670,⟨461682,629146,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared361_ok : Correct prepared361 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r91_0_2 : Receipt 49 (source91 Binary6402Cover.boxes_91[0]) Binary6402Cover.boxes_91[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared361,⟨w1689,w1586,w1692,w1693⟩,by decide +kernel,prepared361_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1694 : Weights := [(0,(19553167317412033907989241/352703073063396000)),(1,(19553167317412033907989241/705406146126792000)),(4,(19553167317412033907989241/470270764084528000)),(9,(19553167317412033907989241/1410812292253584000)),(14,(17624653106101/181500)),(46,(17624653106101/726000)),(50,(17624653106101/181500)),(68,(17624653106101/726000)),(69,(17624653106101/726000)),(70,(840278374348511/605000)),(82,(17624653106101/726000)),(84,(17624653106101/181500)),(86,(17624653106101/726000))]
def prepared362 : Prepared := ⟨plan668,⟨461682,83886,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared362_ok : Correct prepared362 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r91_1_1 : Receipt 49 (source91 Binary6402Cover.boxes_91[1]) Binary6402Cover.boxes_91[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared362,⟨w1689,w1616,w1690,w1694⟩,by decide +kernel,prepared362_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared363 : Prepared := ⟨plan670,⟨461682,83886,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared363_ok : Correct prepared363 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r91_1_2 : Receipt 49 (source91 Binary6402Cover.boxes_91[1]) Binary6402Cover.boxes_91[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared363,⟨w1689,w1616,w1692,w1693⟩,by decide +kernel,prepared363_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared364 : Prepared := ⟨plan668,⟨461682,10485,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared364_ok : Correct prepared364 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r91_2_1 : Receipt 49 (source91 Binary6402Cover.boxes_91[2]) Binary6402Cover.boxes_91[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared364,⟨w1689,w1616,w1690,w1694⟩,by decide +kernel,prepared364_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared365 : Prepared := ⟨plan670,⟨461682,10485,17993564,17993564,3951802777,3768⟩,(11007349/50000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared365_ok : Correct prepared365 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r91_2_2 : Receipt 49 (source91 Binary6402Cover.boxes_91[2]) Binary6402Cover.boxes_91[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared365,⟨w1689,w1616,w1692,w1693⟩,by decide +kernel,prepared365_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank91_1 (i : Fin Binary6402Cover.boxes_91.size) : Receipt 49 (source91 Binary6402Cover.boxes_91[i]) Binary6402Cover.boxes_91[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r91_0_1
  · exact r91_1_1
  · exact r91_2_1
theorem bank91_2 (i : Fin Binary6402Cover.boxes_91.size) : Receipt 49 (source91 Binary6402Cover.boxes_91[i]) Binary6402Cover.boxes_91[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r91_0_2
  · exact r91_1_2
  · exact r91_2_2
end Binary6402Live
