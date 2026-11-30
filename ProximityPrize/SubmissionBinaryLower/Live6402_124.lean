import ProximityPrize.SubmissionBinaryLower.Live6402_123
import ProximityPrize.SubmissionBinaryLower.KernelPriceTarget20
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source124 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 124); cell pair.1 pair.2 49 box
def w2010 : Weights := [(1,(43981034864/65971578125)),(2,(109952612989/65971578125)),(3,(175924191114/65971578125)),(4,(65971526467/131943156250)),(6,(115293835237505661/276704854016000000)),(10,(109952612989/131943156250)),(14,(43981034864/65971578125)),(15,(87962121386/65971578125)),(26,(21990517432/65971578125)),(46,(21990517432/329857890625)),(52,(263886467474/329857890625)),(58,(21990517432/65971578125)),(60,(21990517432/65971578125)),(62,(43981034864/65971578125)),(66,(21990517432/329857890625)),(69,(21990517432/329857890625)),(80,(21990517432/329857890625)),(84,(21990517432/329857890625)),(88,(43981086522/65971578125))]
def w2011 : Weights := [(0,(130398379129039397926232949/2351353820422640000)),(1,(130398379129039397926232949/4702707640845280000)),(4,(391195137387118193778698847/9405415281690560000)),(9,(130398379129039397926232949/9405415281690560000)),(14,(117523766667199/1210000)),(46,(117523766667199/4840000)),(50,(117523766667199/1210000)),(66,(117523766667199/4840000)),(67,(117523766667199/4840000)),(68,(6722553011565109/4840000)),(80,(117523766667199/4840000)),(82,(117523766667199/1210000)),(84,(117523766667199/4840000))]
def w2012 : Weights := [(0,(19553167317412033907989241/352703073063396000)),(1,(19553167317412033907989241/705406146126792000)),(4,(19553167317412033907989241/470270764084528000)),(9,(19553167317412033907989241/1410812292253584000)),(14,(17624653106101/181500)),(46,(17624653106101/726000)),(50,(17624653106101/181500)),(66,(17624653106101/726000)),(67,(17624653106101/726000)),(68,(840278374348511/605000)),(80,(17624653106101/726000)),(82,(17624653106101/181500)),(84,(17624653106101/726000))]
def w2013 : Weights := [(0,(782390263795032746704547267/7054061461267920000)),(1,(782390263795032746704547267/14108122922535840000)),(4,(782390263795032746704547267/9405415281690560000)),(9,(782390263795032746704547267/28216245845071680000)),(14,(705142599700417/3630000)),(46,(705142599700417/14520000)),(50,(705142599700417/3630000)),(66,(705142599700417/14520000)),(67,(705142599700417/14520000)),(68,(13445106017357101/4840000)),(80,(705142599700417/14520000)),(82,(705142599700417/3630000)),(84,(705142599700417/14520000))]
def w2014 : Weights := [(0,(195564691122651910989791771/1763515365316980000)),(1,(195564691122651910989791771/3527030730633960000)),(4,(195564691122651910989791771/2351353820422640000)),(9,(195564691122651910989791771/7054061461267920000)),(14,(176266133752321/907500)),(46,(176266133752321/3630000)),(50,(176266133752321/907500)),(66,(176266133752321/3630000)),(67,(176266133752321/3630000)),(68,(3361195180563823/1210000)),(80,(176266133752321/3630000)),(82,(176266133752321/907500)),(84,(176266133752321/3630000))]
def prepared366 : Prepared := ⟨plan668,⟨461674,629146,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared366_ok : Correct prepared366 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r124_0_1 : Receipt 49 (source124 Binary6402Cover.boxes_124[0]) Binary6402Cover.boxes_124[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared366,⟨w2010,w1586,w2011,w2012⟩,by decide +kernel,prepared366_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared367 : Prepared := ⟨plan670,⟨461674,629146,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared367_ok : Correct prepared367 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r124_0_2 : Receipt 49 (source124 Binary6402Cover.boxes_124[0]) Binary6402Cover.boxes_124[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared367,⟨w2010,w1586,w2013,w2014⟩,by decide +kernel,prepared367_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared368 : Prepared := ⟨plan668,⟨461674,83886,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared368_ok : Correct prepared368 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r124_1_1 : Receipt 49 (source124 Binary6402Cover.boxes_124[1]) Binary6402Cover.boxes_124[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared368,⟨w2010,w1616,w2011,w2012⟩,by decide +kernel,prepared368_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared369 : Prepared := ⟨plan670,⟨461674,83886,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared369_ok : Correct prepared369 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r124_1_2 : Receipt 49 (source124 Binary6402Cover.boxes_124[1]) Binary6402Cover.boxes_124[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared369,⟨w2010,w1616,w2013,w2014⟩,by decide +kernel,prepared369_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared370 : Prepared := ⟨plan668,⟨461674,10485,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared370_ok : Correct prepared370 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r124_2_1 : Receipt 49 (source124 Binary6402Cover.boxes_124[2]) Binary6402Cover.boxes_124[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared370,⟨w2010,w1616,w2011,w2012⟩,by decide +kernel,prepared370_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared371 : Prepared := ⟨plan670,⟨461674,10485,17993564,17993564,3951802777,3768⟩,(22014317/100000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared371_ok : Correct prepared371 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r124_2_2 : Receipt 49 (source124 Binary6402Cover.boxes_124[2]) Binary6402Cover.boxes_124[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared371,⟨w2010,w1616,w2013,w2014⟩,by decide +kernel,prepared371_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank124_1 (i : Fin Binary6402Cover.boxes_124.size) : Receipt 49 (source124 Binary6402Cover.boxes_124[i]) Binary6402Cover.boxes_124[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r124_0_1
  · exact r124_1_1
  · exact r124_2_1
theorem bank124_2 (i : Fin Binary6402Cover.boxes_124.size) : Receipt 49 (source124 Binary6402Cover.boxes_124[i]) Binary6402Cover.boxes_124[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r124_0_2
  · exact r124_1_2
  · exact r124_2_2
end Binary6402Live
