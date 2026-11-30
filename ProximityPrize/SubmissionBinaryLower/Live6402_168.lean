import ProximityPrize.SubmissionBinaryLower.Live6402_167
import ProximityPrize.SubmissionBinaryLower.KernelPriceTarget20
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source168 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 168); cell pair.1 pair.2 49 box
def w2528 : Weights := [(1,(241914795496/362872390625)),(2,(604787186121/362872390625)),(3,(967659576746/362872390625)),(4,(362871995863/725744781250)),(6,(634166347199158729/1521997119488000000)),(10,(604787186121/725744781250)),(14,(241914795496/362872390625)),(15,(483829985754/362872390625)),(26,(120957397748/362872390625)),(46,(21992254136/362872390625)),(52,(263907444394/362872390625)),(56,(43984508272/362872390625)),(57,(10996127068/362872390625)),(58,(120957397748/362872390625)),(62,(10996127068/362872390625)),(63,(241914795496/362872390625)),(89,(241915190258/362872390625)),(94,(120957397748/362872390625))]
def w2529 : Weights := [(0,(130398379129039397926232949/2351353820422640000)),(1,(130398379129039397926232949/4702707640845280000)),(4,(391195137387118193778698847/9405415281690560000)),(9,(130398379129039397926232949/9405415281690560000)),(14,(117523766667199/1210000)),(36,(117523766667199/1210000)),(46,(117523766667199/4840000)),(63,(117523766667199/1210000)),(67,(117523766667199/4840000)),(68,(117523766667199/4840000)),(69,(6722551632332117/4840000)),(81,(117523766667199/4840000)),(83,(117523766667199/1210000)),(85,(117523766667199/4840000)),(98,(43101031/151250))]
def w2530 : Weights := [(0,(19553167317412033907989241/352703073063396000)),(1,(19553167317412033907989241/705406146126792000)),(4,(19553167317412033907989241/470270764084528000)),(9,(19553167317412033907989241/1410812292253584000)),(14,(17624653106101/181500)),(36,(17624653106101/181500)),(46,(17624653106101/726000)),(63,(17624653106101/181500)),(67,(17624653106101/726000)),(68,(17624653106101/726000)),(69,(336111171354147/242000)),(81,(17624653106101/726000)),(83,(17624653106101/181500)),(85,(17624653106101/726000)),(98,(891926287/1210000))]
def w2531 : Weights := [(0,(782390263795032746704547267/7054061461267920000)),(1,(782390263795032746704547267/14108122922535840000)),(4,(782390263795032746704547267/9405415281690560000)),(9,(782390263795032746704547267/28216245845071680000)),(14,(705142599700417/3630000)),(36,(705142599700417/3630000)),(46,(705142599700417/14520000)),(63,(705142599700417/3630000)),(67,(705142599700417/14520000)),(68,(705142599700417/14520000)),(69,(1222282114444647/440000)),(81,(705142599700417/14520000)),(83,(705142599700417/3630000)),(85,(705142599700417/14520000)),(98,(43101031/75625))]
def w2532 : Weights := [(0,(195564691122651910989791771/1763515365316980000)),(1,(195564691122651910989791771/3527030730633960000)),(4,(195564691122651910989791771/2351353820422640000)),(9,(195564691122651910989791771/7054061461267920000)),(14,(176266133752321/907500)),(36,(176266133752321/907500)),(46,(176266133752321/3630000)),(63,(176266133752321/907500)),(67,(176266133752321/3630000)),(68,(176266133752321/3630000)),(69,(840298486260099/302500)),(81,(176266133752321/3630000)),(83,(176266133752321/907500)),(85,(176266133752321/3630000)),(98,(1235523427/1210000))]
def prepared594 : Prepared := ⟨plan668,⟨461683,629146,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared594_ok : Correct prepared594 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r168_0_1 : Receipt 49 (source168 Binary6402Cover.boxes_168[0]) Binary6402Cover.boxes_168[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared594,⟨w2528,w2388,w2529,w2530⟩,by decide +kernel,prepared594_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared595 : Prepared := ⟨plan670,⟨461683,629146,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(314573/1048576),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared595_ok : Correct prepared595 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r168_0_2 : Receipt 49 (source168 Binary6402Cover.boxes_168[0]) Binary6402Cover.boxes_168[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared595,⟨w2528,w2388,w2531,w2532⟩,by decide +kernel,prepared595_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared596 : Prepared := ⟨plan668,⟨461683,83886,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared596_ok : Correct prepared596 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r168_1_1 : Receipt 49 (source168 Binary6402Cover.boxes_168[1]) Binary6402Cover.boxes_168[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared596,⟨w2528,w2418,w2492,w2493⟩,by decide +kernel,prepared596_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared597 : Prepared := ⟨plan670,⟨461683,83886,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(1/25),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared597_ok : Correct prepared597 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r168_1_2 : Receipt 49 (source168 Binary6402Cover.boxes_168[1]) Binary6402Cover.boxes_168[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared597,⟨w2528,w2418,w2494,w2495⟩,by decide +kernel,prepared597_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared598 : Prepared := ⟨plan668,⟨461683,10485,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,4294982370,0,0⟩,target668,target669⟩
theorem prepared598_ok : Correct prepared598 := by
  constructor
  · change B6402PriceTarget.values plan668 (5*(1:ℚ))=target668
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target668_ok
  · change B6402PriceTarget.values plan668 (1811+(1:ℚ))=target669
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan668=plan669 from rfl]
    exact target669_ok
theorem r168_2_1 : Receipt 49 (source168 Binary6402Cover.boxes_168[2]) Binary6402Cover.boxes_168[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared598,⟨w2528,w2418,w2492,w2493⟩,by decide +kernel,prepared598_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared599 : Prepared := ⟨plan670,⟨461683,10485,17993564,17993564,3951802777,3768⟩,(22014741/100000000),(1/200),⟨true,85,4294967296,59,1301,432874,1073423304,8589964740,0,0⟩,target670,target671⟩
theorem prepared599_ok : Correct prepared599 := by
  constructor
  · change B6402PriceTarget.values plan670 (5*(2:ℚ))=target670
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target670_ok
  · change B6402PriceTarget.values plan670 (1811+(2:ℚ))=target671
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan670=plan671 from rfl]
    exact target671_ok
theorem r168_2_2 : Receipt 49 (source168 Binary6402Cover.boxes_168[2]) Binary6402Cover.boxes_168[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared599,⟨w2528,w2418,w2494,w2495⟩,by decide +kernel,prepared599_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank168_1 (i : Fin Binary6402Cover.boxes_168.size) : Receipt 49 (source168 Binary6402Cover.boxes_168[i]) Binary6402Cover.boxes_168[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r168_0_1
  · exact r168_1_1
  · exact r168_2_1
theorem bank168_2 (i : Fin Binary6402Cover.boxes_168.size) : Receipt 49 (source168 Binary6402Cover.boxes_168[i]) Binary6402Cover.boxes_168[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r168_0_2
  · exact r168_1_2
  · exact r168_2_2
end Binary6402Live
