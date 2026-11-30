import ProximityPrize.SubmissionBinaryLower.Live6402_47
import ProximityPrize.SubmissionBinaryLower.KernelPriceTarget9
set_option Elab.async false

-- merged module Live6402_48
section Merged_Live6402_48
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source48 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 48); cell pair.1 pair.2 21 box
def w1008 : Weights := [(40,(999937/2000000)),(46,(999937/2000000))]
def w1009 : Weights := [(0,(124851894031804564/2402984375)),(1,(58682741343289/1210000)),(4,(93638920523853423/2402984375)),(9,(31212973507951141/2402984375)),(16,(2652617158041/110000)),(35,(2652617158041/110000)),(36,(307403161608093/151250)),(38,(2652617158041/13750))]
def w1010 : Weights := [(0,(6809520876345812/131071875)),(1,(29338690933109/605000)),(4,(1702380219086453/43690625)),(9,(1702380219086453/131071875)),(16,(48225278051/2000)),(35,(48225278051/2000)),(36,(2459198365292267/1210000)),(38,(48225278051/250))]
def w1011 : Weights := [(0,(8240225003883142702/79298484375)),(1,(14670685331877/151250)),(4,(4120112501941571351/52865656250)),(9,(4120112501941571351/158596968750)),(16,(116715154922417/2420000)),(35,(116715154922417/2420000)),(36,(9836901168813639/2420000)),(38,(116715154922417/302500))]
def w1012 : Weights := [(0,(8239873411040208094/79298484375)),(1,(117360135041757/1210000)),(4,(4119936705520104047/52865656250)),(9,(4119936705520104047/158596968750)),(16,(116710174935449/2420000)),(35,(116710174935449/2420000)),(36,(9836847432883173/2420000)),(38,(116710174935449/302500))]
def prepared148 : Prepared := ⟨plan288,⟨41941,629146,11072962,11072962,3686513247,3515⟩,(999937/50000000),(314573/1048576),⟨true,53,4294967296,55,2069,432106,672272027,4294981358,0,0⟩,target288,target289⟩
theorem prepared148_ok : Correct prepared148 := by
  constructor
  · change B6402PriceTarget.values plan288 (5*(1:ℚ))=target288
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target288_ok
  · change B6402PriceTarget.values plan288 (1811+(1:ℚ))=target289
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan288=plan289 from rfl]
    exact target289_ok
theorem r48_0_1 : Receipt 21 (source48 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared148,⟨w1008,w247,w1009,w1010⟩,by decide +kernel,prepared148_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared149 : Prepared := ⟨plan290,⟨41941,629146,11072962,11072962,3686513247,3515⟩,(999937/50000000),(314573/1048576),⟨true,53,4294967296,55,2069,432106,672272027,8589962716,0,0⟩,target290,target291⟩
theorem prepared149_ok : Correct prepared149 := by
  constructor
  · change B6402PriceTarget.values plan290 (5*(2:ℚ))=target290
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target290_ok
  · change B6402PriceTarget.values plan290 (1811+(2:ℚ))=target291
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan290=plan291 from rfl]
    exact target291_ok
theorem r48_0_2 : Receipt 21 (source48 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared149,⟨w1008,w247,w1011,w1012⟩,by decide +kernel,prepared149_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1013 : Weights := [(1,(8191483904/16382984375)),(2,(24574451712/16382984375)),(3,(8191483904/3276596875)),(6,(125821072773/167761760000)),(8,(32765935616/16382984375)),(10,(8191483904/16382984375)),(36,(8191483904/16382984375))]
def prepared150 : Prepared := ⟨plan288,⟨41941,83886,11072962,11072962,3686513247,3515⟩,(999937/50000000),(1/25),⟨true,53,4294967296,55,2069,432106,672272027,4294981358,0,0⟩,target288,target289⟩
theorem prepared150_ok : Correct prepared150 := by
  constructor
  · change B6402PriceTarget.values plan288 (5*(1:ℚ))=target288
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target288_ok
  · change B6402PriceTarget.values plan288 (1811+(1:ℚ))=target289
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan288=plan289 from rfl]
    exact target289_ok
theorem r48_1_1 : Receipt 21 (source48 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared150,⟨w1013,w253,w1009,w1010⟩,by decide +kernel,prepared150_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared151 : Prepared := ⟨plan290,⟨41941,83886,11072962,11072962,3686513247,3515⟩,(999937/50000000),(1/25),⟨true,53,4294967296,55,2069,432106,672272027,8589962716,0,0⟩,target290,target291⟩
theorem prepared151_ok : Correct prepared151 := by
  constructor
  · change B6402PriceTarget.values plan290 (5*(2:ℚ))=target290
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target290_ok
  · change B6402PriceTarget.values plan290 (1811+(2:ℚ))=target291
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan290=plan291 from rfl]
    exact target291_ok
theorem r48_1_2 : Receipt 21 (source48 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared151,⟨w1013,w253,w1011,w1012⟩,by decide +kernel,prepared151_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared152 : Prepared := ⟨plan288,⟨41941,10485,11072962,11072962,3686513247,3515⟩,(999937/50000000),(1/200),⟨true,53,4294967296,55,2069,432106,672272027,4294981358,0,0⟩,target288,target289⟩
theorem prepared152_ok : Correct prepared152 := by
  constructor
  · change B6402PriceTarget.values plan288 (5*(1:ℚ))=target288
    rw [show 5*(1:ℚ)=5 by norm_num]
    exact target288_ok
  · change B6402PriceTarget.values plan288 (1811+(1:ℚ))=target289
    rw [show 1811+(1:ℚ)=1812 by norm_num,show plan288=plan289 from rfl]
    exact target289_ok
theorem r48_2_1 : Receipt 21 (source48 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared152,⟨w1013,w253,w1009,w1010⟩,by decide +kernel,prepared152_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def prepared153 : Prepared := ⟨plan290,⟨41941,10485,11072962,11072962,3686513247,3515⟩,(999937/50000000),(1/200),⟨true,53,4294967296,55,2069,432106,672272027,8589962716,0,0⟩,target290,target291⟩
theorem prepared153_ok : Correct prepared153 := by
  constructor
  · change B6402PriceTarget.values plan290 (5*(2:ℚ))=target290
    rw [show 5*(2:ℚ)=10 by norm_num]
    exact target290_ok
  · change B6402PriceTarget.values plan290 (1811+(2:ℚ))=target291
    rw [show 1811+(2:ℚ)=1813 by norm_num,show plan290=plan291 from rfl]
    exact target291_ok
theorem r48_2_2 : Receipt 21 (source48 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared153,⟨w1013,w253,w1011,w1012⟩,by decide +kernel,prepared153_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank48_1 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source48 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r48_0_1
  · exact r48_1_1
  · exact r48_2_1
theorem bank48_2 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source48 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r48_0_2
  · exact r48_1_2
  · exact r48_2_2
end Binary6402Live

end Merged_Live6402_48

-- merged module Live6402_56
section Merged_Live6402_56
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source56 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 56); cell pair.1 pair.2 21 box
theorem r56_0_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[0]) Binary6402Cover.boxes_46[0] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared0,⟨w128,w121,w788,w789⟩,by decide +kernel,prepared0_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_0_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[0]) Binary6402Cover.boxes_46[0] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared1,⟨w128,w121,w790,w791⟩,by decide +kernel,prepared1_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_1_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[1]) Binary6402Cover.boxes_46[1] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared2,⟨w128,w121,w792,w793⟩,by decide +kernel,prepared2_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_1_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[1]) Binary6402Cover.boxes_46[1] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared3,⟨w128,w121,w794,w795⟩,by decide +kernel,prepared3_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_2_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[2]) Binary6402Cover.boxes_46[2] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared4,⟨w128,w121,w796,w797⟩,by decide +kernel,prepared4_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_2_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[2]) Binary6402Cover.boxes_46[2] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared5,⟨w128,w121,w798,w799⟩,by decide +kernel,prepared5_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_3_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[3]) Binary6402Cover.boxes_46[3] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared6,⟨w128,w121,w800,w801⟩,by decide +kernel,prepared6_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_3_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[3]) Binary6402Cover.boxes_46[3] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared7,⟨w128,w121,w802,w803⟩,by decide +kernel,prepared7_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_4_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[4]) Binary6402Cover.boxes_46[4] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared8,⟨w128,w121,w804,w805⟩,by decide +kernel,prepared8_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_4_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[4]) Binary6402Cover.boxes_46[4] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared9,⟨w128,w121,w806,w807⟩,by decide +kernel,prepared9_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_5_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[5]) Binary6402Cover.boxes_46[5] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared10,⟨w128,w121,w808,w809⟩,by decide +kernel,prepared10_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_5_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[5]) Binary6402Cover.boxes_46[5] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared11,⟨w128,w121,w810,w811⟩,by decide +kernel,prepared11_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_6_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[6]) Binary6402Cover.boxes_46[6] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared12,⟨w128,w121,w812,w813⟩,by decide +kernel,prepared12_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_6_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[6]) Binary6402Cover.boxes_46[6] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared13,⟨w128,w121,w814,w815⟩,by decide +kernel,prepared13_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_7_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[7]) Binary6402Cover.boxes_46[7] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared14,⟨w362,w121,w816,w817⟩,by decide +kernel,prepared14_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_7_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[7]) Binary6402Cover.boxes_46[7] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared15,⟨w362,w121,w818,w819⟩,by decide +kernel,prepared15_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_8_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[8]) Binary6402Cover.boxes_46[8] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared16,⟨w128,w127,w820,w821⟩,by decide +kernel,prepared16_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_8_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[8]) Binary6402Cover.boxes_46[8] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared17,⟨w128,w127,w822,w823⟩,by decide +kernel,prepared17_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_9_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[9]) Binary6402Cover.boxes_46[9] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared18,⟨w128,w127,w824,w825⟩,by decide +kernel,prepared18_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_9_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[9]) Binary6402Cover.boxes_46[9] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared19,⟨w128,w127,w826,w827⟩,by decide +kernel,prepared19_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_10_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[10]) Binary6402Cover.boxes_46[10] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared20,⟨w128,w127,w828,w829⟩,by decide +kernel,prepared20_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_10_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[10]) Binary6402Cover.boxes_46[10] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared21,⟨w128,w127,w830,w831⟩,by decide +kernel,prepared21_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_11_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[11]) Binary6402Cover.boxes_46[11] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared22,⟨w128,w127,w832,w833⟩,by decide +kernel,prepared22_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_11_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[11]) Binary6402Cover.boxes_46[11] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared23,⟨w128,w127,w834,w835⟩,by decide +kernel,prepared23_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_12_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[12]) Binary6402Cover.boxes_46[12] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared78,⟨w128,w127,w836,w837⟩,by decide +kernel,prepared78_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_12_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[12]) Binary6402Cover.boxes_46[12] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared79,⟨w128,w127,w838,w839⟩,by decide +kernel,prepared79_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_13_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[13]) Binary6402Cover.boxes_46[13] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared80,⟨w128,w127,w840,w841⟩,by decide +kernel,prepared80_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_13_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[13]) Binary6402Cover.boxes_46[13] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared81,⟨w128,w127,w842,w843⟩,by decide +kernel,prepared81_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_14_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[14]) Binary6402Cover.boxes_46[14] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared82,⟨w128,w127,w844,w845⟩,by decide +kernel,prepared82_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_14_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[14]) Binary6402Cover.boxes_46[14] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared83,⟨w128,w127,w846,w847⟩,by decide +kernel,prepared83_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_15_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[15]) Binary6402Cover.boxes_46[15] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared84,⟨w128,w127,w848,w849⟩,by decide +kernel,prepared84_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_15_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[15]) Binary6402Cover.boxes_46[15] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared85,⟨w128,w127,w850,w851⟩,by decide +kernel,prepared85_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_16_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[16]) Binary6402Cover.boxes_46[16] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared86,⟨w128,w127,w852,w853⟩,by decide +kernel,prepared86_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_16_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[16]) Binary6402Cover.boxes_46[16] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared87,⟨w128,w127,w854,w855⟩,by decide +kernel,prepared87_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_17_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[17]) Binary6402Cover.boxes_46[17] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared88,⟨w362,w127,w856,w857⟩,by decide +kernel,prepared88_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_17_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[17]) Binary6402Cover.boxes_46[17] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared89,⟨w362,w127,w858,w859⟩,by decide +kernel,prepared89_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_18_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[18]) Binary6402Cover.boxes_46[18] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared64,⟨w128,w127,w860,w861⟩,by decide +kernel,prepared64_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_18_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[18]) Binary6402Cover.boxes_46[18] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared65,⟨w128,w127,w862,w863⟩,by decide +kernel,prepared65_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_19_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[19]) Binary6402Cover.boxes_46[19] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared66,⟨w128,w127,w864,w865⟩,by decide +kernel,prepared66_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_19_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[19]) Binary6402Cover.boxes_46[19] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared67,⟨w128,w127,w866,w867⟩,by decide +kernel,prepared67_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_20_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[20]) Binary6402Cover.boxes_46[20] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared68,⟨w128,w127,w868,w869⟩,by decide +kernel,prepared68_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_20_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[20]) Binary6402Cover.boxes_46[20] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared69,⟨w128,w127,w870,w871⟩,by decide +kernel,prepared69_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_21_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[21]) Binary6402Cover.boxes_46[21] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared70,⟨w128,w127,w872,w873⟩,by decide +kernel,prepared70_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_21_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[21]) Binary6402Cover.boxes_46[21] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared71,⟨w128,w127,w874,w875⟩,by decide +kernel,prepared71_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_22_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[22]) Binary6402Cover.boxes_46[22] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared90,⟨w128,w127,w876,w877⟩,by decide +kernel,prepared90_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_22_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[22]) Binary6402Cover.boxes_46[22] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared91,⟨w128,w127,w878,w879⟩,by decide +kernel,prepared91_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_23_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[23]) Binary6402Cover.boxes_46[23] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared92,⟨w128,w127,w880,w881⟩,by decide +kernel,prepared92_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_23_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[23]) Binary6402Cover.boxes_46[23] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared93,⟨w128,w127,w882,w883⟩,by decide +kernel,prepared93_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_24_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[24]) Binary6402Cover.boxes_46[24] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared94,⟨w128,w127,w884,w885⟩,by decide +kernel,prepared94_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_24_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[24]) Binary6402Cover.boxes_46[24] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared95,⟨w128,w127,w886,w887⟩,by decide +kernel,prepared95_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_25_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[25]) Binary6402Cover.boxes_46[25] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared50,⟨w128,w127,w888,w889⟩,by decide +kernel,prepared50_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_25_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[25]) Binary6402Cover.boxes_46[25] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared51,⟨w128,w127,w890,w891⟩,by decide +kernel,prepared51_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_26_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[26]) Binary6402Cover.boxes_46[26] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared52,⟨w128,w127,w892,w893⟩,by decide +kernel,prepared52_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_26_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[26]) Binary6402Cover.boxes_46[26] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared53,⟨w128,w127,w894,w895⟩,by decide +kernel,prepared53_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_27_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[27]) Binary6402Cover.boxes_46[27] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared54,⟨w128,w127,w896,w897⟩,by decide +kernel,prepared54_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_27_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[27]) Binary6402Cover.boxes_46[27] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared55,⟨w128,w127,w898,w899⟩,by decide +kernel,prepared55_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_28_1 : Receipt 21 (source56 Binary6402Cover.boxes_46[28]) Binary6402Cover.boxes_46[28] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared56,⟨w362,w127,w900,w901⟩,by decide +kernel,prepared56_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r56_28_2 : Receipt 21 (source56 Binary6402Cover.boxes_46[28]) Binary6402Cover.boxes_46[28] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared57,⟨w362,w127,w902,w903⟩,by decide +kernel,prepared57_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank56_1 (i : Fin Binary6402Cover.boxes_46.size) : Receipt 21 (source56 Binary6402Cover.boxes_46[i]) Binary6402Cover.boxes_46[i] 1 3200000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r56_0_1
  · exact r56_1_1
  · exact r56_2_1
  · exact r56_3_1
  · exact r56_4_1
  · exact r56_5_1
  · exact r56_6_1
  · exact r56_7_1
  · exact r56_8_1
  · exact r56_9_1
  · exact r56_10_1
  · exact r56_11_1
  · exact r56_12_1
  · exact r56_13_1
  · exact r56_14_1
  · exact r56_15_1
  · exact r56_16_1
  · exact r56_17_1
  · exact r56_18_1
  · exact r56_19_1
  · exact r56_20_1
  · exact r56_21_1
  · exact r56_22_1
  · exact r56_23_1
  · exact r56_24_1
  · exact r56_25_1
  · exact r56_26_1
  · exact r56_27_1
  · exact r56_28_1
theorem bank56_2 (i : Fin Binary6402Cover.boxes_46.size) : Receipt 21 (source56 Binary6402Cover.boxes_46[i]) Binary6402Cover.boxes_46[i] 2 6400000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r56_0_2
  · exact r56_1_2
  · exact r56_2_2
  · exact r56_3_2
  · exact r56_4_2
  · exact r56_5_2
  · exact r56_6_2
  · exact r56_7_2
  · exact r56_8_2
  · exact r56_9_2
  · exact r56_10_2
  · exact r56_11_2
  · exact r56_12_2
  · exact r56_13_2
  · exact r56_14_2
  · exact r56_15_2
  · exact r56_16_2
  · exact r56_17_2
  · exact r56_18_2
  · exact r56_19_2
  · exact r56_20_2
  · exact r56_21_2
  · exact r56_22_2
  · exact r56_23_2
  · exact r56_24_2
  · exact r56_25_2
  · exact r56_26_2
  · exact r56_27_2
  · exact r56_28_2
end Binary6402Live

end Merged_Live6402_56

-- merged module Live6402_57
section Merged_Live6402_57
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source57 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 57); cell pair.1 pair.2 21 box
theorem r57_0_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[0]) Binary6402Cover.boxes_47[0] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared96,⟨w544,w247,w904,w905⟩,by decide +kernel,prepared96_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_0_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[0]) Binary6402Cover.boxes_47[0] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared97,⟨w544,w247,w906,w907⟩,by decide +kernel,prepared97_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_1_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[1]) Binary6402Cover.boxes_47[1] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared98,⟨w544,w247,w908,w909⟩,by decide +kernel,prepared98_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_1_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[1]) Binary6402Cover.boxes_47[1] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared99,⟨w544,w247,w910,w911⟩,by decide +kernel,prepared99_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_2_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[2]) Binary6402Cover.boxes_47[2] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared100,⟨w544,w247,w912,w913⟩,by decide +kernel,prepared100_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_2_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[2]) Binary6402Cover.boxes_47[2] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared101,⟨w544,w247,w914,w915⟩,by decide +kernel,prepared101_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_3_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[3]) Binary6402Cover.boxes_47[3] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared102,⟨w544,w247,w916,w917⟩,by decide +kernel,prepared102_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_3_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[3]) Binary6402Cover.boxes_47[3] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared103,⟨w544,w247,w918,w919⟩,by decide +kernel,prepared103_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_4_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[4]) Binary6402Cover.boxes_47[4] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared104,⟨w544,w247,w920,w921⟩,by decide +kernel,prepared104_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_4_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[4]) Binary6402Cover.boxes_47[4] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared105,⟨w544,w247,w922,w923⟩,by decide +kernel,prepared105_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_5_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[5]) Binary6402Cover.boxes_47[5] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared106,⟨w544,w247,w924,w925⟩,by decide +kernel,prepared106_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_5_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[5]) Binary6402Cover.boxes_47[5] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared107,⟨w544,w247,w926,w927⟩,by decide +kernel,prepared107_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_6_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[6]) Binary6402Cover.boxes_47[6] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared108,⟨w544,w247,w928,w929⟩,by decide +kernel,prepared108_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_6_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[6]) Binary6402Cover.boxes_47[6] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared109,⟨w544,w247,w930,w931⟩,by decide +kernel,prepared109_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_7_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[7]) Binary6402Cover.boxes_47[7] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared110,⟨w246,w247,w932,w933⟩,by decide +kernel,prepared110_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_7_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[7]) Binary6402Cover.boxes_47[7] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared111,⟨w246,w247,w934,w935⟩,by decide +kernel,prepared111_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_8_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[8]) Binary6402Cover.boxes_47[8] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared112,⟨w544,w253,w936,w937⟩,by decide +kernel,prepared112_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_8_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[8]) Binary6402Cover.boxes_47[8] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared113,⟨w544,w253,w938,w939⟩,by decide +kernel,prepared113_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_9_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[9]) Binary6402Cover.boxes_47[9] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared114,⟨w544,w253,w940,w941⟩,by decide +kernel,prepared114_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_9_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[9]) Binary6402Cover.boxes_47[9] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared115,⟨w544,w253,w942,w943⟩,by decide +kernel,prepared115_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_10_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[10]) Binary6402Cover.boxes_47[10] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared116,⟨w544,w253,w944,w945⟩,by decide +kernel,prepared116_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_10_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[10]) Binary6402Cover.boxes_47[10] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared117,⟨w544,w253,w946,w947⟩,by decide +kernel,prepared117_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_11_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[11]) Binary6402Cover.boxes_47[11] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared118,⟨w544,w253,w948,w949⟩,by decide +kernel,prepared118_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_11_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[11]) Binary6402Cover.boxes_47[11] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared119,⟨w544,w253,w950,w951⟩,by decide +kernel,prepared119_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_12_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[12]) Binary6402Cover.boxes_47[12] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared120,⟨w544,w253,w952,w953⟩,by decide +kernel,prepared120_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_12_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[12]) Binary6402Cover.boxes_47[12] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared121,⟨w544,w253,w954,w955⟩,by decide +kernel,prepared121_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_13_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[13]) Binary6402Cover.boxes_47[13] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared122,⟨w544,w253,w956,w957⟩,by decide +kernel,prepared122_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_13_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[13]) Binary6402Cover.boxes_47[13] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared123,⟨w544,w253,w958,w959⟩,by decide +kernel,prepared123_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_14_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[14]) Binary6402Cover.boxes_47[14] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared124,⟨w544,w253,w960,w961⟩,by decide +kernel,prepared124_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_14_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[14]) Binary6402Cover.boxes_47[14] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared125,⟨w544,w253,w962,w963⟩,by decide +kernel,prepared125_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_15_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[15]) Binary6402Cover.boxes_47[15] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared126,⟨w544,w253,w964,w965⟩,by decide +kernel,prepared126_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_15_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[15]) Binary6402Cover.boxes_47[15] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared127,⟨w544,w253,w966,w967⟩,by decide +kernel,prepared127_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_16_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[16]) Binary6402Cover.boxes_47[16] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared128,⟨w455,w253,w968,w969⟩,by decide +kernel,prepared128_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_16_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[16]) Binary6402Cover.boxes_47[16] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared129,⟨w455,w253,w970,w971⟩,by decide +kernel,prepared129_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_17_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[17]) Binary6402Cover.boxes_47[17] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared130,⟨w544,w253,w972,w973⟩,by decide +kernel,prepared130_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_17_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[17]) Binary6402Cover.boxes_47[17] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared131,⟨w544,w253,w974,w975⟩,by decide +kernel,prepared131_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_18_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[18]) Binary6402Cover.boxes_47[18] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared132,⟨w544,w253,w976,w977⟩,by decide +kernel,prepared132_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_18_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[18]) Binary6402Cover.boxes_47[18] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared133,⟨w544,w253,w978,w979⟩,by decide +kernel,prepared133_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_19_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[19]) Binary6402Cover.boxes_47[19] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared134,⟨w544,w253,w980,w981⟩,by decide +kernel,prepared134_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_19_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[19]) Binary6402Cover.boxes_47[19] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared135,⟨w544,w253,w982,w983⟩,by decide +kernel,prepared135_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_20_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[20]) Binary6402Cover.boxes_47[20] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared136,⟨w544,w253,w984,w985⟩,by decide +kernel,prepared136_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_20_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[20]) Binary6402Cover.boxes_47[20] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared137,⟨w544,w253,w986,w987⟩,by decide +kernel,prepared137_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_21_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[21]) Binary6402Cover.boxes_47[21] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared138,⟨w544,w253,w988,w989⟩,by decide +kernel,prepared138_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_21_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[21]) Binary6402Cover.boxes_47[21] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared139,⟨w544,w253,w990,w991⟩,by decide +kernel,prepared139_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_22_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[22]) Binary6402Cover.boxes_47[22] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared140,⟨w544,w253,w992,w993⟩,by decide +kernel,prepared140_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_22_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[22]) Binary6402Cover.boxes_47[22] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared141,⟨w544,w253,w994,w995⟩,by decide +kernel,prepared141_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_23_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[23]) Binary6402Cover.boxes_47[23] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared142,⟨w544,w253,w996,w997⟩,by decide +kernel,prepared142_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_23_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[23]) Binary6402Cover.boxes_47[23] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared143,⟨w544,w253,w998,w999⟩,by decide +kernel,prepared143_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_24_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[24]) Binary6402Cover.boxes_47[24] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared144,⟨w544,w253,w1000,w1001⟩,by decide +kernel,prepared144_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_24_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[24]) Binary6402Cover.boxes_47[24] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared145,⟨w544,w253,w1002,w1003⟩,by decide +kernel,prepared145_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_25_1 : Receipt 21 (source57 Binary6402Cover.boxes_47[25]) Binary6402Cover.boxes_47[25] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared146,⟨w455,w253,w1004,w1005⟩,by decide +kernel,prepared146_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r57_25_2 : Receipt 21 (source57 Binary6402Cover.boxes_47[25]) Binary6402Cover.boxes_47[25] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared147,⟨w455,w253,w1006,w1007⟩,by decide +kernel,prepared147_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank57_1 (i : Fin Binary6402Cover.boxes_47.size) : Receipt 21 (source57 Binary6402Cover.boxes_47[i]) Binary6402Cover.boxes_47[i] 1 2100000000000000000 (3/100) := by
  change Fin 26 at i
  fin_cases i
  · exact r57_0_1
  · exact r57_1_1
  · exact r57_2_1
  · exact r57_3_1
  · exact r57_4_1
  · exact r57_5_1
  · exact r57_6_1
  · exact r57_7_1
  · exact r57_8_1
  · exact r57_9_1
  · exact r57_10_1
  · exact r57_11_1
  · exact r57_12_1
  · exact r57_13_1
  · exact r57_14_1
  · exact r57_15_1
  · exact r57_16_1
  · exact r57_17_1
  · exact r57_18_1
  · exact r57_19_1
  · exact r57_20_1
  · exact r57_21_1
  · exact r57_22_1
  · exact r57_23_1
  · exact r57_24_1
  · exact r57_25_1
theorem bank57_2 (i : Fin Binary6402Cover.boxes_47.size) : Receipt 21 (source57 Binary6402Cover.boxes_47[i]) Binary6402Cover.boxes_47[i] 2 4200000000000000000 (3/100) := by
  change Fin 26 at i
  fin_cases i
  · exact r57_0_2
  · exact r57_1_2
  · exact r57_2_2
  · exact r57_3_2
  · exact r57_4_2
  · exact r57_5_2
  · exact r57_6_2
  · exact r57_7_2
  · exact r57_8_2
  · exact r57_9_2
  · exact r57_10_2
  · exact r57_11_2
  · exact r57_12_2
  · exact r57_13_2
  · exact r57_14_2
  · exact r57_15_2
  · exact r57_16_2
  · exact r57_17_2
  · exact r57_18_2
  · exact r57_19_2
  · exact r57_20_2
  · exact r57_21_2
  · exact r57_22_2
  · exact r57_23_2
  · exact r57_24_2
  · exact r57_25_2
end Binary6402Live

end Merged_Live6402_57

-- merged module Live6402_58
section Merged_Live6402_58
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source58 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 58); cell pair.1 pair.2 21 box
theorem r58_0_1 : Receipt 21 (source58 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared148,⟨w1008,w247,w1009,w1010⟩,by decide +kernel,prepared148_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r58_0_2 : Receipt 21 (source58 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared149,⟨w1008,w247,w1011,w1012⟩,by decide +kernel,prepared149_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r58_1_1 : Receipt 21 (source58 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared150,⟨w1013,w253,w1009,w1010⟩,by decide +kernel,prepared150_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r58_1_2 : Receipt 21 (source58 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared151,⟨w1013,w253,w1011,w1012⟩,by decide +kernel,prepared151_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r58_2_1 : Receipt 21 (source58 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared152,⟨w1013,w253,w1009,w1010⟩,by decide +kernel,prepared152_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r58_2_2 : Receipt 21 (source58 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared153,⟨w1013,w253,w1011,w1012⟩,by decide +kernel,prepared153_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank58_1 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source58 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r58_0_1
  · exact r58_1_1
  · exact r58_2_1
theorem bank58_2 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source58 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r58_0_2
  · exact r58_1_2
  · exact r58_2_2
end Binary6402Live

end Merged_Live6402_58

-- merged module Live6402_66
section Merged_Live6402_66
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source66 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 66); cell pair.1 pair.2 21 box
def w1014 : Weights := [(15,(1256322066416739490070956379/111215343566992500000)),(33,(1256322066416739490070956379/111215343566992500000)),(34,(76184361079107540468267167003/111215343566992500000)),(36,(1256322066416739490070956379/13901917945874062500)),(43,(426036997440272785977518023/18535890594498750000)),(46,(21069218423943/7225000))]
def w1015 : Weights := [(15,(10025123510641005821364355183/889722748535940000000)),(33,(10025123510641005821364355183/889722748535940000000)),(34,(609299116471250188840430882071/889722748535940000000)),(36,(10025123510641005821364355183/111215343566992500000)),(43,(1701380048862783901334232703/74143562377995000000)),(46,(10311801533937/3612500))]
def w1016 : Weights := [(15,(1256322063768751511830956379/55607671783496250000)),(33,(1256322063768751511830956379/55607671783496250000)),(34,(76184361140011263967787167003/55607671783496250000)),(36,(1256322063768751511830956379/6950958972937031250)),(43,(426036992144296829497518023/9267945297249375000)),(46,(21069218423943/3612500))]
def w1017 : Weights := [(15,(20075756342763047482674636643/889722748535940000000)),(33,(20075756342763047482674636643/889722748535940000000)),(34,(1218774395170239397123228464811/889722748535940000000)),(36,(20075756342763047482674636643/111215343566992500000)),(43,(3405534123408028228473648103/74143562377995000000)),(46,(490515387201/85000))]
theorem r66_0_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[0]) Binary6402Cover.boxes_46[0] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared0,⟨w544,w247,w1014,w1015⟩,by decide +kernel,prepared0_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_0_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[0]) Binary6402Cover.boxes_46[0] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared1,⟨w544,w247,w1016,w1017⟩,by decide +kernel,prepared1_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1018 : Weights := [(15,(684670496586956650101/60607692800000)),(33,(684670496586956650101/60607692800000)),(34,(207583203154961357801841/303038464000000)),(36,(684670496586956650101/7575961600000)),(43,(1741671773032003252443/75759616000000)),(46,(15324911819272414078332230099675563/34707708028387328000000000000))]
def w1019 : Weights := [(15,(27319457281896008495649/2424307712000000)),(33,(27319457281896008495649/2424307712000000)),(34,(97655345717602479015801/142606336000000)),(36,(27319457281896008495649/303038464000000)),(43,(2783344536025305567559/121215385600000))]
def w1020 : Weights := [(15,(684670496586956650101/30303846400000)),(33,(684670496586956650101/30303846400000)),(34,(207583203154961357801841/151519232000000)),(36,(684670496586956650101/3787980800000)),(43,(1741671773032003252443/37879808000000)),(46,(15324477972922059236732230099675563/17353854014193664000000000000))]
def w1021 : Weights := [(15,(54706426260109376342541/2424307712000000)),(33,(54706426260109376342541/2424307712000000)),(34,(3320807664028397197646037/2424307712000000)),(36,(54706426260109376342541/303038464000000)),(43,(27850133724380626902567/606076928000000)),(46,(110061425730584033987315006138657847/277661664227098624000000000000))]
theorem r66_1_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[1]) Binary6402Cover.boxes_46[1] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared2,⟨w544,w247,w1018,w1019⟩,by decide +kernel,prepared2_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_1_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[1]) Binary6402Cover.boxes_46[1] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared3,⟨w544,w247,w1020,w1021⟩,by decide +kernel,prepared3_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1022 : Weights := [(15,(684577233527179668033/60607692800000)),(33,(684577233527179668033/60607692800000)),(34,(12211407553343277102333/17825792000000)),(36,(684577233527179668033/7575961600000)),(43,(1740128563539534756303/75759616000000)),(46,(36334665321822729679904127819074271/34707708028387328000000000000))]
def w1023 : Weights := [(15,(27315735935364710166717/2424307712000000)),(33,(27315735935364710166717/2424307712000000)),(34,(1660226468169462004834053/2424307712000000)),(36,(27315735935364710166717/303038464000000)),(43,(13904404531766122730039/606076928000000)),(46,(156164045146716498564037792614657223/277661664227098624000000000000))]
def w1024 : Weights := [(15,(684577233527179668033/30303846400000)),(33,(684577233527179668033/30303846400000)),(34,(12211407553343277102333/8912896000000)),(36,(684577233527179668033/3787980800000)),(43,(1740128563539534756303/37879808000000)),(46,(36334231475472374838304127819074271/17353854014193664000000000000))]
def w1025 : Weights := [(15,(54698974370875189586553/2424307712000000)),(33,(54698974370875189586553/2424307712000000)),(34,(3320979057480783493033761/2424307712000000)),(36,(54698974370875189586553/303038464000000)),(43,(27825469839145046392683/606076928000000)),(46,(447132186616721690831805170961247931/277661664227098624000000000000))]
theorem r66_2_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[2]) Binary6402Cover.boxes_46[2] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared4,⟨w544,w247,w1022,w1023⟩,by decide +kernel,prepared4_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_2_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[2]) Binary6402Cover.boxes_46[2] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared5,⟨w544,w247,w1024,w1025⟩,by decide +kernel,prepared5_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1026 : Weights := [(15,(338823465663951617433387447156357071/30440739667476210778112000000)),(18,(19670819339965717908262738395217201/15220369833738105389056000000)),(24,(19670819339965717908262738395217201/15220369833738105389056000000)),(32,(19670819339965717908262738395217201/15220369833738105389056000000)),(33,(260140188304088745800336493575488267/30440739667476210778112000000)),(34,(20769617294871984338626778837388478513/30440739667476210778112000000)),(36,(73937633291528110599543299802902487/895315872572829728768000000)),(43,(26809190502494875336124503864205/974103669359238744899584)),(46,(841255374123/289000))]
def w1027 : Weights := [(15,(123767358925324934274264844282050431/11170913639440811294720000000)),(18,(8263672735131363156701257023999361/5585456819720405647360000000)),(24,(8263672735131363156701257023999361/5585456819720405647360000000)),(32,(8263672735131363156701257023999361/5585456819720405647360000000)),(33,(90712667984799481647459816186052987/11170913639440811294720000000)),(34,(7619808133099774780292756688629975169/11170913639440811294720000000)),(36,(453751072025642921313553092008204919/5585456819720405647360000000)),(43,(1981837762695526961976468014521/71493847292421192286208)),(46,(20585972398347/7225000))]
def w1028 : Weights := [(15,(338823443971634099691307447156357071/15220369833738105389056000000)),(18,(19670906109235788876582738395217201/7610184916869052694528000000)),(24,(19670906109235788876582738395217201/7610184916869052694528000000)),(32,(19670906109235788876582738395217201/7610184916869052694528000000)),(33,(260139819534690944184976493575488267/15220369833738105389056000000)),(34,(20769617316564301856368858837388478513/15220369833738105389056000000)),(36,(73937602667079850257783299802902487/447657936286414864384000000)),(43,(26809197444036481013590103864205/487051834679619372449792)),(46,(841255374123/144500))]
def w1029 : Weights := [(15,(27043716914428648677475345281806879511/1217629586699048431124480000000)),(18,(1687327895943530421445445439128420841/608814793349524215562240000000)),(24,(1687327895943530421445445439128420841/608814793349524215562240000000)),(32,(1687327895943530421445445439128420841/608814793349524215562240000000)),(33,(20294405330654526991693563525293196147/1217629586699048431124480000000)),(34,(1661344279441099836248762333993804379369/1217629586699048431124480000000)),(36,(99738228177996942602674153931585413839/608814793349524215562240000000)),(43,(430490527218185104855011936178401/7792829354873909959196672)),(46,(20809171360719/3612500))]
theorem r66_3_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[3]) Binary6402Cover.boxes_46[3] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared6,⟨w544,w247,w1026,w1027⟩,by decide +kernel,prepared6_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_3_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[3]) Binary6402Cover.boxes_46[3] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared7,⟨w544,w247,w1028,w1029⟩,by decide +kernel,prepared7_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1030 : Weights := [(0,(4025320485720206291053/37879808000000)),(15,(228005882075855595199/22727884800000)),(18,(228005882075855595199/22727884800000)),(31,(228005882075855595199/22727884800000)),(34,(25529774089394169786477/37879808000000)),(36,(228005882075855595199/2840985600000)),(43,(340415486181002133947/7102464000000))]
def w1031 : Weights := [(0,(32123028099574068330917/303038464000000)),(15,(3032600833268728078017/303038464000000)),(18,(3032600833268728078017/303038464000000)),(31,(3032600833268728078017/303038464000000)),(34,(204180826837100634227109/303038464000000)),(36,(3032600833268728078017/37879808000000)),(43,(906091917925948989121/18939904000000))]
def w1032 : Weights := [(0,(4025320485720206291053/18939904000000)),(15,(228005882075855595199/11363942400000)),(18,(228005882075855595199/11363942400000)),(31,(228005882075855595199/11363942400000)),(34,(25529774089394169786477/18939904000000)),(36,(228005882075855595199/1420492800000)),(43,(340415486181002133947/3551232000000))]
def w1033 : Weights := [(0,(12865153609368720967949/60607692800000)),(15,(18218087440357238234759/909115392000000)),(18,(18218087440357238234759/909115392000000)),(31,(18218087440357238234759/909115392000000)),(34,(408419146538148962577729/303038464000000)),(36,(18218087440357238234759/113639424000000)),(43,(43532886542786129491/454557696000))]
theorem r66_4_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[4]) Binary6402Cover.boxes_46[4] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared8,⟨w544,w247,w1030,w1031⟩,by decide +kernel,prepared8_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_4_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[4]) Binary6402Cover.boxes_46[4] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared9,⟨w544,w247,w1032,w1033⟩,by decide +kernel,prepared9_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1034 : Weights := [(16,(6013862143500763663482178494697517587/683059184593489371987968000000)),(18,(13493809773992595915272804591081235949/683059184593489371987968000000)),(34,(470973885370800325205356364180777817049/683059184593489371987968000000)),(43,(1002895335650750507201403399447315/21857893906991659903614976)),(46,(20897245374543/7225000))]
def w1035 : Weights := [(16,(47967567020996072767789240730876402907/5464473476747914975903744000000)),(18,(21576980089956026269766123804016105633/1092894695349582995180748800000)),(34,(30138180734701711468052527615560611781/43715787813983319807229952000)),(43,(7994105934087058057345742628644315/174863151255933279228919808)),(46,(2556569321253/903125))]
def w1036 : Weights := [(16,(6013862035039176074771778494697517587/341529592296744685993984000000)),(18,(13493810641685296624956004591081235949/341529592296744685993984000000)),(34,(470973888516186365277957964180777817049/341529592296744685993984000000)),(43,(1002895273176876056104212999447315/10928946953495829951807488)),(46,(20897245374543/3612500))]
def w1037 : Weights := [(16,(96078779711153050798040242539539451711/5464473476747914975903744000000)),(18,(215835537688594172308121016828328798401/5464473476747914975903744000000)),(34,(7535064872869371623833203583181008242141/5464473476747914975903744000000)),(43,(16017331940134134419261946633004095/174863151255933279228919808)),(46,(8270156863647/1445000))]
theorem r66_5_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[5]) Binary6402Cover.boxes_46[5] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared10,⟨w544,w247,w1034,w1035⟩,by decide +kernel,prepared10_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_5_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[5]) Binary6402Cover.boxes_46[5] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared11,⟨w544,w247,w1036,w1037⟩,by decide +kernel,prepared11_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1038 : Weights := [(16,(9603534309053478965913568521878809459/1149173472233173943975936000000)),(18,(26588654417977424717784874902787720333/1149173472233173943975936000000)),(34,(807272890683518127679092659980326179833/1149173472233173943975936000000)),(43,(1390225466797288643447526635125875/36773551111461566207229952)),(46,(4144366572831/1445000))]
def w1039 : Weights := [(16,(76619650840501112282513360224336828219/9193387777865391551807488000000)),(18,(212343250979436708137727135683735705797/9193387777865391551807488000000)),(34,(1291273583605731391009372410262883259101/1838677555573078310361497600000)),(43,(11091646866055738805089091471671355/294188408891692529657839616)),(46,(20278085102217/7225000))]
def w1040 : Weights := [(16,(9603534200591891377203168521878809459/574586736116586971987968000000)),(18,(26588655285670125427468074902787720333/574586736116586971987968000000)),(34,(807272893828904167751694259980326179833/574586736116586971987968000000)),(43,(1390225404323414192350336235125875/18386775555730783103614976)),(46,(4144366572831/722500))]
def w1041 : Weights := [(16,(153448385389678410812801485572473432607/9193387777865391551807488000000)),(18,(85010662070870246486104036704965574957/1838677555573078310361497600000)),(34,(12914555111991079310649277363317575137917/9193387777865391551807488000000)),(43,(22213516356509660653968693396971295/294188408891692529657839616)),(46,(10250225063127/1806250))]
theorem r66_6_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[6]) Binary6402Cover.boxes_46[6] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared12,⟨w544,w247,w1038,w1039⟩,by decide +kernel,prepared12_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_6_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[6]) Binary6402Cover.boxes_46[6] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared13,⟨w544,w247,w1040,w1041⟩,by decide +kernel,prepared13_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1042 : Weights := [(1,(18431483904/36862984375)),(2,(55294451712/36862984375)),(3,(18431483904/7372596875)),(6,(283107322773/377476960000)),(8,(73725935616/36862984375)),(9,(18431483904/36862984375)),(34,(18431483904/36862984375))]
def w1043 : Weights := [(8,(141781363576290881411019576169764576187/4596577960860795721927731000000)),(16,(8585155228320777607003309963851509/1315092757559772755004000000)),(18,(8585155228320777607003309963851509/1315092757559772755004000000)),(34,(13324003720416555364805075707451489781991/18386311843443182887710924000000)),(43,(20994992844022481379231543816676775/588361978990181852406749568)),(46,(101837863817433/36125000))]
def w1044 : Weights := [(8,(1414729915006178617667931016611943663/45965779608607957219277310000)),(16,(2140688862942846722776687419942029/328773189389943188751000000)),(18,(2140688862942846722776687419942029/328773189389943188751000000)),(34,(3329647246728546829300598245155331591447/4596577960860795721927731000000)),(43,(5238787677657692685735621265506053/147090494747545463101687392)),(46,(24907161972177/9031250))]
def w1045 : Weights := [(8,(141781367480908034604593976169764576187/2298288980430397860963865500000)),(16,(8585155104196341127003309963851509/657546378779886377502000000)),(18,(8585155104196341127003309963851509/657546378779886377502000000)),(34,(13324003755124215398410298107451489781991/9193155921721591443855462000000)),(43,(20994992344232439046126187016676775/294180989495090926203374784)),(46,(101837863817433/18062500))]
def w1046 : Weights := [(8,(283255045502801982646631043906240780251/4596577960860795721927731000000)),(16,(17147960016296084876717467635394021/1315092757559772755004000000)),(18,(17147960016296084876717467635394021/1315092757559772755004000000)),(34,(5328520952574891517435216425440498000299/3677262368688636577542184800000)),(43,(41950230750166452924997712752424623/588361978990181852406749568)),(46,(201471402056841/36125000))]
theorem r66_7_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[7]) Binary6402Cover.boxes_46[7] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared14,⟨w1042,w247,w1043,w1044⟩,by decide +kernel,prepared14_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_7_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[7]) Binary6402Cover.boxes_46[7] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared15,⟨w1042,w247,w1045,w1046⟩,by decide +kernel,prepared15_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1047 : Weights := [(15,(144665294386733055576026270419/6243452366888880000000)),(33,(144665294386733055576026270419/6243452366888880000000)),(34,(8767722663037878918589633095403/6243452366888880000000)),(36,(144665294386733055576026270419/780431545861110000000)),(43,(24617306239623948769454454079/520287697240740000000)),(46,(3906557410001/650000))]
def w1048 : Weights := [(15,(72195532782710014472172934973/3121726183444440000000)),(33,(72195532782710014472172934973/3121726183444440000000)),(34,(4382932454318007284526627409901/3121726183444440000000)),(36,(72195532782710014472172934973/390215772930555000000)),(43,(12293246647239130524745964543/260143848620370000000)),(46,(3844885568911/650000))]
def w1049 : Weights := [(15,(56731487914781208375261497513/1224206346448800000000)),(33,(56731487914781208375261497513/1224206346448800000000)),(34,(3438322612980389196176785075601/1224206346448800000000)),(36,(56731487914781208375261497513/153025793306100000000)),(43,(9653845522174931305647987713/102017195537400000000)),(46,(2031409852422727/169000000))]
def w1050 : Weights := [(15,(87593020175985946069490302121/1891955262693600000000)),(33,(87593020175985946069490302121/1891955262693600000000)),(34,(5313209601257200330866882693617/1891955262693600000000)),(36,(87593020175985946069490302121/236494407836700000000)),(43,(14910262856334765386186333921/157662938557800000000)),(46,(2015410668324127/169000000))]
theorem r66_8_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[8]) Binary6402Cover.boxes_46[8] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared16,⟨w544,w253,w1047,w1048⟩,by decide +kernel,prepared16_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_8_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[8]) Binary6402Cover.boxes_46[8] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared17,⟨w544,w253,w1049,w1050⟩,by decide +kernel,prepared17_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1051 : Weights := [(15,(1642416052233212628199/70883737600000)),(33,(1642416052233212628199/70883737600000)),(34,(497713872692950709417019/354418688000000)),(36,(1642416052233212628199/8860467200000)),(43,(4192086063122342953353/88604672000000))]
def w1052 : Weights := [(15,(4098506495638477063417/177209344000000)),(33,(4098506495638477063417/177209344000000)),(34,(248798460387130035359137/177209344000000)),(36,(4098506495638477063417/22151168000000)),(43,(2094168913063011241707/44302336000000))]
def w1053 : Weights := [(15,(32848321032087663040659/708837376000000)),(33,(32848321032087663040659/708837376000000)),(34,(1990855490009561351326411/708837376000000)),(36,(32848321032087663040659/88604672000000)),(43,(16768344246069640104377/177209344000000))]
def w1054 : Weights := [(15,(32818253198540276706921/708837376000000)),(33,(32818253198540276706921/708837376000000)),(34,(1990622103944924692141201/708837376000000)),(36,(32818253198540276706921/88604672000000)),(43,(3352172873274942784063/35441868800000))]
theorem r66_9_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[9]) Binary6402Cover.boxes_46[9] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared18,⟨w544,w253,w1051,w1052⟩,by decide +kernel,prepared18_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_9_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[9]) Binary6402Cover.boxes_46[9] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared19,⟨w544,w253,w1053,w1054⟩,by decide +kernel,prepared19_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1055 : Weights := [(15,(52555515333005402919/2268279603200)),(33,(52555515333005402919/2268279603200)),(34,(1990881341887127979678991/1417674752000000)),(36,(52555515333005402919/283534950400)),(43,(16764745051622524237477/354418688000000))]
def w1056 : Weights := [(15,(131147720263126677177/5670699008000)),(33,(131147720263126677177/5670699008000)),(34,(995206743390770834387037/708837376000000)),(36,(131147720263126677177/708837376000)),(43,(8374879145133213968639/177209344000000))]
def w1057 : Weights := [(15,(1051110306257670964179/22682796032000)),(33,(1051110306257670964179/22682796032000)),(34,(7963525364499506383031647/2835349504000000)),(36,(1051110306257670964179/2835349504000)),(43,(67058980180816682195477/708837376000000))]
def w1058 : Weights := [(15,(1050148168506471285801/22682796032000)),(33,(1050148168506471285801/22682796032000)),(34,(7962591725589299278923661/2835349504000000)),(36,(1050148168506471285801/2835349504000)),(43,(13405814601581146814467/141767475200000))]
theorem r66_10_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[10]) Binary6402Cover.boxes_46[10] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared20,⟨w544,w253,w1055,w1056⟩,by decide +kernel,prepared20_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_10_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[10]) Binary6402Cover.boxes_46[10] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared21,⟨w544,w253,w1057,w1058⟩,by decide +kernel,prepared21_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1059 : Weights := [(15,(3284494901638264658053/141767475200000)),(33,(3284494901638264658053/141767475200000)),(34,(995466523711139887643713/708837376000000)),(36,(3284494901638264658053/17720934400000)),(43,(8378659451303836217291/177209344000000)),(46,(152836957464345595055674824459306193/30444304447045632000000000000))]
def w1060 : Weights := [(15,(8196171530929751164699/354418688000000)),(33,(8196171530929751164699/354418688000000)),(34,(497616274362245738847379/354418688000000)),(36,(8196171530929751164699/44302336000000)),(43,(4185586128825193239889/88604672000000))]
def w1061 : Weights := [(15,(65689898007614696201673/1417674752000000)),(33,(65689898007614696201673/1417674752000000)),(34,(3981866093320017189884657/1417674752000000)),(36,(65689898007614696201673/177209344000000)),(43,(33514637792384323967323/354418688000000)),(46,(203778550651510433442250203276249643/20296202964697088000000000000))]
def w1062 : Weights := [(15,(65629768513717326868587/1417674752000000)),(33,(65629768513717326868587/1417674752000000)),(34,(3981399179207203594823267/1417674752000000)),(36,(65629768513717326868587/177209344000000)),(43,(33499696552586681602369/354418688000000)),(46,(7533993951266971556383453210325939/1845109360427008000000000000))]
theorem r66_11_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[11]) Binary6402Cover.boxes_46[11] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared22,⟨w544,w253,w1059,w1060⟩,by decide +kernel,prepared22_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_11_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[11]) Binary6402Cover.boxes_46[11] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared23,⟨w544,w253,w1061,w1062⟩,by decide +kernel,prepared23_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1063 : Weights := [(15,(47801794303311522694461/1212153856000000)),(33,(47801794303311522694461/1212153856000000)),(34,(3176189828044217658476421/1212153856000000)),(36,(47801794303311522694461/151519232000000)),(43,(19053121582996001525687/303038464000000)),(46,(62557166364891/9031250))]
def w1064 : Weights := [(15,(47773815957951701418171/1212153856000000)),(33,(47773815957951701418171/1212153856000000)),(34,(3175968190382548354953011/1212153856000000)),(36,(47773815957951701418171/151519232000000)),(43,(19046900971922988761649/303038464000000)),(46,(249037291330047/36125000))]
def w1065 : Weights := [(15,(47801794303311522694461/606076928000000)),(33,(47801794303311522694461/606076928000000)),(34,(3176189828044217658476421/606076928000000)),(36,(47801794303311522694461/75759616000000)),(43,(19053121582996001525687/151519232000000)),(46,(62557166364891/4515625))]
def w1066 : Weights := [(15,(5973479512157031172407/75759616000000)),(33,(5973479512157031172407/75759616000000)),(34,(397009906815433483103247/75759616000000)),(36,(5973479512157031172407/9469952000000)),(43,(2381252270309314730917/18939904000000)),(46,(99853718806347/7225000))]
theorem r66_12_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[12]) Binary6402Cover.boxes_46[12] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared78,⟨w544,w253,w1063,w1064⟩,by decide +kernel,prepared78_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_12_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[12]) Binary6402Cover.boxes_46[12] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared79,⟨w544,w253,w1065,w1066⟩,by decide +kernel,prepared79_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1067 : Weights := [(15,(3532381618770891845713548765248241821/91322219002428632334336000000)),(18,(273396144482539993532075114858458723/45661109501214316167168000000)),(24,(273396144482539993532075114858458723/45661109501214316167168000000)),(32,(273396144482539993532075114858458723/45661109501214316167168000000)),(33,(2438797040840731871585248305814406929/91322219002428632334336000000)),(34,(47618903530410628208115886491562747463/18264443800485726466867200000)),(36,(4254181917556955805064606495566891223/15220369833738105389056000000)),(43,(246259186911480468709239552385079/2922311008077716234698752)),(46,(125033846688861/18062500))]
def w1068 : Weights := [(15,(235212935490094260303866449067409653/6088147933495242155622400000)),(18,(93905491021172837923740285085126199/15220369833738105389056000000)),(24,(93905491021172837923740285085126199/15220369833738105389056000000)),(32,(93905491021172837923740285085126199/15220369833738105389056000000)),(33,(800442713365779949824371104996543469/30440739667476210778112000000)),(34,(4668249010562008790114847052507287239/1790631745145659457536000000)),(36,(846946250939204203291725511184512413/3044073966747621077811200000)),(43,(4839982569701065798724174083723/57300215844661102641152)),(46,(248876519369841/36125000))]
def w1069 : Weights := [(15,(3532381553693939292487308765248241821/45661109501214316167168000000)),(18,(273396404790350206437035114858458723/22830554750607158083584000000)),(24,(273396404790350206437035114858458723/22830554750607158083584000000)),(32,(273396404790350206437035114858458723/22830554750607158083584000000)),(33,(2438795934532538466739168305814406929/45661109501214316167168000000)),(34,(47618903543426018718761134491562747463/9132221900242863233433600000)),(36,(4254181396941335379254686495566891223/7610184916869052694528000000)),(43,(246259207736105285741636352385079/1461155504038858117349376)),(46,(125033846688861/9031250))]
def w1070 : Weights := [(15,(441286549416698183285337353655667543/5707638687651789520896000000)),(18,(2040789412382869555597970057281561/167871726107405574144000000)),(24,(2040789412382869555597970057281561/167871726107405574144000000)),(32,(2040789412382869555597970057281561/167871726107405574144000000)),(33,(60502573874932610700935077952104279/1141527737530357904179200000)),(34,(29760952994302183841632523331499144361/5707638687651789520896000000)),(36,(530559699204749606971840653251245829/951273114608631586816000000)),(43,(30818565992965112098007707667749/182644438004857264668672)),(46,(99789369909339/7225000))]
theorem r66_13_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[13]) Binary6402Cover.boxes_46[13] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared80,⟨w544,w253,w1067,w1068⟩,by decide +kernel,prepared80_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_13_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[13]) Binary6402Cover.boxes_46[13] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared81,⟨w544,w253,w1069,w1070⟩,by decide +kernel,prepared81_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1071 : Weights := [(0,(28504207971629608619893/75759616000000)),(15,(2654329566197510535249/75759616000000)),(18,(2654329566197510535249/75759616000000)),(31,(2654329566197510535249/75759616000000)),(34,(195560045276441133076341/75759616000000)),(36,(2654329566197510535249/9469952000000)),(43,(711262185948222421073/4734976000000))]
def w1072 : Weights := [(0,(28487450061455322943939/75759616000000)),(15,(2652775989592610709639/75759616000000)),(18,(2652775989592610709639/75759616000000)),(31,(2652775989592610709639/75759616000000)),(34,(195547920619464353812931/75759616000000)),(36,(2652775989592610709639/9469952000000)),(43,(710922897234048393351/4734976000000))]
def w1073 : Weights := [(0,(28504207971629608619893/37879808000000)),(15,(2654329566197510535249/37879808000000)),(18,(2654329566197510535249/37879808000000)),(31,(2654329566197510535249/37879808000000)),(34,(195560045276441133076341/37879808000000)),(36,(2654329566197510535249/4734976000000)),(43,(711262185948222421073/2367488000000))]
def w1074 : Weights := [(0,(712396189107811071379/946995200000)),(15,(331694312175538485363/4734976000000)),(18,(331694312175538485363/4734976000000)),(31,(331694312175538485363/4734976000000)),(34,(24444249545950785899487/4734976000000)),(36,(331694312175538485363/591872000000)),(43,(88886614639776565363/295936000000))]
theorem r66_14_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[14]) Binary6402Cover.boxes_46[14] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared82,⟨w544,w253,w1071,w1072⟩,by decide +kernel,prepared82_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_14_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[14]) Binary6402Cover.boxes_46[14] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared83,⟨w544,w253,w1073,w1074⟩,by decide +kernel,prepared83_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1075 : Weights := [(16,(124415898027939211984569093604436937071/4098355107560936231927808000000)),(18,(296129589720328696036109802862470180497/4098355107560936231927808000000)),(34,(10848069635472119641145927065679652580973/4098355107560936231927808000000)),(43,(5947702323054585097667766506519077/43715787813983319807229952)),(46,(498284207814261/72250000))]
def w1076 : Weights := [(16,(41441176951872216084426913508697936531/1366118369186978743975936000000)),(18,(98704212886905902178208901482915874157/1366118369186978743975936000000)),(34,(723188213437168577421315066241057690693/273223673837395748795187200000)),(43,(5941178770179575650387857996252051/43715787813983319807229952)),(46,(495904161197313/72250000))]
def w1077 : Weights := [(16,(124415897377169686452306693604436937071/2049177553780468115963904000000)),(18,(296129594926484900294209002862470180497/2049177553780468115963904000000)),(34,(10848069654344435881581536665679652580973/2049177553780468115963904000000)),(43,(5947702198106836195473385706519077/21857893906991659903614976)),(46,(498284207814261/36125000))]
def w1078 : Weights := [(16,(3109245400590714336131180755991854121/51229438844511702899097600000)),(18,(7403028453955712614776544755845499863/51229438844511702899097600000)),(34,(1355993338767736017550118738822470118599/256147194222558514495488000000)),(43,(743055955247802434179411348206575/2732236738373957487951872)),(46,(99419363751543/7225000))]
theorem r66_15_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[15]) Binary6402Cover.boxes_46[15] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared84,⟨w544,w253,w1075,w1076⟩,by decide +kernel,prepared84_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_15_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[15]) Binary6402Cover.boxes_46[15] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared85,⟨w544,w253,w1077,w1078⟩,by decide +kernel,prepared85_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1079 : Weights := [(16,(197554020311921471459770752889030206251/6895040833399043663855616000000)),(18,(23576361571584936686901248771422444061/275801633335961746554224640000)),(34,(3718363099496463032438109008407914306157/1379008166679808732771123200000)),(43,(7745380772809422240844394776895161/73547102222923132414459904)),(46,(495708654504789/72250000))]
def w1080 : Weights := [(16,(13161405598179987812852148359393978003/459669388893269577590374400000)),(18,(196400841327886029019635949204590669601/2298346944466347887951872000000)),(34,(6196916505402366542775421729732530415293/2298346944466347887951872000000)),(43,(7738718201232444612601276966172127/73547102222923132414459904)),(46,(493331809834017/72250000))]
def w1081 : Weights := [(16,(197554019661151945927508352889030206251/3447520416699521831927808000000)),(18,(23576361779831184857225216771422444061/137900816667980873277112320000)),(34,(3718363103270926280525230928407914306157/689504083339904366385561600000)),(43,(7745380647861673338650013976895161/36773551111461566207229952)),(46,(495708654504789/36125000))]
def w1082 : Weights := [(16,(24685962328299200675796723584042744833/430940052087440228990976000000)),(18,(73663251926919343582437582878174532607/430940052087440228990976000000)),(34,(136700615482003044291671331874525784243/25349414828672954646528000000)),(43,(967757092031640729875443037484971/4596693888932695775903744)),(46,(98904572575479/7225000))]
theorem r66_16_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[16]) Binary6402Cover.boxes_46[16] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared86,⟨w544,w253,w1079,w1080⟩,by decide +kernel,prepared86_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_16_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[16]) Binary6402Cover.boxes_46[16] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared87,⟨w544,w253,w1081,w1082⟩,by decide +kernel,prepared87_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1083 : Weights := [(8,(13096450377443384767916754890521121257/109442332401447517188755500000)),(16,(8107267180881059147324632917843671/375740787874220787144000000)),(18,(8107267180881059147324632917843671/375740787874220787144000000)),(34,(14614015556780640389408235442316814895841/5253231955269480825060264000000)),(43,(5466700393493615469230416528878417/56034474189541128800642816)),(46,(245319016963383/36125000))]
def w1084 : Weights := [(8,(91634325657993570146351027385530797641/766096326810132620321288500000)),(16,(18904253209037285417180923876059189/876728505039848503336000000)),(18,(18904253209037285417180923876059189/876728505039848503336000000)),(34,(34096425040394819388681925579843964134067/12257541228962121925140616000000)),(43,(38244287527760724034534786269254745/392241319326787901604499712)),(46,(61033436635941/9031250))]
def w1085 : Weights := [(8,(91675153292873218907679684233647848799/383048163405066310160644250000)),(16,(56750870017918541071272430424905697/1315092757559772755004000000)),(18,(56750870017918541071272430424905697/1315092757559772755004000000)),(34,(102298108966879802793068092896217704270887/18386311843443182887710924000000)),(43,(38266902421261946729209344502148919/196120659663393950802249856)),(46,(245319016963383/18062500))]
def w1086 : Weights := [(8,(11456848123550541676478552771280031901/47881020425633288770080531250)),(16,(14182964219876897949275455779268703/328773189389943188751000000)),(18,(14182964219876897949275455779268703/328773189389943188751000000)),(34,(5114685092801199820321074760249394914717/919315592172159144385546200000)),(43,(9563904959650687609053106230164499/49030164915848487700562464)),(46,(97891077447603/7225000))]
theorem r66_17_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[17]) Binary6402Cover.boxes_46[17] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared88,⟨w1042,w253,w1083,w1084⟩,by decide +kernel,prepared88_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_17_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[17]) Binary6402Cover.boxes_46[17] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared89,⟨w1042,w253,w1085,w1086⟩,by decide +kernel,prepared89_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1087 : Weights := [(15,(81309752057646035263120058581/2497380946755552000000)),(33,(81309752057646035263120058581/2497380946755552000000)),(34,(4927847680990558037743116077149/2497380946755552000000)),(36,(81309752057646035263120058581/312172618344444000000)),(43,(2767406616220611731413093793/41623015779259200000))]
def w1088 : Weights := [(15,(81200004043274317336671226123/2497380946755552000000)),(33,(81200004043274317336671226123/2497380946755552000000)),(34,(4927105878404281965225428229091/2497380946755552000000)),(36,(81200004043274317336671226123/312172618344444000000)),(43,(13824651417198276295303786699/208115078896296000000))]
def w1089 : Weights := [(15,(18068833772450944083150045113/277486771861728000000)),(33,(18068833772450944083150045113/277486771861728000000)),(34,(1095077262447869463563890741793/277486771861728000000)),(36,(18068833772450944083150045113/34685846482716000000)),(43,(614979245238733861321935997/4624779531028800000))]
def w1090 : Weights := [(15,(401259256487401526577550867/6166372708038400000)),(33,(401259256487401526577550867/6166372708038400000)),(34,(24333222719775147850526640491/6166372708038400000)),(36,(401259256487401526577550867/770796588504800000)),(43,(1024507843705903407225745813/7707965885048000000))]
theorem r66_18_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[18]) Binary6402Cover.boxes_46[18] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared64,⟨w544,w253,w1087,w1088⟩,by decide +kernel,prepared64_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_18_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[18]) Binary6402Cover.boxes_46[18] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared65,⟨w544,w253,w1089,w1090⟩,by decide +kernel,prepared65_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1091 : Weights := [(15,(4615646936441979451979/141767475200000)),(33,(4615646936441979451979/141767475200000)),(34,(1398684618550846815752271/708837376000000)),(36,(4615646936441979451979/17720934400000)),(43,(25895809117463027771726202458903545/389323667558349687327031296))]
def w1092 : Weights := [(15,(4609619925362668992221/141767475200000)),(33,(4609619925362668992221/141767475200000)),(34,(279690145314537445315109/141767475200000)),(36,(4609619925362668992221/17720934400000)),(43,(25891038324470246496065921530417855/389323667558349687327031296))]
def w1093 : Weights := [(15,(9231293870368597960839/141767475200000)),(33,(9231293870368597960839/141767475200000)),(34,(215182248949189007275783/54525952000000)),(36,(9231293870368597960839/17720934400000)),(43,(17263872870166730659064177418253615/129774555852783229109010432))]
def w1094 : Weights := [(15,(9225280200763729804257/141767475200000)),(33,(9225280200763729804257/141767475200000)),(34,(111885434484311615509237/28353495040000)),(36,(9225280200763729804257/17720934400000)),(43,(17262286126066751939267924602525945/129774555852783229109010432))]
theorem r66_19_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[19]) Binary6402Cover.boxes_46[19] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared66,⟨w544,w253,w1091,w1092⟩,by decide +kernel,prepared66_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_19_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[19]) Binary6402Cover.boxes_46[19] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared67,⟨w544,w253,w1093,w1094⟩,by decide +kernel,prepared67_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1095 : Weights := [(15,(23077839807842879988061/708837376000000)),(33,(23077839807842879988061/708837376000000)),(34,(1398693700661288213004453/708837376000000)),(36,(23077839807842879988061/88604672000000)),(43,(25865392910345474415829390156182643/388960238194515285054062592))]
def w1096 : Weights := [(15,(23047705268064661959739/708837376000000)),(33,(23047705268064661959739/708837376000000)),(34,(1398459796823906935606963/708837376000000)),(36,(23047705268064661959739/88604672000000)),(43,(25860630884559969820116844047159157/388960238194515285054062592))]
def w1097 : Weights := [(15,(46155679603109170452801/708837376000000)),(33,(46155679603109170452801/708837376000000)),(34,(2797387400560334939667241/708837376000000)),(36,(46155679603109170452801/88604672000000)),(43,(17243595398760553712333244062858821/129653412731505095018020864))]
def w1098 : Weights := [(15,(46125611769561784119063/708837376000000)),(33,(46125611769561784119063/708837376000000)),(34,(2797154014495698280482031/708837376000000)),(36,(46125611769561784119063/88604672000000)),(43,(1326308582353379264235789528332671/9973339440885007309078528))]
theorem r66_20_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[20]) Binary6402Cover.boxes_46[20] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared68,⟨w544,w253,w1095,w1096⟩,by decide +kernel,prepared68_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_20_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[20]) Binary6402Cover.boxes_46[20] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared69,⟨w544,w253,w1097,w1098⟩,by decide +kernel,prepared69_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1099 : Weights := [(15,(738465605121539226141/22682796032000)),(33,(738465605121539226141/22682796032000)),(34,(5594847450242272535764049/2835349504000000)),(36,(738465605121539226141/2835349504000)),(43,(103218083076217111053698954147471975/1552933517867385922032500736))]
def w1100 : Weights := [(15,(737501332843991905659/22682796032000)),(33,(737501332843991905659/22682796032000)),(34,(1118782348006219982790843/567069900800000)),(36,(737501332843991905659/2835349504000)),(43,(103199105357647162743062558497453025/1552933517867385922032500736))]
def w1101 : Weights := [(15,(1476931209840641358081/22682796032000)),(33,(1476931209840641358081/22682796032000)),(34,(11189694897435539535843781/2835349504000000)),(36,(1476931209840641358081/2835349504000)),(43,(68812055884976588306009451698695025/517644505955795307344166912))]
def w1102 : Weights := [(15,(1475969072089441679703/22682796032000)),(33,(1475969072089441679703/22682796032000)),(34,(2237752251705066486347159/567069900800000)),(36,(1475969072089441679703/2835349504000)),(43,(68805743981899366980778420273315175/517644505955795307344166912))]
theorem r66_21_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[21]) Binary6402Cover.boxes_46[21] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared70,⟨w544,w253,w1099,w1100⟩,by decide +kernel,prepared70_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_21_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[21]) Binary6402Cover.boxes_46[21] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared71,⟨w544,w253,w1101,w1102⟩,by decide +kernel,prepared71_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1103 : Weights := [(15,(894484452602188760229/17825792000000)),(33,(894484452602188760229/17825792000000)),(34,(1010265598547116970371069/303038464000000)),(36,(894484452602188760229/2228224000000)),(43,(6064465446791372696799/75759616000000))]
def w1104 : Weights := [(15,(894072972115896115239/17825792000000)),(33,(894072972115896115239/17825792000000)),(34,(1010210202516021096342639/303038464000000)),(36,(894072972115896115239/2228224000000)),(43,(6062908548242060568517/75759616000000))]
def w1105 : Weights := [(15,(14311751239329048387/142606336000)),(33,(14311751239329048387/142606336000)),(34,(2020531196768676501388159/303038464000000)),(36,(14311751239329048387/17825792000)),(43,(12128930891628516275573/75759616000000))]
def w1106 : Weights := [(15,(357711667057738037133/3565158400000)),(33,(357711667057738037133/3565158400000)),(34,(118851524903705608162217/17825792000000)),(36,(357711667057738037133/445644800000)),(43,(2425475487890240082199/15151923200000))]
theorem r66_22_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[22]) Binary6402Cover.boxes_46[22] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared90,⟨w544,w253,w1103,w1104⟩,by decide +kernel,prepared90_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_22_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[22]) Binary6402Cover.boxes_46[22] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared91,⟨w544,w253,w1105,w1106⟩,by decide +kernel,prepared91_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1107 : Weights := [(15,(60819882758902176138459/1212153856000000)),(33,(60819882758902176138459/1212153856000000)),(34,(32329430196828328410383/9697230848000)),(36,(60819882758902176138459/151519232000000)),(43,(969672907736679231801/12121538560000))]
def w1108 : Weights := [(15,(60791904413542354862169/1212153856000000)),(33,(60791904413542354862169/1212153856000000)),(34,(808191427388374349554893/242430771200000)),(36,(60791904413542354862169/151519232000000)),(43,(24235602082343968030987/303038464000000))]
def w1109 : Weights := [(15,(973118123985641782077/9697230848000)),(33,(973118123985641782077/9697230848000)),(34,(8082357547904814841739761/1212153856000000)),(36,(973118123985641782077/1212153856000)),(43,(48483645379022213695067/303038464000000))]
def w1110 : Weights := [(15,(24322369817218935225843/242430771200000)),(33,(24322369817218935225843/242430771200000)),(34,(8082136400863315254438871/1212153856000000)),(36,(24322369817218935225843/30303846400000)),(43,(9695487707595849267673/60607692800000))]
theorem r66_23_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[23]) Binary6402Cover.boxes_46[23] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared92,⟨w544,w253,w1107,w1108⟩,by decide +kernel,prepared92_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_23_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[23]) Binary6402Cover.boxes_46[23] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared93,⟨w544,w253,w1109,w1110⟩,by decide +kernel,prepared93_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1111 : Weights := [(15,(22499874579251942517624593549057714279/456611095012143161671680000000)),(18,(1627194558709876996823789298792273049/228305547506071580835840000000)),(24,(1627194558709876996823789298792273049/228305547506071580835840000000)),(32,(1627194558709876996823789298792273049/228305547506071580835840000000)),(33,(15991096344412434530329436353888622083/456611095012143161671680000000)),(34,(1514652022752203969746737546685489485721/456611095012143161671680000000)),(36,(1605167167126635001693714268671950821/4476579362864148643840000000)),(43,(311532398769917014268908755892753/2922311008077716234698752))]
def w1112 : Weights := [(15,(22478829355840513354163404010488229149/456611095012143161671680000000)),(18,(1669225366870927428753235570312872419/228305547506071580835840000000)),(24,(1669225366870927428753235570312872419/228305547506071580835840000000)),(32,(1669225366870927428753235570312872419/228305547506071580835840000000)),(33,(15801927888356803639150461729236739473/456611095012143161671680000000)),(34,(1514583039476564545480809812178163045091/456611095012143161671680000000)),(36,(27189730196335805424295812730129518167/76101849168690526945280000000)),(43,(312119189557289426586341562890123/2922311008077716234698752))]
def w1113 : Weights := [(15,(14999916166828187990717511745563139183/152203698337381053890560000000)),(18,(1084797239990151175502431866478901393/76101849168690526945280000000)),(24,(1084797239990151175502431866478901393/76101849168690526945280000000)),(32,(1084797239990151175502431866478901393/76101849168690526945280000000)),(33,(10660727206867583288707784279647533611/152203698337381053890560000000)),(34,(1009768015222360506960298659716985381777/152203698337381053890560000000)),(36,(54575678467361996085357887649858049767/76101849168690526945280000000)),(43,(207688279696214188754238818982985/974103669359238744899584))]
def w1114 : Weights := [(15,(14992916621022837173207730388241467593/152203698337381053890560000000)),(18,(1098776496052570273227720858833013303/76101849168690526945280000000)),(24,(1098776496052570273227720858833013303/76101849168690526945280000000)),(32,(1098776496052570273227720858833013303/76101849168690526945280000000)),(33,(10597810636812556080296846952909414381/152203698337381053890560000000)),(34,(1009745071697922602154641455268228773687/152203698337381053890560000000)),(36,(54477784003828497326692317258800803857/76101849168690526945280000000)),(43,(207883443649291565512831578808895/974103669359238744899584))]
theorem r66_24_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[24]) Binary6402Cover.boxes_46[24] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared94,⟨w544,w253,w1111,w1112⟩,by decide +kernel,prepared94_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_24_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[24]) Binary6402Cover.boxes_46[24] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared95,⟨w544,w253,w1113,w1114⟩,by decide +kernel,prepared95_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1115 : Weights := [(15,(4100751278605105715269386981129357510833/85564411744774935720230912000000)),(18,(1522435313566326941518021413656412766439/85564411744774935720230912000000)),(31,(34188727795494455468385189283326676141/1974563347956344670466867200000)),(32,(1289157982519389386875682783736472372197/42782205872387467860115456000000)),(34,(13669633182738424937534647587773159280809/4140213471521367857430528000000)),(36,(4100751278605105715269386981129357510833/10695551468096866965028864000000)),(43,(87426443047250167149654785070014629/631860271346030294549397504))]
def w1116 : Weights := [(15,(4098885656738274063270895151689139165803/85564411744774935720230912000000)),(18,(1521568526638191889474637211093347246749/85564411744774935720230912000000)),(31,(34158437098502219956987106668918478591/1974563347956344670466867200000)),(32,(1288658565050041086898128970297895959527/42782205872387467860115456000000)),(34,(13668992226771181510083065934063544619923/4140213471521367857430528000000)),(36,(4098885656738274063270895151689139165803/10695551468096866965028864000000)),(43,(87396754184416825939657118273868839/631860271346030294549397504))]
def w1117 : Weights := [(15,(8201502557190287083733291794528613288379/85564411744774935720230912000000)),(18,(3044870616229750938490969616857829094093/85564411744774935720230912000000)),(31,(113962424448158962464112697459618976537/3290938913260574450778112000000)),(32,(2578315970480268072621161088835392097143/42782205872387467860115456000000)),(34,(9113088788108555751663091506941776150561/1380071157173789285810176000000)),(36,(8201502557190287083733291794528613288379/10695551468096866965028864000000)),(43,(58284295369325382226578784344388925/210620090448676764849799168))]
def w1118 : Weights := [(15,(8199641065089624400527270339918367756509/85564411744774935720230912000000)),(18,(3044005748033056141128367670415545125083/85564411744774935720230912000000)),(31,(113912051706342876292695299420716578287/3290938913260574450778112000000)),(32,(2577817658528284129699451334751411315713/42782205872387467860115456000000)),(34,(9112875609062449885642947304462817428263/1380071157173789285810176000000)),(36,(8199641065089624400527270339918367756509/10695551468096866965028864000000)),(43,(58274420988272345111355431967806955/210620090448676764849799168))]
theorem r66_25_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[25]) Binary6402Cover.boxes_46[25] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared50,⟨w544,w253,w1115,w1116⟩,by decide +kernel,prepared50_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_25_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[25]) Binary6402Cover.boxes_46[25] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared51,⟨w544,w253,w1117,w1118⟩,by decide +kernel,prepared51_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1119 : Weights := [(16,(158354576541481102569777266663254484761/4098355107560936231927808000000)),(18,(376328685628800030284486266939742396647/4098355107560936231927808000000)),(34,(13800761641347169803688155330386986750507/4098355107560936231927808000000)),(43,(7578184669858869000377148177074355/43715787813983319807229952))]
def w1120 : Weights := [(16,(158261994993821839057695259796239357283/4098355107560936231927808000000)),(18,(376313449571882639029352398835395838621/4098355107560936231927808000000)),(34,(13800521424317343117504970218194687529929/4098355107560936231927808000000)),(43,(7571619956919213195184858139382305/43715787813983319807229952))]
def w1121 : Weights := [(16,(105569717243465002667637629422806980369/1366118369186978743975936000000)),(18,(250885793849543239885276524266212061423/1366118369186978743975936000000)),(34,(1840101554399442973975899104887021910583/273223673837395748795187200000)),(43,(15156369087380472759984147312439825/43715787813983319807229952))]
def w1122 : Weights := [(16,(21107785008168017980039835112333826443/273223673837395748795187200000)),(18,(50176145281230468437007108424829320821/273223673837395748795187200000)),(34,(9200427876903177327878336557956099131461/1366118369186978743975936000000)),(43,(15149818906179476956574241978760375/43715787813983319807229952))]
theorem r66_26_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[26]) Binary6402Cover.boxes_46[26] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared52,⟨w544,w253,w1119,w1120⟩,by decide +kernel,prepared52_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_26_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[26]) Binary6402Cover.boxes_46[26] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared53,⟨w544,w253,w1121,w1122⟩,by decide +kernel,prepared53_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1123 : Weights := [(16,(251410530008106208272962950236840013693/6895040833399043663855616000000)),(18,(749480066409237500269005783257096855683/6895040833399043663855616000000)),(34,(4730681949852138990689206625532154644011/1379008166679808732771123200000)),(43,(9865378953006075984786385084010367/73547102222923132414459904))]
def w1124 : Weights := [(16,(251277379581953251281978271553311477487/6895040833399043663855616000000)),(18,(749275263798722591947351621068571762961/6895040833399043663855616000000)),(34,(23652349976506487198577641659195624935149/6895040833399043663855616000000)),(43,(9858675276738288233536006245688997/73547102222923132414459904))]
def w1125 : Weights := [(16,(167607019544552655785680163769944080213/2298346944466347887951872000000)),(18,(499653380996419274454089723079668224171/2298346944466347887951872000000)),(34,(3153787968576245889138620115921409128211/459669388893269577590374400000)),(43,(19730757652937838642263348588643925/73547102222923132414459904))]
def w1126 : Weights := [(16,(33512546863407716862550333596401583031/459669388893269577590374400000)),(18,(69146749422496532633547429211632341/318110303732366489681920000)),(34,(15768587367272331349026856377865178391897/2298346944466347887951872000000)),(43,(19724068816019841234679268319970195/73547102222923132414459904))]
theorem r66_27_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[27]) Binary6402Cover.boxes_46[27] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared54,⟨w544,w253,w1123,w1124⟩,by decide +kernel,prepared54_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_27_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[27]) Binary6402Cover.boxes_46[27] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared55,⟨w544,w253,w1125,w1126⟩,by decide +kernel,prepared55_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1127 : Weights := [(8,(116586219113771530454339736050825630633/766096326810132620321288500000)),(16,(4248657836471134329454732744333079/154716795007032088824000000)),(18,(4248657836471134329454732744333079/154716795007032088824000000)),(34,(26030321476028423064994003877999517266813/7354524737377273155084369600000)),(43,(48716440273208363594618838757819489/392241319326787901604499712))]
def w1128 : Weights := [(8,(4661824225951783379747981885517623179/30643853072405304812851540000)),(16,(72188991129868376826392465056934213/2630185515119545510008000000)),(18,(72188991129868376826392465056934213/2630185515119545510008000000)),(34,(130142796379204801920788650697847838465379/36772623686886365775421848000000)),(43,(48693715724926107361599988739418499/392241319326787901604499712))]
def w1129 : Weights := [(8,(233172439491511207583197291161705070947/766096326810132620321288500000)),(16,(1926058212269948536700091009193631/35069140201593940133440000)),(18,(1926058212269948536700091009193631/35069140201593940133440000)),(34,(86767738285724493920445349370834307343569/12257541228962121925140616000000)),(43,(97432879864331971464049361801759875/392241319326787901604499712))]
def w1130 : Weights := [(8,(46626383185811546047128195298203576753/153219265362026524064257700000)),(16,(9627750558176008873718813324924037/175345701007969700667200000)),(18,(9627750558176008873718813324924037/175345701007969700667200000)),(34,(86764807786796256313409930121259322025871/12257541228962121925140616000000)),(43,(97410205619421673739570675258773165/392241319326787901604499712))]
theorem r66_28_1 : Receipt 21 (source66 Binary6402Cover.boxes_46[28]) Binary6402Cover.boxes_46[28] 1 3200000000000000000 (1/100) := Or.inr ⟨prepared56,⟨w1042,w253,w1127,w1128⟩,by decide +kernel,prepared56_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r66_28_2 : Receipt 21 (source66 Binary6402Cover.boxes_46[28]) Binary6402Cover.boxes_46[28] 2 6400000000000000000 (1/100) := Or.inr ⟨prepared57,⟨w1042,w253,w1129,w1130⟩,by decide +kernel,prepared57_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank66_1 (i : Fin Binary6402Cover.boxes_46.size) : Receipt 21 (source66 Binary6402Cover.boxes_46[i]) Binary6402Cover.boxes_46[i] 1 3200000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r66_0_1
  · exact r66_1_1
  · exact r66_2_1
  · exact r66_3_1
  · exact r66_4_1
  · exact r66_5_1
  · exact r66_6_1
  · exact r66_7_1
  · exact r66_8_1
  · exact r66_9_1
  · exact r66_10_1
  · exact r66_11_1
  · exact r66_12_1
  · exact r66_13_1
  · exact r66_14_1
  · exact r66_15_1
  · exact r66_16_1
  · exact r66_17_1
  · exact r66_18_1
  · exact r66_19_1
  · exact r66_20_1
  · exact r66_21_1
  · exact r66_22_1
  · exact r66_23_1
  · exact r66_24_1
  · exact r66_25_1
  · exact r66_26_1
  · exact r66_27_1
  · exact r66_28_1
theorem bank66_2 (i : Fin Binary6402Cover.boxes_46.size) : Receipt 21 (source66 Binary6402Cover.boxes_46[i]) Binary6402Cover.boxes_46[i] 2 6400000000000000000 (1/100) := by
  change Fin 29 at i
  fin_cases i
  · exact r66_0_2
  · exact r66_1_2
  · exact r66_2_2
  · exact r66_3_2
  · exact r66_4_2
  · exact r66_5_2
  · exact r66_6_2
  · exact r66_7_2
  · exact r66_8_2
  · exact r66_9_2
  · exact r66_10_2
  · exact r66_11_2
  · exact r66_12_2
  · exact r66_13_2
  · exact r66_14_2
  · exact r66_15_2
  · exact r66_16_2
  · exact r66_17_2
  · exact r66_18_2
  · exact r66_19_2
  · exact r66_20_2
  · exact r66_21_2
  · exact r66_22_2
  · exact r66_23_2
  · exact r66_24_2
  · exact r66_25_2
  · exact r66_26_2
  · exact r66_27_2
  · exact r66_28_2
end Binary6402Live

end Merged_Live6402_66

-- merged module Live6402_67
section Merged_Live6402_67
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source67 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 67); cell pair.1 pair.2 21 box
def w1131 : Weights := [(43,1)]
def w1132 : Weights := [(0,(1182202106432148100877872409/22217558159554560000)),(1,(1182202106432148100877872409/44435116319109120000)),(4,(1182202106432148100877872409/29623410879406080000)),(9,(1182202106432148100877872409/88870232638218240000)),(16,(1484493159054913/69120000)),(34,(1484493159054913/69120000)),(35,(87073896689388373/69120000)),(37,(1484493159054913/8640000)),(44,(97535918593879/5760000)),(47,(20742831527869/5760000))]
def w1133 : Weights := [(0,(1181410058029640598684039617/22217558159554560000)),(1,(1181410058029640598684039617/44435116319109120000)),(4,(1181410058029640598684039617/29623410879406080000)),(9,(1181410058029640598684039617/88870232638218240000)),(16,(1483800382836961/69120000)),(34,(1483800382836961/69120000)),(35,(87066714464189497/69120000)),(37,(1483800382836961/8640000)),(44,(3901299901669/230400)),(47,(20661981432829/5760000))]
def w1134 : Weights := [(0,(1182202089543665604365872409/11108779079777280000)),(1,(1182202089543665604365872409/22217558159554560000)),(4,(1182202089543665604365872409/14811705439703040000)),(9,(1182202089543665604365872409/44435116319109120000)),(16,(1484493159054913/34560000)),(34,(1484493159054913/34560000)),(35,(87073896689388373/34560000)),(37,(1484493159054913/4320000)),(44,(97535918593879/2880000)),(47,(20742831527869/2880000))]
def w1135 : Weights := [(0,(47272277679480757805454149/444351163191091200)),(1,(47272277679480757805454149/888702326382182400)),(4,(47272277679480757805454149/592468217588121600)),(9,(47272277679480757805454149/1777404652764364800)),(16,(1484147537715409/34560000)),(34,(1484147537715409/34560000)),(35,(87070313526125071/34560000)),(37,(1484147537715409/4320000)),(44,(48767105927123/1440000)),(47,(20702495965789/2880000))]
theorem r67_0_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[0]) Binary6402Cover.boxes_47[0] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared96,⟨w1131,w662,w1132,w1133⟩,by decide +kernel,prepared96_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_0_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[0]) Binary6402Cover.boxes_47[0] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared97,⟨w1131,w662,w1134,w1135⟩,by decide +kernel,prepared97_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1136 : Weights := [(16,(248463008370874077457/10737418240000)),(34,(248463008370874077457/10737418240000)),(35,(118042141222166246028097/96636764160000)),(37,(248463008370874077457/1342177280000)),(44,(891129474087479512267/24159191040000)),(47,(4355535310964010394521852370771849/3689345296304701440000000000))]
def w1137 : Weights := [(16,(248347056834021098929/10737418240000)),(34,(248347056834021098929/10737418240000)),(35,(39344608190175165511499/32212254720000)),(37,(248347056834021098929/1342177280000)),(44,(890890147721776306603/24159191040000)),(47,(10953103335400790723506683827744123/11068035888914104320000000000))]
def w1138 : Weights := [(16,(248463008370874077457/5368709120000)),(34,(248463008370874077457/5368709120000)),(35,(118042141222166246028097/48318382080000)),(37,(248463008370874077457/671088640000)),(44,(891129474087479512267/12079595520000)),(47,(4355489194147806585753852370771849/1844672648152350720000000000))]
def w1139 : Weights := [(16,(248405160938404260001/5368709120000)),(34,(248405160938404260001/5368709120000)),(35,(118037992101272977810897/48318382080000)),(37,(248405160938404260001/671088640000)),(44,(891010075792691775739/12079595520000)),(47,(4004018507625328578975937914759833/1844672648152350720000000000))]
theorem r67_1_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[1]) Binary6402Cover.boxes_47[1] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared98,⟨w1131,w662,w1136,w1137⟩,by decide +kernel,prepared98_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_1_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[1]) Binary6402Cover.boxes_47[1] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared99,⟨w1131,w662,w1138,w1139⟩,by decide +kernel,prepared99_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1140 : Weights := [(16,(558986010215437305047/24159191040000)),(34,(558986010215437305047/24159191040000)),(35,(9837272584593078999781/8053063680000)),(37,(558986010215437305047/3019898880000)),(44,(222615092664781770373/6039797760000)),(47,(5836580040495905056074071185178783/8301026916685578240000000000))]
def w1141 : Weights := [(16,(558725145278685647159/24159191040000)),(34,(558725145278685647159/24159191040000)),(35,(29509737992382196118543/24159191040000)),(37,(558725145278685647159/3019898880000)),(44,(222555339136858600357/6039797760000)),(47,(4262517239900090406778818681666047/8301026916685578240000000000))]
def w1142 : Weights := [(16,(558986010215437305047/12079595520000)),(34,(558986010215437305047/12079595520000)),(35,(9837272584593078999781/4026531840000)),(37,(558986010215437305047/1509949440000)),(44,(222615092664781770373/3019898880000)),(47,(5836476277659446486346071185178783/4150513458342789120000000000))]
def w1143 : Weights := [(16,(558855866474163580871/12079595520000)),(34,(558855866474163580871/12079595520000)),(35,(9836926724991634182581/4026531840000)),(37,(558855866474163580871/1509949440000)),(44,(222585282036434931541/3019898880000)),(47,(5051187060870776366622955450858511/4150513458342789120000000000))]
theorem r67_2_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[2]) Binary6402Cover.boxes_47[2] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared100,⟨w1131,w662,w1140,w1141⟩,by decide +kernel,prepared100_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_2_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[2]) Binary6402Cover.boxes_47[2] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared101,⟨w1131,w662,w1142,w1143⟩,by decide +kernel,prepared101_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1144 : Weights := [(16,(182151851813970062477570230669836641/8053413474234106537574400000)),(19,(16590950536446739829852509185816991/4026706737117053268787200000)),(25,(16590950536446739829852509185816991/4026706737117053268787200000)),(33,(16590950536446739829852509185816991/4026706737117053268787200000)),(34,(115788049668183103158160193926568677/8053413474234106537574400000)),(35,(9789282212580433447261961046649699999/8053413474234106537574400000)),(37,(215217551524548850253672792250087203/1342235579039017756262400000)),(44,(20866688438736282058523840478725/429515385292485682003968)),(47,(2588253926489/720000))]
def w1145 : Weights := [(16,(21838384562235448068174715278355579/966409616908092784508928000)),(19,(10142664052183631274251929419693721/2416024042270231961272320000)),(25,(10142664052183631274251929419693721/2416024042270231961272320000)),(33,(10142664052183631274251929419693721/2416024042270231961272320000)),(34,(68621266602442715243865858713003011/4832048084540463922544640000)),(35,(5873219138549051100814921519408472473/4832048084540463922544640000)),(37,(5147391613117210733229795446248573/32213653896936426150297600)),(44,(188123041559806426895950100917325/3865638467632371138035712)),(47,(515630439313/144000))]
def w1146 : Weights := [(16,(182151846049368037001474230669836641/4026706737117053268787200000)),(19,(16590973594854841734236509185816991/2013353368558526634393600000)),(25,(16590973594854841734236509185816991/2013353368558526634393600000)),(33,(16590973594854841734236509185816991/2013353368558526634393600000)),(34,(115787951669948670064528193926568677/4026706737117053268787200000)),(35,(9789282218345035472738057046649699999/4026706737117053268787200000)),(37,(215217505407732646444904792250087203/671117789519508878131200000)),(44,(20866691513190695645775040478725/214757692646242841001984)),(47,(2588253926489/360000))]
def w1147 : Weights := [(16,(182069372122140473243108423021684209/4026706737117053268787200000)),(19,(16747371397732080269350779756971279/2013353368558526634393600000)),(25,(16747371397732080269350779756971279/2013353368558526634393600000)),(33,(16747371397732080269350779756971279/2013353368558526634393600000)),(34,(115079886531212152165705303993799093/4026706737117053268787200000)),(35,(9788991040165006986998024782873565711/4026706737117053268787200000)),(37,(71615625722211276847297754811320049/223705929839836292710400000)),(44,(62653763032189439707084545205375/644273077938728523005952)),(47,(2583214242191/360000))]
theorem r67_3_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[3]) Binary6402Cover.boxes_47[3] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared102,⟨w1131,w662,w1144,w1145⟩,by decide +kernel,prepared102_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_3_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[3]) Binary6402Cover.boxes_47[3] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared103,⟨w1131,w662,w1146,w1147⟩,by decide +kernel,prepared103_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1148 : Weights := [(0,(2639819425019282909761/12079595520000)),(16,(2234605826951678680213/108716359680000)),(19,(2234605826951678680213/108716359680000)),(32,(2234605826951678680213/108716359680000)),(35,(14480430513512111467073/12079595520000)),(37,(2234605826951678680213/13589544960000)),(44,(598412139987082960021/6794772480000))]
def w1149 : Weights := [(0,(2638572336518626426081/12079595520000)),(16,(2233562991715984731061/108716359680000)),(19,(2233562991715984731061/108716359680000)),(32,(2233562991715984731061/108716359680000)),(35,(1608835465749780978713/1342177280000)),(37,(2233562991715984731061/13589544960000)),(44,(598182501194012289973/6794772480000))]
def w1150 : Weights := [(0,(2639819425019282909761/6039797760000)),(16,(2234605826951678680213/54358179840000)),(19,(2234605826951678680213/54358179840000)),(32,(2234605826951678680213/54358179840000)),(35,(14480430513512111467073/6039797760000)),(37,(2234605826951678680213/6794772480000)),(44,(598412139987082960021/3397386240000))]
def w1151 : Weights := [(0,(2639197261055064968401/6039797760000)),(16,(2234085563551026718309/54358179840000)),(19,(2234085563551026718309/54358179840000)),(32,(2234085563551026718309/54358179840000)),(35,(14479975861287252298961/6039797760000)),(37,(2234085563551026718309/6794772480000)),(44,(23931902990253584941/135895449600))]
theorem r67_4_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[4]) Binary6402Cover.boxes_47[4] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared104,⟨w1131,w662,w1148,w1149⟩,by decide +kernel,prepared104_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_4_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[4]) Binary6402Cover.boxes_47[4] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared105,⟨w1131,w662,w1150,w1151⟩,by decide +kernel,prepared105_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1152 : Weights := [(17,(971535044169134986382594278261186063/54844763276975674994196480000)),(19,(2365357850058633147965146881496898033/54844763276975674994196480000)),(35,(22669310531318928895203825099287403887/18281587758991891664732160000)),(44,(3424168252897983420473630422035575/43875810621580539995357184)),(47,(257598722117/72000))]
def w1153 : Weights := [(17,(194193965668639983495842918567036387/10968952655395134998839296000)),(19,(2365148591810652009556371149153688209/54844763276975674994196480000)),(35,(13601196179848514849852290209511216457/10968952655395134998839296000)),(44,(3421280189571456154408245907061975/43875810621580539995357184)),(47,(142549865359/40000))]
def w1154 : Weights := [(17,(971535035522231948168450278261186063/27422381638487837497098240000)),(19,(2365357919233857453678298881496898033/27422381638487837497098240000)),(35,(22669310614905658264607217099287403887/9140793879495945832366080000)),(44,(3424168128382579670189956822035575/21937905310790269997678592)),(47,(257598722117/36000))]
def w1155 : Weights := [(17,(971253053194019184130599261984737407/27422381638487837497098240000)),(19,(473050704343666344495979497084393037/5484476327697567499419648000)),(35,(22668986218800721442734952413500468703/9140793879495945832366080000)),(44,(3422727293247624313046656246358375/21937905310790269997678592)),(47,(321369195763/45000))]
theorem r67_5_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[5]) Binary6402Cover.boxes_47[5] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared106,⟨w1131,w662,w1152,w1153⟩,by decide +kernel,prepared106_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_5_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[5]) Binary6402Cover.boxes_47[5] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared107,⟨w1131,w662,w1154,w1155⟩,by decide +kernel,prepared107_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1156 : Weights := [(17,(6176536421761168087191094120372442299/369575954993443287953571840000)),(19,(18791838013380443824564135043007650629/369575954993443287953571840000)),(35,(52112643497436374860278331326832448137/41063994999271476439285760000)),(44,(5912131768713830693107355565119425/98553587998251543454285824)),(47,(2048523071617/576000))]
def w1157 : Weights := [(17,(246930204692451004068070882530876371/14783038199737731518142873600)),(19,(18786259269762728587369982035043137637/369575954993443287953571840000)),(35,(18759414021613496991297336764933019929/14783038199737731518142873600)),(44,(5908176372804782292562783060105825/98553587998251543454285824)),(47,(10202317205333/2880000))]
def w1158 : Weights := [(17,(6176536387173555934334518120372442299/184787977496721643976785920000)),(19,(18791838290081341047416743043007650629/184787977496721643976785920000)),(35,(52112643608885347352816187326832448137/20531997499635738219642880000)),(44,(5912131602693292359395790765119425/49276793999125771727142912)),(47,(2048523071617/288000))]
def w1159 : Weights := [(17,(6174899366718891558895323967369603051/184787977496721643976785920000)),(19,(3757811018572840396939847896185369809/36957595499344328795357184000)),(35,(156333201163432312306095764732650612939/61595992498907214658928640000)),(44,(5910158282598103021769375649862225/49276793999125771727142912)),(47,(10222510883981/1440000))]
theorem r67_6_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[6]) Binary6402Cover.boxes_47[6] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared108,⟨w1131,w662,w1156,w1157⟩,by decide +kernel,prepared108_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_6_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[6]) Binary6402Cover.boxes_47[6] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared109,⟨w1131,w662,w1158,w1159⟩,by decide +kernel,prepared109_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1160 : Weights := [(8,(2518199489849340776314767814910593/35210242654454068867710000)),(17,(82558621012694547148506861643819/6608373987932728467840000)),(19,(82558621012694547148506861643819/6608373987932728467840000)),(35,(1487173504720602232566978964578327773/1126727764942530203766720000)),(44,(25018190820524842859024844908975/450691105977012081506688)),(47,(631730142461/180000))]
def w1161 : Weights := [(8,(6450538616580582988403186257444352/90226246802038551473506875)),(17,(165029381441763926088918109466111/13216747975865456935680000)),(19,(165029381441763926088918109466111/13216747975865456935680000)),(35,(48775017551908229693541821941070911073/36956670690114990683548416000)),(44,(8202123520803181403229072196840775/147826682760459962734193664)),(47,(1258439633/360))]
def w1162 : Weights := [(8,(98623216958567752726623973158688699/689490124815578184394560000)),(17,(78861965714343819712714581650867/3156238322594735984640000)),(19,(78861965714343819712714581650867/3156238322594735984640000)),(35,(116487859109587468938755457069710348341/44127367988197003801251840000)),(44,(3919267563432988293315300973692575/35301894390557603041001472)),(47,(280768952079/40000))]
def w1163 : Weights := [(8,(32227103599531151564516503455367573/225345552988506040753344000)),(17,(5282349045353333180039568023445161/211467967613847310970880000)),(19,(5282349045353333180039568023445161/211467967613847310970880000)),(35,(190349888899542150205940779419430022039/72110576956321933041070080000)),(44,(6403160335849938829946922755841925/57688461565057546432856064)),(47,(840637010191/120000))]
theorem r67_7_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[7]) Binary6402Cover.boxes_47[7] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared110,⟨w661,w662,w1160,w1161⟩,by decide +kernel,prepared110_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_7_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[7]) Binary6402Cover.boxes_47[7] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared111,⟨w661,w662,w1162,w1163⟩,by decide +kernel,prepared111_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1164 : Weights := [(0,(34169420089107730278111443/701311810592000000)),(1,(34169420089107730278111443/1402623621184000000)),(4,(102508260267323190834334329/2805247242368000000)),(9,(34169420089107730278111443/2805247242368000000)),(16,(164962083478731/8000000)),(34,(164962083478731/8000000)),(35,(24113467257674129/16000000)),(37,(164962083478731/1000000)),(44,(131666610021917/8000000)),(47,(3007953603963/800000))]
def w1165 : Weights := [(0,(751174502434196382912056943/15428859833024000000)),(1,(751174502434196382912056943/30857719666048000000)),(4,(2253523507302589148736170829/61715439332096000000)),(9,(751174502434196382912056943/61715439332096000000)),(16,(329762257493291/16000000)),(34,(329762257493291/16000000)),(35,(4822359897743819/3200000)),(37,(329762257493291/2000000)),(44,(26332519148501/1600000)),(47,(1198397511/320))]
def w1166 : Weights := [(0,(34169419556011691878111443/350655905296000000)),(1,(34169419556011691878111443/701311810592000000)),(4,(102508258668035075634334329/1402623621184000000)),(9,(34169419556011691878111443/1402623621184000000)),(16,(164962083478731/4000000)),(34,(164962083478731/4000000)),(35,(24113467257674129/8000000)),(37,(164962083478731/500000)),(44,(131666610021917/4000000)),(47,(3007953603963/400000))]
def w1167 : Weights := [(0,(300580588898028383732568321/3085771966604800000)),(1,(300580588898028383732568321/6171543933209600000)),(4,(901741766694085151197704963/12343087866419200000)),(9,(300580588898028383732568321/12343087866419200000)),(16,(131937356571153/3200000)),(34,(131937356571153/3200000)),(35,(1507039701193421/500000)),(37,(131937356571153/400000)),(44,(131664607325243/4000000)),(47,(6003973855899/800000))]
theorem r67_8_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[8]) Binary6402Cover.boxes_47[8] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared112,⟨w1131,w667,w1164,w1165⟩,by decide +kernel,prepared112_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_8_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[8]) Binary6402Cover.boxes_47[8] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared113,⟨w1131,w667,w1166,w1167⟩,by decide +kernel,prepared113_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1168 : Weights := [(0,(30959686411954159/635500000)),(1,(660842458715097/16000000)),(4,(92879059235862477/2542000000)),(9,(30959686411954159/2542000000)),(16,(164962083478731/8000000)),(34,(164962083478731/8000000)),(35,(24113467257674129/16000000)),(37,(164962083478731/1000000)),(44,(131666610021917/8000000)),(47,(106073123240929935338923151/41648128000000000000))]
def w1169 : Weights := [(0,(2042336539509217967/41943000000)),(1,(6605076932247/160000)),(4,(2042336539509217967/55924000000)),(9,(2042336539509217967/167772000000)),(16,(329762257493291/16000000)),(34,(329762257493291/16000000)),(35,(4822359897743819/3200000)),(37,(329762257493291/2000000)),(44,(26332519148501/1600000)),(47,(1060661507990787601136502421/1099510579200000000000))]
def w1170 : Weights := [(0,(30959686411954159/317750000)),(1,(660842458715097/8000000)),(4,(92879059235862477/1271000000)),(9,(30959686411954159/1271000000)),(16,(164962083478731/4000000)),(34,(164962083478731/4000000)),(35,(24113467257674129/8000000)),(37,(164962083478731/500000)),(44,(131666610021917/4000000)),(47,(106068958428129935338923151/20824064000000000000))]
def w1171 : Weights := [(0,(272378537495309087/2796200000)),(1,(1321350892981281/16000000)),(4,(817135612485927261/11184800000)),(9,(272378537495309087/11184800000)),(16,(131937356571153/3200000)),(34,(131937356571153/3200000)),(35,(1507039701193421/500000)),(37,(131937356571153/400000)),(44,(131664607325243/4000000)),(47,(6441038357482220757588235827/1832517632000000000000))]
theorem r67_9_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[9]) Binary6402Cover.boxes_47[9] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared114,⟨w1131,w667,w1168,w1169⟩,by decide +kernel,prepared114_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_9_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[9]) Binary6402Cover.boxes_47[9] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared115,⟨w1131,w667,w1170,w1171⟩,by decide +kernel,prepared115_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1172 : Weights := [(16,(742954437974953618029/33554432000000)),(34,(742954437974953618029/33554432000000)),(35,(49395379924354914775093/33554432000000)),(37,(742954437974953618029/4194304000000)),(44,(291222381445676449607/8388608000000)),(47,(3007953603963/800000))]
def w1173 : Weights := [(16,(1485179669865579981069/67108864000000)),(34,(1485179669865579981069/67108864000000)),(35,(19756983443169269000593/13421772800000)),(37,(1485179669865579981069/8388608000000)),(44,(23291440744956181823/671088640000)),(47,(1198397511/320))]
def w1174 : Weights := [(16,(742954437974953618029/16777216000000)),(34,(742954437974953618029/16777216000000)),(35,(49395379924354914775093/16777216000000)),(37,(742954437974953618029/2097152000000)),(44,(291222381445676449607/4194304000000)),(47,(3007953603963/400000))]
def w1175 : Weights := [(16,(594218031999216680727/13421772800000)),(34,(594218031999216680727/13421772800000)),(35,(197575689997888467822763/67108864000000)),(37,(594218031999216680727/1677721600000)),(44,(1164731132913746539097/16777216000000)),(47,(6003973855899/800000))]
theorem r67_10_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[10]) Binary6402Cover.boxes_47[10] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared116,⟨w1131,w667,w1172,w1173⟩,by decide +kernel,prepared116_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_10_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[10]) Binary6402Cover.boxes_47[10] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared117,⟨w1131,w667,w1174,w1175⟩,by decide +kernel,prepared117_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1176 : Weights := [(16,(371447048753650884267/16777216000000)),(34,(371447048753650884267/16777216000000)),(35,(24698383877555453656739/16777216000000)),(37,(371447048753650884267/2097152000000)),(44,(145515293917093370881/4194304000000)),(47,(3006926289057/800000))]
def w1177 : Weights := [(16,(742529524077072530187/33554432000000)),(34,(742529524077072530187/33554432000000)),(35,(1975753830304186963579/1342177280000)),(37,(742529524077072530187/4194304000000)),(44,(58190260907253146477/1677721600000)),(47,(2994967530531/800000))]
def w1178 : Weights := [(16,(371447048753650884267/8388608000000)),(34,(371447048753650884267/8388608000000)),(35,(24698383877555453656739/8388608000000)),(37,(371447048753650884267/1048576000000)),(44,(145515293917093370881/2097152000000)),(47,(3006926289057/400000))]
def w1179 : Weights := [(16,(297084885721824601521/6710886400000)),(34,(297084885721824601521/6710886400000)),(35,(98790619980889363878269/33554432000000)),(37,(297084885721824601521/838860800000)),(44,(581982067873048868191/8388608000000)),(47,(300096014583/40000))]
theorem r67_11_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[11]) Binary6402Cover.boxes_47[11] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared118,⟨w1131,w667,w1176,w1177⟩,by decide +kernel,prepared118_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_11_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[11]) Binary6402Cover.boxes_47[11] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared119,⟨w1131,w667,w1178,w1179⟩,by decide +kernel,prepared119_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1180 : Weights := [(16,(4143110898860108363246700363133981/190658462931678658560000000)),(19,(309503672822501776798082573474531/95329231465839329280000000)),(25,(309503672822501776798082573474531/95329231465839329280000000)),(33,(309503672822501776798082573474531/95329231465839329280000000)),(34,(2905096207570101256054370069235857/190658462931678658560000000)),(35,(279253403503578796897679692818009059/190658462931678658560000000)),(37,(5008308410442641522998796195054423/31776410488613109760000000)),(44,(56928305649593734791602366603/1220214162762743414784)),(47,(600974331849/160000))]
def w1181 : Weights := [(16,(1655595701840884568062315518094169/76263385172671463424000000)),(19,(5083287619679581426391096913343/1525267703453429268480000)),(25,(5083287619679581426391096913343/1525267703453429268480000)),(33,(5083287619679581426391096913343/1525267703453429268480000)),(34,(1147266939872926425423205826759869/76263385172671463424000000)),(35,(22339176922820819371034289159773627/15252677034534292684800000)),(37,(1995657284967863531316791652736267/12710564195445243904000000)),(44,(114084941218393520193295311083/2440428325525486829568)),(47,(2992915036593/800000))]
def w1182 : Weights := [(16,(4143110762387522532846700363133981/95329231465839329280000000)),(19,(309504218712845098398082573474531/47664615732919664640000000)),(25,(309504218712845098398082573474531/47664615732919664640000000)),(33,(309504218712845098398082573474531/47664615732919664640000000)),(34,(2905093887536142139254370069235857/95329231465839329280000000)),(35,(279253403640051382728079692818009059/95329231465839329280000000)),(37,(5008307318661954879798796195054423/15888205244306554880000000)),(44,(56928314383839227937202366603/610107081381371707392)),(47,(600974331849/80000))]
def w1183 : Weights := [(16,(338045265479405898722994738272819/7781978078844026880000000)),(19,(25599676947288759450892205459149/3890989039422013440000000)),(25,(25599676947288759450892205459149/3890989039422013440000000)),(33,(25599676947288759450892205459149/3890989039422013440000000)),(34,(235646557690250860919425916436223/7781978078844026880000000)),(35,(22795638596755640602813295588173261/7781978078844026880000000)),(37,(408060892393726599212505975265177/1296996346474004480000000)),(44,(4651858816741226847747332005/49804659704601772032)),(47,(2998906581591/400000))]
theorem r67_12_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[12]) Binary6402Cover.boxes_47[12] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared120,⟨w1131,w667,w1180,w1181⟩,by decide +kernel,prepared120_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_12_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[12]) Binary6402Cover.boxes_47[12] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared121,⟨w1131,w667,w1182,w1183⟩,by decide +kernel,prepared121_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1184 : Weights := [(0,(886750001696697433181/4194304000000)),(16,(82503561421461148441/4194304000000)),(19,(82503561421461148441/4194304000000)),(32,(82503561421461148441/4194304000000)),(35,(6082820341342904990813/4194304000000)),(37,(82503561421461148441/524288000000)),(44,(21949925860869788441/262144000000))]
def w1185 : Weights := [(0,(70904857462638394501/335544320000)),(16,(494778438023642597803/25165824000000)),(19,(494778438023642597803/25165824000000)),(32,(494778438023642597803/25165824000000)),(35,(12165000260631552190717/8388608000000)),(37,(494778438023642597803/3145728000000)),(44,(26329366319247639023/314572800000))]
def w1186 : Weights := [(0,(886750001696697433181/2097152000000)),(16,(82503561421461148441/2097152000000)),(19,(82503561421461148441/2097152000000)),(32,(82503561421461148441/2097152000000)),(35,(6082820341342904990813/2097152000000)),(37,(82503561421461148441/262144000000)),(44,(21949925860869788441/131072000000))]
def w1187 : Weights := [(0,(3546123384766941746051/8388608000000)),(16,(65986689620447313883/1677721600000)),(19,(65986689620447313883/1677721600000)),(32,(65986689620447313883/1677721600000)),(35,(24330642360964410889091/8388608000000)),(37,(65986689620447313883/209715200000)),(44,(87782167823690940231/524288000000))]
theorem r67_13_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[13]) Binary6402Cover.boxes_47[13] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared122,⟨w1131,w667,w1184,w1185⟩,by decide +kernel,prepared122_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_13_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[13]) Binary6402Cover.boxes_47[13] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared123,⟨w1131,w667,w1186,w1187⟩,by decide +kernel,prepared123_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1188 : Weights := [(17,(11783778547822413169877805327886427/692484384810298926694400000)),(19,(141214818739929337104143534146301497/3462421924051494633472000000)),(35,(1030329685659043075637034887384985009/692484384810298926694400000)),(44,(8342751667384091703710011913927/110797501569647828271104)),(47,(2993571195279/800000))]
def w1189 : Weights := [(17,(1295409110700885868086110099772714541/76173282329132881936384000000)),(19,(3106564713886711625970450814377654739/76173282329132881936384000000)),(35,(113333985875474367371046716113636181223/76173282329132881936384000000)),(44,(183370748740601534836275902709037/2437545034532252221964288)),(47,(1490813159967/400000))]
def w1190 : Weights := [(17,(11783778438644344505557805327886427/346242192405149463347200000)),(19,(141214823107052083676943534146301497/1731210962025747316736000000)),(35,(1030329688825207066902314887384985009/346242192405149463347200000)),(44,(8342751352951253950468411913927/55398750784823914135552)),(47,(2993571195279/400000))]
def w1191 : Weights := [(17,(2591626512287078434375673109716911699/76173282329132881936384000000)),(19,(6213291275370891557851794081781879213/76173282329132881936384000000)),(35,(226670257040561753489347183325317597337/76173282329132881936384000000)),(44,(366911647432925005469998126430035/2437545034532252221964288)),(47,(5975223956553/800000))]
theorem r67_14_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[14]) Binary6402Cover.boxes_47[14] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared124,⟨w1131,w667,w1188,w1189⟩,by decide +kernel,prepared124_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_14_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[14]) Binary6402Cover.boxes_47[14] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared125,⟨w1131,w667,w1190,w1191⟩,by decide +kernel,prepared125_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1192 : Weights := [(17,(1208445213224329932604137902262879/75263920453210184089600000)),(19,(18153411155051777057646383407348773/376319602266050920448000000)),(35,(114079836657411260062218593904530237/75263920453210184089600000)),(44,(698317776618657056503082122459/12042227272513629454336)),(47,(595837757319/160000))]
def w1193 : Weights := [(17,(132853935431860158072154310011937929/8279031249853120249856000000)),(19,(399257480779423033659129093069646711/8279031249853120249856000000)),(35,(12548168263595207065187924071001529467/8279031249853120249856000000)),(44,(15351807131414019797726498695049/264928999995299847995392)),(47,(92726839449/25000))]
def w1194 : Weights := [(17,(1208445206180583567164137902262879/37631960226605092044800000)),(19,(18153411436801631675246383407348773/188159801133025460224000000)),(35,(114079836861679904659978593904530237/37631960226605092044800000)),(44,(698317756332667524035882122459/6021113636256814727168)),(47,(595837757319/80000))]
def w1195 : Weights := [(17,(265783073442109408279550045634373111/8279031249853120249856000000)),(19,(798632798830238003405809497797544457/8279031249853120249856000000)),(35,(25096951699496409755905868064049378053/8279031249853120249856000000)),(44,(30714822081395437959653866889975/264928999995299847995392)),(47,(5946474057207/800000))]
theorem r67_15_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[15]) Binary6402Cover.boxes_47[15] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared126,⟨w1131,w667,w1192,w1193⟩,by decide +kernel,prepared126_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_15_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[15]) Binary6402Cover.boxes_47[15] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared127,⟨w1131,w667,w1194,w1195⟩,by decide +kernel,prepared127_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1196 : Weights := [(1,(14335483904/28670984375)),(2,(43006451712/28670984375)),(3,(14335483904/5734196875)),(6,(20017529343/26690080000)),(8,(57341935616/28670984375)),(10,(14335483904/28670984375)),(35,(14335483904/28670984375))]
def w1197 : Weights := [(8,(17394380197948781051581675069921684013/256643546459131879746864000000)),(17,(2359465766620411131536772538635257/195803673716525287936000000)),(19,(2359465766620411131536772538635257/195803673716525287936000000)),(35,(12845536028029806199780633428724725007037/8212593486692220151899648000000)),(44,(14091842715889236961759740875025071/262802991574151044860788736)),(47,(11797586625897/3200000))]
def w1198 : Weights := [(8,(3477582947820627787315808923433779453/51328709291826375949372800000)),(17,(471626464325249519699281749238721/39160734743305057587200000)),(19,(471626464325249519699281749238721/39160734743305057587200000)),(35,(12844597371374447259370037151175953193241/8212593486692220151899648000000)),(44,(14084788012479962573915724845263235/262802991574151044860788736)),(47,(11749990809681/3200000))]
def w1199 : Weights := [(8,(17394380414121357006935275069921684013/128321773229565939873432000000)),(17,(2359465748295234811536772538635257/97901836858262643968000000)),(19,(2359465748295234811536772538635257/97901836858262643968000000)),(35,(12845536043402057010512358228724725007037/4106296743346110075949824000000)),(44,(14091842494528941395540067275025071/131401495787075522430394368)),(47,(11797586625897/1600000))]
def w1200 : Weights := [(8,(1581014076428432144934203888825871397/11665615748142358170312000000)),(17,(2358800501664222954848400674282103/97901836858262643968000000)),(19,(2358800501664222954848400674282103/97901836858262643968000000)),(35,(233546686436109180794040134578612067189/74659940788111092289996800000)),(44,(1280756631910768035473135841180259/11945590526097774766399488)),(47,(2354768279433/320000))]
theorem r67_16_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[16]) Binary6402Cover.boxes_47[16] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared128,⟨w1196,w667,w1197,w1198⟩,by decide +kernel,prepared128_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_16_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[16]) Binary6402Cover.boxes_47[16] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared129,⟨w1196,w667,w1199,w1200⟩,by decide +kernel,prepared129_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1201 : Weights := [(0,(165424909824482521067002873/4628657949907200000)),(1,(165424909824482521067002873/9257315899814400000)),(4,(165424909824482521067002873/6171543933209600000)),(9,(165424909824482521067002873/18514631799628800000)),(16,(1631587859972317/108000000)),(34,(1631587859972317/108000000)),(35,(119167032650016277/108000000)),(37,(1631587859972317/13500000)),(44,(88714139249989/7200000))]
def w1202 : Weights := [(0,(13764586855559045944364033/385721495825600000)),(1,(13764586855559045944364033/771442991651200000)),(4,(41293760566677137833092099/1542885983302400000)),(9,(13764586855559045944364033/1542885983302400000)),(16,(407486917066021/27000000)),(34,(407486917066021/27000000)),(35,(119150236747588453/108000000)),(37,(407486917066021/3375000)),(44,(443536878187121/36000000))]
def w1203 : Weights := [(0,(1985098874683126392188228509/27771947699443200000)),(1,(1985098874683126392188228509/55543895398886400000)),(4,(1985098874683126392188228509/37029263599257600000)),(9,(1985098874683126392188228509/111087790797772800000)),(16,(6526351436635907/216000000)),(34,(6526351436635907/216000000)),(35,(476668130362446887/216000000)),(37,(6526351436635907/27000000)),(44,(24642816446047/1000000))]
def w1204 : Weights := [(0,(1983602987998013606029249111/27771947699443200000)),(1,(1983602987998013606029249111/55543895398886400000)),(4,(1983602987998013606029249111/37029263599257600000)),(9,(1983602987998013606029249111/111087790797772800000)),(16,(6523078314721193/216000000)),(34,(6523078314721193/216000000)),(35,(95326922583374299/43200000)),(37,(6523078314721193/27000000)),(44,(24641879134861/1000000))]
theorem r67_17_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[17]) Binary6402Cover.boxes_47[17] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared130,⟨w1131,w667,w1201,w1202⟩,by decide +kernel,prepared130_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_17_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[17]) Binary6402Cover.boxes_47[17] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared131,⟨w1131,w667,w1203,w1204⟩,by decide +kernel,prepared131_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1205 : Weights := [(0,(91971138940622412341/2573775000000)),(1,(3266291777788511/108000000)),(4,(91971138940622412341/3431700000000)),(9,(91971138940622412341/10295100000000)),(16,(1631587859972317/108000000)),(34,(1631587859972317/108000000)),(35,(119167032650016277/108000000)),(37,(1631587859972317/13500000)),(44,(88714139249989/7200000))]
def w1206 : Weights := [(0,(22969670702625091133/643443750000)),(1,(407867183708017/13500000)),(4,(22969670702625091133/857925000000)),(9,(22969670702625091133/2573775000000)),(16,(407486917066021/27000000)),(34,(407486917066021/27000000)),(35,(119150236747588453/108000000)),(37,(407486917066021/3375000)),(44,(443536878187121/36000000))]
def w1207 : Weights := [(0,(367884555579100618411/5147550000000)),(1,(1633145888080079/27000000)),(4,(367884555579100618411/6863400000000)),(9,(367884555579100618411/20590200000000)),(16,(6526351436635907/216000000)),(34,(6526351436635907/216000000)),(35,(476668130362446887/216000000)),(37,(6526351436635907/27000000)),(44,(24642816446047/1000000))]
def w1208 : Weights := [(0,(367700052643173609889/5147550000000)),(1,(6529236669338441/108000000)),(4,(367700052643173609889/6863400000000)),(9,(367700052643173609889/20590200000000)),(16,(6523078314721193/216000000)),(34,(6523078314721193/216000000)),(35,(95326922583374299/43200000)),(37,(6523078314721193/27000000)),(44,(24641879134861/1000000))]
theorem r67_18_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[18]) Binary6402Cover.boxes_47[18] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared132,⟨w1131,w667,w1205,w1206⟩,by decide +kernel,prepared132_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_18_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[18]) Binary6402Cover.boxes_47[18] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared133,⟨w1131,w667,w1207,w1208⟩,by decide +kernel,prepared133_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1209 : Weights := [(16,(816545747707100248019/50331648000000)),(34,(816545747707100248019/50331648000000)),(35,(162731809382563562746913/150994944000000)),(37,(816545747707100248019/6291456000000)),(44,(970629638249499293291/37748736000000))]
def w1210 : Weights := [(16,(203931224017676065547/12582912000000)),(34,(203931224017676065547/12582912000000)),(35,(40678055806242335815177/37748736000000)),(37,(203931224017676065547/1572864000000)),(44,(48504298767775009351/1887436800000))]
def w1211 : Weights := [(16,(3266182989200221379149/100663296000000)),(34,(3266182989200221379149/100663296000000)),(35,(650927237205768140581183/301989888000000)),(37,(3266182989200221379149/12582912000000)),(44,(258834570070843835131/5033164800000))]
def w1212 : Weights := [(16,(3264544920024325460551/100663296000000)),(34,(3264544920024325460551/100663296000000)),(35,(650888151602954219459293/301989888000000)),(37,(3264544920024325460551/12582912000000)),(44,(1293811210731315508949/25165824000000))]
theorem r67_19_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[19]) Binary6402Cover.boxes_47[19] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared134,⟨w1131,w667,w1209,w1210⟩,by decide +kernel,prepared134_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_19_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[19]) Binary6402Cover.boxes_47[19] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared135,⟨w1131,w667,w1211,w1212⟩,by decide +kernel,prepared135_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1213 : Weights := [(16,(4898867802779984171749/301989888000000)),(34,(4898867802779984171749/301989888000000)),(35,(325472972484767323770221/301989888000000)),(37,(4898867802779984171749/37748736000000)),(44,(1939942465822921898159/75497472000000))]
def w1214 : Weights := [(16,(1223485775447408445037/75497472000000)),(34,(1223485775447408445037/75497472000000)),(35,(9039827521292619382221/8388608000000)),(37,(1223485775447408445037/9437184000000)),(44,(484714091629750063943/18874368000000))]
def w1215 : Weights := [(16,(19595471201351669929979/603979776000000)),(34,(19595471201351669929979/603979776000000)),(35,(1301891889290078423095411/603979776000000)),(37,(19595471201351669929979/75497472000000)),(44,(7759769859423633999857/150994944000000))]
def w1216 : Weights := [(16,(19585643602142370808721/603979776000000)),(34,(19585643602142370808721/603979776000000)),(35,(1301813699319990823874041/603979776000000)),(37,(19585643602142370808721/75497472000000)),(44,(7757602469224441170611/150994944000000))]
theorem r67_20_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[20]) Binary6402Cover.boxes_47[20] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared136,⟨w1131,w667,w1213,w1214⟩,by decide +kernel,prepared136_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_20_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[20]) Binary6402Cover.boxes_47[20] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared137,⟨w1131,w667,w1215,w1216⟩,by decide +kernel,prepared137_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1217 : Weights := [(16,(2406178307217289585449791139939446609/151001502641889497579520000000)),(19,(171821148279781627655985671847746479/75500751320944748789760000000)),(25,(171821148279781627655985671847746479/75500751320944748789760000000)),(33,(171821148279781627655985671847746479/75500751320944748789760000000)),(34,(1718893714098163074825848452548460693/151001502641889497579520000000)),(35,(161923064725771004273694284111105396911/151001502641889497579520000000)),(37,(2921869162490083401173078733506351347/25166917106981582929920000000)),(44,(33134924584227246750651656865271/966409616908092784508928))]
def w1218 : Weights := [(16,(600313146643554923043679425900401849/37750375660472374394880000000)),(19,(45418959108551569977379738593340999/18875187830236187197440000000)),(25,(45418959108551569977379738593340999/18875187830236187197440000000)),(33,(45418959108551569977379738593340999/18875187830236187197440000000)),(34,(418637310209348643134160471527037853/37750375660472374394880000000)),(35,(40476725916348223607501588480070429511/37750375660472374394880000000)),(37,(724719263677153947429273003544967467/6291729276745395732480000000)),(44,(8318119870010335692568987699663/241602404227023196127232))]
def w1219 : Weights := [(16,(9624712791727227342889547674449596431/302003005283778995159040000000)),(19,(687286322152712223132247665353344241/151001502641889497579520000000)),(25,(687286322152712223132247665353344241/151001502641889497579520000000)),(33,(687286322152712223132247665353344241/151001502641889497579520000000)),(34,(6875567503116378450360557013036219467/302003005283778995159040000000)),(35,(647692259012555245997359086709769252849/302003005283778995159040000000)),(37,(11687473185381782751965650790343888173/50333834213963165859840000000)),(44,(132539725940855375113828096736681/1932819233816185569017856))]
def w1220 : Weights := [(16,(9614883157726723726315162056611052877/302003005283778995159040000000)),(19,(706952069515664794259110430592623027/151001502641889497579520000000)),(25,(706952069515664794259110430592623027/151001502641889497579520000000)),(33,(706952069515664794259110430592623027/151001502641889497579520000000)),(34,(6787074879664064549278720334240560769/302003005283778995159040000000)),(35,(647660008440489134156551850258131075763/302003005283778995159040000000)),(37,(11641590761109523644655032024493698791/50333834213963165859840000000)),(44,(132814226745673100762286981033179/1932819233816185569017856))]
theorem r67_21_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[21]) Binary6402Cover.boxes_47[21] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared138,⟨w1131,w667,w1217,w1218⟩,by decide +kernel,prepared138_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_21_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[21]) Binary6402Cover.boxes_47[21] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared139,⟨w1131,w667,w1219,w1220⟩,by decide +kernel,prepared139_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1221 : Weights := [(16,(66058938681887748358966877729719506469/4263241415577050373370675200000)),(19,(40863258696968268743026392303439089973/7105402359295083955617792000000)),(32,(1528219900733489927928922137041441761/273284706126733998292992000000)),(33,(103852458659266967782877605869140131213/10658103538942625933426688000000)),(35,(40773328648010421762636800648690202723/38201087953199376105472000000)),(37,(66058938681887748358966877729719506469/532905176947131296671334400000)),(44,(259967087561743835353200203986871/5830073730703658630250496))]
def w1222 : Weights := [(16,(82491578417403051127924986964753590881/5329051769471312966713344000000)),(19,(10203107191350928621346274786098789693/1776350589823770988904448000000)),(32,(1143946180286813988726309064705119067/204963529595050498719744000000)),(33,(25941128421675132631943081303228610901/2664525884735656483356672000000)),(35,(91730556644923831010355052629451591411/85952447894698596237312000000)),(37,(82491578417403051127924986964753590881/666131471183914120839168000000)),(44,(584489154216672378510565926182407/13117665894083231918063616))]
def w1223 : Weights := [(16,(101629136432897577149355262627697745283/3279416473520807979515904000000)),(19,(4191103409667082637798231166582172381/364379608168978664390656000000)),(32,(3667727608611614989798636586951394329/327941647352080797951590400000)),(33,(31954602872946916704585591064229096927/1639708236760403989757952000000)),(35,(112910756241314698426928954562153158137/52893814089045289992192000000)),(37,(101629136432897577149355262627697745283/409927059190100997439488000000)),(44,(9358815154474830262413489612952369/104941327152665855344508928))]
def w1224 : Weights := [(16,(1320523467959813221567527216878810640661/42632414155770503733706752000000)),(19,(54450532716518452698856344193143888267/4736934906196722637078528000000)),(32,(732837094900454949991895602299904111/65588329470416159590318080000)),(33,(415234336755573573638910059570257823129/21316207077885251866853376000000)),(35,(1467764535677130432404944450743861512527/687619583157588769898496000000)),(37,(1320523467959813221567527216878810640661/5329051769471312966713344000000)),(44,(9355328547221065987418272954991731/104941327152665855344508928))]
theorem r67_22_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[22]) Binary6402Cover.boxes_47[22] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared140,⟨w1131,w667,w1221,w1222⟩,by decide +kernel,prepared140_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_22_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[22]) Binary6402Cover.boxes_47[22] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared141,⟨w1131,w667,w1223,w1224⟩,by decide +kernel,prepared141_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1225 : Weights := [(17,(259209669739806166551372704448831943/20774531544308967800832000000)),(19,(1857654477335890336283668690518033067/62323594632926903402496000000)),(35,(2714878314314928400815356198454902839/2492943785317076136099840000)),(44,(110907738402609363942674893253717/1994355028253660908879872))]
def w1226 : Weights := [(17,(194159168890642356330484458807791197/15580898658231725850624000000)),(19,(464367964680403502173055756086843811/15580898658231725850624000000)),(35,(1885257596670996773360713197383304063/1731210962025747316736000000)),(44,(27674434756141205793364360195421/498588757063415227219968))]
def w1227 : Weights := [(17,(1036838665341027412021404376600272857/41549063088617935601664000000)),(19,(7430618220071519202886490796529055861/124647189265853806804992000000)),(35,(271487832435972962467324899606402231617/124647189265853806804992000000)),(44,(147876976916727590495186456842969/1329570018835773939253248))]
def w1228 : Weights := [(17,(1036178573998729355935471507593837931/41549063088617935601664000000)),(19,(7430253791337108335540196899345108927/124647189265853806804992000000)),(35,(271482475564889023229411221211715739811/124647189265853806804992000000)),(44,(147737287236368133934810486797931/1329570018835773939253248))]
theorem r67_23_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[23]) Binary6402Cover.boxes_47[23] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared142,⟨w1131,w667,w1225,w1226⟩,by decide +kernel,prepared142_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_23_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[23]) Binary6402Cover.boxes_47[23] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared143,⟨w1131,w667,w1227,w1228⟩,by decide +kernel,prepared143_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1229 : Weights := [(17,(6799670497729060153465494034686919307/577462429677255137427456000000)),(19,(20356575708062828106278035832380288373/577462429677255137427456000000)),(35,(213543432343225009140146985829969930091/192487476559085045809152000000)),(44,(264599401040872389824269520008153/6159599249890721465892864))]
def w1230 : Weights := [(17,(1697951586651679949362398336614366339/144365607419313784356864000000)),(19,(1017217038879240780852860532225070873/28873121483862756871372800000)),(35,(160141711039002562821822474194815870249/144365607419313784356864000000)),(44,(66051561205987652060534773519489/1539899812472680366473216))]
def w1231 : Weights := [(17,(27198681761185706319185922201671224469/1154924859354510274854912000000)),(19,(81426304521037385290641448156191916907/1154924859354510274854912000000)),(35,(512504238622055729306912522724724032467/230984971870902054970982400000)),(44,(3175192686392559423455355025232789/36957595499344328795357184))]
def w1232 : Weights := [(17,(27182988275326736023782857518906746911/1154924859354510274854912000000)),(19,(81401888826901406853380631538875254753/1154924859354510274854912000000)),(35,(2562394568283253088849923584889480377469/1154924859354510274854912000000)),(44,(3172838970867014413408046255054111/36957595499344328795357184))]
theorem r67_24_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[24]) Binary6402Cover.boxes_47[24] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared144,⟨w1131,w667,w1229,w1230⟩,by decide +kernel,prepared144_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_24_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[24]) Binary6402Cover.boxes_47[24] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared145,⟨w1131,w667,w1231,w1232⟩,by decide +kernel,prepared145_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1233 : Weights := [(8,(28548013444973638229235365570816813057/577447979533046729430444000000)),(17,(5849844697756946089902516673964329/660837398793272846784000000)),(19,(5849844697756946089902516673964329/660837398793272846784000000)),(35,(10576214521819378633698960984100905653951/9239167672528747670887104000000)),(44,(11753442368343112922775613542399781/295653365520919925468387328))]
def w1234 : Weights := [(8,(7131559587393695046201248671206780137/144361994883261682357611000000)),(17,(1460770910398936289222175142648027/165209349698318211696000000)),(19,(1460770910398936289222175142648027/165209349698318211696000000)),(35,(528732004571043902517401395420858565581/461958383626437383544355200000)),(44,(2935362383142741055250081793767053/73913341380229981367096832))]
def w1235 : Weights := [(8,(114192055668519713964367608457725184351/1154895959066093458860888000000)),(17,(23399378531973877637657101882004459/1321674797586545693568000000)),(19,(23399378531973877637657101882004459/1321674797586545693568000000)),(35,(42304858135363616932998864977552819440717/18478335345057495341774208000000)),(44,(47013768453817479259032803397194951/591306731041839850936774656))]
def w1236 : Weights := [(8,(114148601881022048160152933629347303229/1154895959066093458860888000000)),(17,(23385886352384895587602967477599241/1321674797586545693568000000)),(19,(23385886352384895587602967477599241/1321674797586545693568000000)),(35,(42301716244928092249233804285291864245119/18478335345057495341774208000000)),(44,(46989835877284901384875812450544349/591306731041839850936774656))]
theorem r67_25_1 : Receipt 21 (source67 Binary6402Cover.boxes_47[25]) Binary6402Cover.boxes_47[25] 1 2100000000000000000 (3/100) := Or.inr ⟨prepared146,⟨w1196,w667,w1233,w1234⟩,by decide +kernel,prepared146_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r67_25_2 : Receipt 21 (source67 Binary6402Cover.boxes_47[25]) Binary6402Cover.boxes_47[25] 2 4200000000000000000 (3/100) := Or.inr ⟨prepared147,⟨w1196,w667,w1235,w1236⟩,by decide +kernel,prepared147_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank67_1 (i : Fin Binary6402Cover.boxes_47.size) : Receipt 21 (source67 Binary6402Cover.boxes_47[i]) Binary6402Cover.boxes_47[i] 1 2100000000000000000 (3/100) := by
  change Fin 26 at i
  fin_cases i
  · exact r67_0_1
  · exact r67_1_1
  · exact r67_2_1
  · exact r67_3_1
  · exact r67_4_1
  · exact r67_5_1
  · exact r67_6_1
  · exact r67_7_1
  · exact r67_8_1
  · exact r67_9_1
  · exact r67_10_1
  · exact r67_11_1
  · exact r67_12_1
  · exact r67_13_1
  · exact r67_14_1
  · exact r67_15_1
  · exact r67_16_1
  · exact r67_17_1
  · exact r67_18_1
  · exact r67_19_1
  · exact r67_20_1
  · exact r67_21_1
  · exact r67_22_1
  · exact r67_23_1
  · exact r67_24_1
  · exact r67_25_1
theorem bank67_2 (i : Fin Binary6402Cover.boxes_47.size) : Receipt 21 (source67 Binary6402Cover.boxes_47[i]) Binary6402Cover.boxes_47[i] 2 4200000000000000000 (3/100) := by
  change Fin 26 at i
  fin_cases i
  · exact r67_0_2
  · exact r67_1_2
  · exact r67_2_2
  · exact r67_3_2
  · exact r67_4_2
  · exact r67_5_2
  · exact r67_6_2
  · exact r67_7_2
  · exact r67_8_2
  · exact r67_9_2
  · exact r67_10_2
  · exact r67_11_2
  · exact r67_12_2
  · exact r67_13_2
  · exact r67_14_2
  · exact r67_15_2
  · exact r67_16_2
  · exact r67_17_2
  · exact r67_18_2
  · exact r67_19_2
  · exact r67_20_2
  · exact r67_21_2
  · exact r67_22_2
  · exact r67_23_2
  · exact r67_24_2
  · exact r67_25_2
end Binary6402Live

end Merged_Live6402_67

-- merged module Live6402_68
section Merged_Live6402_68
set_option Elab.async false
open ProximityPrize.SubmissionBinaryLower B6402PricedCell B6402LinearCertificate B6402RectCover B6402PriceCells Binary6402Targets
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Binary6402Live
def source68 (box : Box) : Array Row := let pair := B6402GridRouting.rows (Native6402Grid.key 68); cell pair.1 pair.2 21 box
def w1237 : Weights := [(41,(999937/2000000)),(47,(999937/2000000))]
def w1238 : Weights := [(0,(124851894031804564/2402984375)),(1,(58682741343289/1210000)),(4,(93638920523853423/2402984375)),(9,(31212973507951141/2402984375)),(16,(2652617158041/110000)),(34,(2652617158041/110000)),(35,(307403161608093/151250)),(37,(2652617158041/13750))]
def w1239 : Weights := [(0,(6809520876345812/131071875)),(1,(29338690933109/605000)),(4,(1702380219086453/43690625)),(9,(1702380219086453/131071875)),(16,(48225278051/2000)),(34,(48225278051/2000)),(35,(2459198365292267/1210000)),(37,(48225278051/250))]
def w1240 : Weights := [(0,(8240225003883142702/79298484375)),(1,(14670685331877/151250)),(4,(4120112501941571351/52865656250)),(9,(4120112501941571351/158596968750)),(16,(116715154922417/2420000)),(34,(116715154922417/2420000)),(35,(9836901168813639/2420000)),(37,(116715154922417/302500))]
def w1241 : Weights := [(0,(8239873411040208094/79298484375)),(1,(117360135041757/1210000)),(4,(4119936705520104047/52865656250)),(9,(4119936705520104047/158596968750)),(16,(116710174935449/2420000)),(34,(116710174935449/2420000)),(35,(9836847432883173/2420000)),(37,(116710174935449/302500))]
theorem r68_0_1 : Receipt 21 (source68 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared148,⟨w1237,w662,w1238,w1239⟩,by decide +kernel,prepared148_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r68_0_2 : Receipt 21 (source68 Binary6402Cover.boxes_48[0]) Binary6402Cover.boxes_48[0] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared149,⟨w1237,w662,w1240,w1241⟩,by decide +kernel,prepared149_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
def w1242 : Weights := [(1,(8191483904/16382984375)),(2,(24574451712/16382984375)),(3,(8191483904/3276596875)),(6,(125821072773/167761760000)),(8,(32765935616/16382984375)),(10,(8191483904/16382984375)),(35,(8191483904/16382984375))]
theorem r68_1_1 : Receipt 21 (source68 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared150,⟨w1242,w667,w1238,w1239⟩,by decide +kernel,prepared150_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r68_1_2 : Receipt 21 (source68 Binary6402Cover.boxes_48[1]) Binary6402Cover.boxes_48[1] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared151,⟨w1242,w667,w1240,w1241⟩,by decide +kernel,prepared151_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r68_2_1 : Receipt 21 (source68 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 1 1250000000000000000 (3/50) := Or.inr ⟨prepared152,⟨w1242,w667,w1238,w1239⟩,by decide +kernel,prepared152_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem r68_2_2 : Receipt 21 (source68 Binary6402Cover.boxes_48[2]) Binary6402Cover.boxes_48[2] 2 2500000000000000000 (3/50) := Or.inr ⟨prepared153,⟨w1242,w667,w1240,w1241⟩,by decide +kernel,prepared153_ok,ProximityPrize.SubmissionBinaryLower.B6402PricedCell.fm_paid_of_fast (by decide +kernel)⟩
theorem bank68_1 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source68 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 1 1250000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r68_0_1
  · exact r68_1_1
  · exact r68_2_1
theorem bank68_2 (i : Fin Binary6402Cover.boxes_48.size) : Receipt 21 (source68 Binary6402Cover.boxes_48[i]) Binary6402Cover.boxes_48[i] 2 2500000000000000000 (3/50) := by
  change Fin 3 at i
  fin_cases i
  · exact r68_0_2
  · exact r68_1_2
  · exact r68_2_2
end Binary6402Live

end Merged_Live6402_68
