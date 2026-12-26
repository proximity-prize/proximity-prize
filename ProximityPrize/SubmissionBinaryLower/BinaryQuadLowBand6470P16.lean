import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P16
open BinaryQuadSimple6470
def p112:Plan:=⟨(63060581/6710880),(424758157/44739200),12,5,1,7,42798803,9955270,141461,1000000000,637000000000,(1483592453101/100000000000000),0,0⟩
theorem okp112:Valid p112:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp112:Covers (63060581/6710880) (424758157/44739200):=leaf p112 okp112 (by decide +kernel)
def p113:Plan:=⟨(424758157/44739200),(643668661/67108800),12,5,1,7,42696750,10057323,136692,1000000000,637000000000,(767147781637/50000000000000),0,0⟩
theorem okp113:Valid p113:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp113:Covers (424758157/44739200) (643668661/67108800):=leaf p113 okp113 (by decide +kernel)
def p114:Plan:=⟨(643668661/67108800),(1300400173/134217600),12,5,1,7,42594696,10159377,132231,1000000000,637000000000,(792488905911/50000000000000),0,0⟩
theorem okp114:Valid p114:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp114:Covers (643668661/67108800) (1300400173/134217600):=leaf p114 okp114 (by decide +kernel)
def p115:Plan:=⟨(1300400173/134217600),(27363813/2796200),12,5,1,7,42492643,10261430,137662,1000000000,637000000000,(760697702773/50000000000000),0,0⟩
theorem okp115:Valid p115:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp115:Covers (1300400173/134217600) (27363813/2796200):=leaf p115 okp115 (by decide +kernel)
def p116:Plan:=⟨(27363813/2796200),(53061035/5368704),12,5,1,7,42390589,10363484,145657,1000000000,637000000000,(359225645661/25000000000000),0,0⟩
theorem okp116:Valid p116:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp116:Covers (27363813/2796200) (53061035/5368704):=leaf p116 okp116 (by decide +kernel)
def p117:Plan:=⟨(53061035/5368704),(669794363/67108800),12,5,1,7,42288536,10465537,154648,1000000000,637000000000,(1352431283641/100000000000000),0,0⟩
theorem okp117:Valid p117:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp117:Covers (53061035/5368704) (669794363/67108800):=leaf p117 okp117 (by decide +kernel)
def p118:Plan:=⟨(669794363/67108800),(450883859/44739200),12,5,1,7,42186482,10567591,164840,1000000000,637000000000,(1267938460739/100000000000000),0,0⟩
theorem okp118:Valid p118:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp118:Covers (669794363/67108800) (450883859/44739200):=leaf p118 okp118 (by decide +kernel)
theorem covered:Covers (63060581/6710880) (450883859/44739200):=(join (join coverp112 (join coverp113 coverp114)) (join (join coverp115 coverp116) (join coverp117 coverp118)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P16
