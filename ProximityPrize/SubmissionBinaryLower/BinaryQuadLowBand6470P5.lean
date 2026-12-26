import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P5
open BinaryQuadSimple6470
def p35:Plan:=⟨(1229200991/268435200),(621131921/134217600),21,8,3,7,99385439,4852594,52862287,1000000000,2620000000000,(7475341739/50000000000000),0,0⟩
theorem okp35:Valid p35:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp35:Covers (1229200991/268435200) (621131921/134217600):=leaf p35 okp35 (by decide +kernel)
def p36:Plan:=⟨(621131921/134217600),(418442231/89478400),10,4,1,5,36032053,4903620,545337,1000000000,346000000000,(120905688963/50000000000000),30000000,10000000⟩
theorem okp36:Valid p36:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp36:Covers (621131921/134217600) (418442231/89478400):=leaf p36 okp36 (by decide +kernel)
def p37:Plan:=⟨(418442231/89478400),(158548693/33554400),10,4,1,5,35981026,4954647,780767,1000000000,346000000000,(21102115861/12500000000000),30000000,10000000⟩
theorem okp37:Valid p37:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp37:Covers (418442231/89478400) (158548693/33554400):=leaf p37 okp37 (by decide +kernel)
def p38:Plan:=⟨(158548693/33554400),(256290479/53687040),10,4,1,5,35929999,5005674,1375005,1000000000,346000000000,(4790694639/5000000000000),30000000,10000000⟩
theorem okp38:Valid p38:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp38:Covers (158548693/33554400) (256290479/53687040):=leaf p38 okp38 (by decide +kernel)
def p39:Plan:=⟨(256290479/53687040),(215752541/44739200),10,4,1,5,35878972,5056701,5770629,1000000000,346000000000,(11409720871/50000000000000),30000000,10000000⟩
theorem okp39:Valid p39:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp39:Covers (256290479/53687040) (215752541/44739200):=leaf p39 okp39 (by decide +kernel)
def p40:Plan:=⟨(215752541/44739200),(1307578097/268435200),10,4,1,7,41737146,5107727,492795,1000000000,460000000000,(365615542977/100000000000000),60000000,20000000⟩
theorem okp40:Valid p40:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp40:Covers (215752541/44739200) (1307578097/268435200):=leaf p40 okp40 (by decide +kernel)
def p41:Plan:=⟨(1307578097/268435200),(30014567/6100800),10,4,1,7,41686119,5158754,568215,1000000000,460000000000,(158471488393/50000000000000),60000000,20000000⟩
theorem okp41:Valid p41:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp41:Covers (1307578097/268435200) (30014567/6100800):=leaf p41 okp41 (by decide +kernel)
theorem covered:Covers (1229200991/268435200) (30014567/6100800):=(join (join coverp35 (join coverp36 coverp37)) (join (join coverp38 coverp39) (join coverp40 coverp41)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P5
