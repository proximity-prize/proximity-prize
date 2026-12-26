import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P0
open BinaryQuadSimple6470
def p0:Plan:=⟨(2097148/1048575),(56299559/26843520),21,8,3,7,107345615,2199202,497401,1000000000,2620000000000,(1692933072677/100000000000000),81632653,81632653⟩
theorem okp0:Valid p0:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp0:Covers (2097148/1048575) (56299559/26843520):=leaf p0 okp0 (by decide +kernel)
def p1:Plan:=⟨(56299559/26843520),(1197401/545600),21,8,3,7,107039453,2301256,591352,1000000000,2620000000000,(1421559376367/100000000000000),81632653,81632653⟩
theorem okp1:Valid p1:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp1:Covers (56299559/26843520) (1197401/545600):=leaf p1 okp1 (by decide +kernel)
def p2:Plan:=⟨(1197401/545600),(307623497/134217600),21,8,3,7,106733294,2403309,753976,1000000000,2620000000000,(554982368039/50000000000000),81632653,81632653⟩
theorem okp2:Valid p2:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp2:Covers (1197401/545600) (307623497/134217600):=leaf p2 okp2 (by decide +kernel)
def p3:Plan:=⟨(307623497/134217600),(80171587/33554400),21,8,3,7,106427132,2505363,995106,1000000000,2620000000000,(419799767069/50000000000000),81632653,81632653⟩
theorem okp3:Valid p3:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp3:Covers (307623497/134217600) (80171587/33554400):=leaf p3 okp3 (by decide +kernel)
def p4:Plan:=⟨(80171587/33554400),(111249733/44739200),21,8,3,7,106120973,2607416,1646589,1000000000,2620000000000,(506558923027/100000000000000),81632653,81632653⟩
theorem okp4:Valid p4:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp4:Covers (80171587/33554400) (111249733/44739200):=leaf p4 okp4 (by decide +kernel)
def p5:Plan:=⟨(111249733/44739200),(6936241/2684352),21,8,3,7,105814811,2709470,1802668,1000000000,2620000000000,(460651853963/100000000000000),0,0⟩
theorem okp5:Valid p5:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp5:Covers (111249733/44739200) (6936241/2684352):=leaf p5 okp5 (by decide +kernel)
def p6:Plan:=⟨(6936241/2684352),(359874901/134217600),21,8,3,7,105508652,2811523,1410952,1000000000,2620000000000,(587570425671/100000000000000),0,0⟩
theorem okp6:Valid p6:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp6:Covers (6936241/2684352) (359874901/134217600):=leaf p6 okp6 (by decide +kernel)
theorem covered:Covers (2097148/1048575) (359874901/134217600):=(join (join coverp0 (join coverp1 coverp2)) (join (join coverp3 coverp4) (join coverp5 coverp6)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P0
