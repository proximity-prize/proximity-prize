import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P21
open BinaryQuadSimple6470
def p147:Plan:=⟨(1770662809/134217600),(29728761/2236960),15,5,1,12,62455516,13935357,198202,1000000000,1386000000675,(6317574599/390625000000),120000000,13333333⟩
theorem okp147:Valid p147:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp147:Covers (1770662809/134217600) (29728761/2236960):=leaf p147 okp147 (by decide +kernel)
def p148:Plan:=⟨(29728761/2236960),(1796788511/134217600),12,5,1,12,53489662,14037411,688169,1000000000,1071000000000,(267992062597/50000000000000),0,0⟩
theorem okp148:Valid p148:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp148:Covers (29728761/2236960) (1796788511/134217600):=leaf p148 okp148 (by decide +kernel)
def p149:Plan:=⟨(1796788511/134217600),(2653741/196800),12,5,1,12,53387609,14139464,1035788,1000000000,1071000000000,(17738187/5000000000),0,0⟩
theorem okp149:Valid p149:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp149:Covers (1796788511/134217600) (2653741/196800):=leaf p149 okp149 (by decide +kernel)
def p150:Plan:=⟨(2653741/196800),(607638071/44739200),12,5,1,12,53285555,14241518,1976666,1000000000,1071000000000,(185784327589/100000000000000),0,0⟩
theorem okp150:Valid p150:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp150:Covers (2653741/196800) (607638071/44739200):=leaf p150 okp150 (by decide +kernel)
def p151:Plan:=⟨(607638071/44739200),(229497133/16777200),12,5,1,12,53183502,14343571,21803826,1000000000,1071000000000,(8416116987/50000000000000),0,0⟩
theorem okp151:Valid p151:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp151:Covers (607638071/44739200) (229497133/16777200):=leaf p151 okp151 (by decide +kernel)
def p152:Plan:=⟨(229497133/16777200),(369807983/26843520),15,5,1,12,61945248,14445625,266312,1000000000,1386000000675,(1199860980837/100000000000000),120000000,13333333⟩
theorem okp152:Valid p152:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp152:Covers (229497133/16777200) (369807983/26843520):=leaf p152 okp152 (by decide +kernel)
def p153:Plan:=⟨(369807983/26843520),(310350461/22369600),15,5,1,12,61843195,14547678,271937,1000000000,1386000000000,(73163289111/6250000000000),0,0⟩
theorem okp153:Valid p153:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp153:Covers (369807983/26843520) (310350461/22369600):=leaf p153 okp153 (by decide +kernel)
theorem covered:Covers (1770662809/134217600) (310350461/22369600):=(join (join coverp147 (join coverp148 coverp149)) (join (join coverp150 coverp151) (join coverp152 coverp153)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P21
