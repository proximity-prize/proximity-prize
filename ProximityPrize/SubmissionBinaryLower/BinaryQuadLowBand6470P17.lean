import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P17
open BinaryQuadSimple6470
def p119:Plan:=⟨(450883859/44739200),(8327527/818400),12,5,1,7,42084429,10669644,176485,1000000000,637000000000,(1183460207861/100000000000000),0,0⟩
theorem okp119:Valid p119:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp119:Covers (450883859/44739200) (8327527/818400):=leaf p119 okp119 (by decide +kernel)
def p120:Plan:=⟨(8327527/818400),(125343389/12201600),12,5,1,7,41982375,10771698,203195,1000000000,637000000000,(513592763389/50000000000000),0,0⟩
theorem okp120:Valid p120:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp120:Covers (8327527/818400) (125343389/12201600):=leaf p120 okp120 (by decide +kernel)
def p121:Plan:=⟨(125343389/12201600),(46394671/4473920),12,5,1,7,41880321,10873752,232735,1000000000,637000000000,(893196912429/100000000000000),0,0⟩
theorem okp121:Valid p121:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp121:Covers (125343389/12201600) (46394671/4473920):=leaf p121 okp121 (by decide +kernel)
def p122:Plan:=⟨(46394671/4473920),(45319451/4329600),12,5,1,7,41778268,10975805,262356,1000000000,637000000000,(791828430049/100000000000000),0,0⟩
theorem okp122:Valid p122:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp122:Covers (46394671/4473920) (45319451/4329600):=leaf p122 okp122 (by decide +kernel)
def p123:Plan:=⟨(45319451/4329600),(177245729/16777200),12,5,1,7,41676214,11077859,300684,1000000000,637000000000,(27617556819/4000000000000),0,0⟩
theorem okp123:Valid p123:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp123:Covers (45319451/4329600) (177245729/16777200):=leaf p123 okp123 (by decide +kernel)
def p124:Plan:=⟨(177245729/16777200),(477009561/44739200),12,5,1,7,41574161,11179912,352198,1000000000,637000000000,(589063815357/100000000000000),0,0⟩
theorem okp124:Valid p124:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp124:Covers (177245729/16777200) (477009561/44739200):=leaf p124 okp124 (by decide +kernel)
def p125:Plan:=⟨(477009561/44739200),(722045767/67108800),12,5,1,7,41472107,11281966,505023,1000000000,637000000000,(102633810537/25000000000000),0,0⟩
theorem okp125:Valid p125:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp125:Covers (477009561/44739200) (722045767/67108800):=leaf p125 okp125 (by decide +kernel)
theorem covered:Covers (450883859/44739200) (722045767/67108800):=(join (join coverp119 (join coverp120 coverp121)) (join (join coverp122 coverp123) (join coverp124 coverp125)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P17
