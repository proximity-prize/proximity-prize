import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P15
open BinaryQuadSimple6470
def p105:Plan:=⟨(1169771663/134217600),(591417257/67108800),12,5,1,7,43513178,9240895,170735,1000000000,637000000000,(309917372457/25000000000000),0,0⟩
theorem okp105:Valid p105:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp105:Covers (1169771663/134217600) (591417257/67108800):=leaf p105 okp105 (by decide +kernel)
def p106:Plan:=⟨(591417257/67108800),(79726491/8947840),12,5,1,7,43411124,9342949,163911,1000000000,637000000000,(258070300333/20000000000000),0,0⟩
theorem okp106:Valid p106:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp106:Covers (591417257/67108800) (79726491/8947840):=leaf p106 okp106 (by decide +kernel)
def p107:Plan:=⟨(79726491/8947840),(151120027/16777200),12,5,1,7,43309071,9445002,157602,1000000000,637000000000,(1341047917957/100000000000000),0,0⟩
theorem okp107:Valid p107:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp107:Covers (79726491/8947840) (151120027/16777200):=leaf p107 okp107 (by decide +kernel)
def p108:Plan:=⟨(151120027/16777200),(1222023067/134217600),12,5,1,7,43207017,9547056,151754,1000000000,637000000000,(1391729929793/100000000000000),0,0⟩
theorem okp108:Valid p108:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp108:Covers (151120027/16777200) (1222023067/134217600):=leaf p108 okp108 (by decide +kernel)
def p109:Plan:=⟨(1222023067/134217600),(18713423/2033600),12,5,1,7,43104964,9649109,146314,1000000000,637000000000,(1442433299961/100000000000000),0,0⟩
theorem okp109:Valid p109:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp109:Covers (1222023067/134217600) (18713423/2033600):=leaf p109 okp109 (by decide +kernel)
def p110:Plan:=⟨(18713423/2033600),(1248148769/134217600),12,5,1,7,43002910,9751163,151345,1000000000,637000000000,(1393478332707/100000000000000),0,0⟩
theorem okp110:Valid p110:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp110:Covers (18713423/2033600) (1248148769/134217600):=leaf p110 okp110 (by decide +kernel)
def p111:Plan:=⟨(1248148769/134217600),(63060581/6710880),12,5,1,7,42900857,9853216,146565,1000000000,637000000000,(1432910204553/100000000000000),0,0⟩
theorem okp111:Valid p111:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp111:Covers (1248148769/134217600) (63060581/6710880):=leaf p111 okp111 (by decide +kernel)
theorem covered:Covers (1169771663/134217600) (63060581/6710880):=(join (join coverp105 (join coverp106 coverp107)) (join (join coverp108 coverp109) (join coverp110 coverp111)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P15
