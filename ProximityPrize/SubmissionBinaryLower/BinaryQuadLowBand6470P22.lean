import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P22
open BinaryQuadSimple6470
def p154:Plan:=⟨(310350461/22369600),(1875165617/134217600),15,5,1,12,61741141,14649732,266842,1000000000,1386000000000,(1192232759461/100000000000000),0,0⟩
theorem okp154:Valid p154:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp154:Covers (310350461/22369600) (1875165617/134217600):=leaf p154 okp154 (by decide +kernel)
def p155:Plan:=⟨(1875165617/134217600),(472057117/33554400),15,5,1,12,61639088,14751785,281221,1000000000,1386000000000,(1130578631327/100000000000000),0,0⟩
theorem okp155:Valid p155:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp155:Covers (1875165617/134217600) (472057117/33554400):=leaf p155 okp155 (by decide +kernel)
def p156:Plan:=⟨(472057117/33554400),(15457653/1091200),15,5,1,12,61537034,14853839,298161,1000000000,1386000000000,(266421679821/25000000000000),0,0⟩
theorem okp156:Valid p156:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp156:Covers (472057117/33554400) (15457653/1091200):=leaf p156 okp156 (by decide +kernel)
def p157:Plan:=⟨(15457653/1091200),(191435417/13421760),15,5,1,12,61434981,14955892,317294,1000000000,1386000000000,(250202119143/25000000000000),0,0⟩
theorem okp157:Valid p157:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp157:Covers (15457653/1091200) (191435417/13421760):=leaf p157 okp157 (by decide +kernel)
def p158:Plan:=⟨(191435417/13421760),(1927417021/134217600),15,5,1,12,61332927,15057946,339085,1000000000,1386000000000,(935916564529/100000000000000),0,0⟩
theorem okp158:Valid p158:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp158:Covers (191435417/13421760) (1927417021/134217600):=leaf p158 okp158 (by decide +kernel)
def p159:Plan:=⟨(1927417021/134217600),(5053333/349525),15,5,1,12,61230874,15159999,364113,1000000000,1386000000000,(871044679647/100000000000000),0,0⟩
theorem okp159:Valid p159:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp159:Covers (1927417021/134217600) (5053333/349525):=leaf p159 okp159 (by decide +kernel)
def p160:Plan:=⟨(5053333/349525),(15179999/1048575),15,5,1,12,61210874,15179999,146738,1000000000,1386000000000,(2161145952011/100000000000000),0,0⟩
theorem okp160:Valid p160:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp160:Covers (5053333/349525) (15179999/1048575):=leaf p160 okp160 (by decide +kernel)
theorem covered:Covers (310350461/22369600) (15179999/1048575):=(join (join coverp154 (join coverp155 coverp156)) (join (join coverp157 coverp158) (join coverp159 coverp160)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P22
