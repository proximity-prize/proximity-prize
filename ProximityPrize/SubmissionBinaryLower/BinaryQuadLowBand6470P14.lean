import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P14
open BinaryQuadSimple6470
def p98:Plan:=⟨(179721951/22369600),(99217687/12201600),12,5,1,7,44227553,8526520,1078275,1000000000,637000000000,(99003097181/50000000000000),277777778,55555556⟩
theorem okp98:Valid p98:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp98:Covers (179721951/22369600) (99217687/12201600):=leaf p98 okp98 (by decide +kernel)
def p99:Plan:=⟨(99217687/12201600),(17257147/2097150),12,5,1,7,44125499,8628574,615631,1000000000,637000000000,(1386195623/400000000000),0,0⟩
theorem okp99:Valid p99:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp99:Covers (99217687/12201600) (17257147/2097150):=leaf p99 okp99 (by decide +kernel)
def p100:Plan:=⟨(17257147/2097150),(372506753/44739200),12,5,1,7,44023445,8730628,460020,1000000000,637000000000,(461747662887/100000000000000),0,0⟩
theorem okp100:Valid p100:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp100:Covers (17257147/2097150) (372506753/44739200):=leaf p100 okp100 (by decide +kernel)
def p101:Plan:=⟨(372506753/44739200),(113058311/13421760),12,5,1,7,43921392,8832681,327754,1000000000,637000000000,(647625442231/100000000000000),0,0⟩
theorem okp101:Valid p101:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp101:Covers (372506753/44739200) (113058311/13421760):=leaf p101 okp101 (by decide +kernel)
def p102:Plan:=⟨(113058311/13421760),(1143645961/134217600),12,5,1,7,43819338,8934735,254486,1000000000,637000000000,(833482525517/100000000000000),0,0⟩
theorem okp102:Valid p102:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp102:Covers (113058311/13421760) (1143645961/134217600):=leaf p102 okp102 (by decide +kernel)
def p103:Plan:=⟨(1143645961/134217600),(96392401/11184800),12,5,1,7,43717285,9036788,207934,1000000000,637000000000,(203870670197/20000000000000),0,0⟩
theorem okp103:Valid p103:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp103:Covers (1143645961/134217600) (96392401/11184800):=leaf p103 okp103 (by decide +kernel)
def p104:Plan:=⟨(96392401/11184800),(1169771663/134217600),12,5,1,7,43615231,9138842,178144,1000000000,637000000000,(59448305983/5000000000000),0,0⟩
theorem okp104:Valid p104:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp104:Covers (96392401/11184800) (1169771663/134217600):=leaf p104 okp104 (by decide +kernel)
theorem covered:Covers (179721951/22369600) (1169771663/134217600):=(join (join coverp98 (join coverp99 coverp100)) (join (join coverp101 coverp102) (join coverp103 coverp104)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P14
