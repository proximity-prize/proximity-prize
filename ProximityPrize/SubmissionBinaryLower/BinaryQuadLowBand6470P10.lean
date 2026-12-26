import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P10
open BinaryQuadSimple6470
def p70:Plan:=⟨(549070741/89478400),(3307487297/536870400),10,4,1,9,46294136,6459937,497511,1000000000,590000000000,(236894324421/50000000000000),0,0⟩
theorem okp70:Valid p70:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp70:Covers (549070741/89478400) (3307487297/536870400):=leaf p70 okp70 (by decide +kernel)
def p71:Plan:=⟨(3307487297/536870400),(20247257/3273600),10,4,1,9,46268623,6485450,549376,1000000000,590000000000,(214482284383/50000000000000),0,0⟩
theorem okp71:Valid p71:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp71:Covers (3307487297/536870400) (20247257/3273600):=leaf p71 okp71 (by decide +kernel)
def p72:Plan:=⟨(20247257/3273600),(1111204333/178956800),12,5,1,7,46243110,6510963,544650,1000000000,637000000000,(50126942939/12500000000000),277777778,55555556⟩
theorem okp72:Valid p72:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp72:Covers (20247257/3273600) (1111204333/178956800):=leaf p72 okp72 (by decide +kernel)
def p73:Plan:=⟨(1111204333/178956800),(66933517/10737408),12,5,1,7,46217596,6536477,507159,1000000000,637000000000,(215287077367/50000000000000),277777778,55555556⟩
theorem okp73:Valid p73:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp73:Covers (1111204333/178956800) (66933517/10737408):=leaf p73 okp73 (by decide +kernel)
def p74:Plan:=⟨(66933517/10737408),(70266699/11184800),12,5,1,7,46166569,6587504,17647132,1000000000,637000000000,(12369263357/100000000000000),277777778,55555556⟩
theorem okp74:Valid p74:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp74:Covers (66933517/10737408) (70266699/11184800):=leaf p74 okp74 (by decide +kernel)
def p75:Plan:=⟨(70266699/11184800),(1699463627/268435200),12,5,1,7,46115543,6638530,2427587,1000000000,637000000000,(89530136321/100000000000000),277777778,55555556⟩
theorem okp75:Valid p75:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp75:Covers (70266699/11184800) (1699463627/268435200):=leaf p75 okp75 (by decide +kernel)
def p76:Plan:=⟨(1699463627/268435200),(856263239/134217600),12,5,1,7,46064516,6689557,1138011,1000000000,637000000000,(11931928749/6250000000000),277777778,55555556⟩
theorem okp76:Valid p76:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp76:Covers (1699463627/268435200) (856263239/134217600):=leaf p76 okp76 (by decide +kernel)
theorem covered:Covers (549070741/89478400) (856263239/134217600):=(join (join coverp70 (join coverp71 coverp72)) (join (join coverp73 coverp74) (join coverp75 coverp76)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P10
