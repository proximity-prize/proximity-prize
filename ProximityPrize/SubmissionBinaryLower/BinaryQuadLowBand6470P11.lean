import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P11
open BinaryQuadSimple6470
def p77:Plan:=⟨(856263239/134217600),(575196443/89478400),12,5,1,7,46013489,6740584,743027,1000000000,637000000000,(58456859727/20000000000000),277777778,55555556⟩
theorem okp77:Valid p77:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp77:Covers (856263239/134217600) (575196443/89478400):=leaf p77 okp77 (by decide +kernel)
def p78:Plan:=⟨(575196443/89478400),(86932609/13421760),12,5,1,7,45962462,6791611,551463,1000000000,637000000000,(196832511149/50000000000000),277777778,55555556⟩
theorem okp78:Valid p78:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp78:Covers (575196443/89478400) (86932609/13421760):=leaf p78 okp78 (by decide +kernel)
def p79:Plan:=⟨(86932609/13421760),(159246821/24403200),12,5,1,7,45911436,6842637,438348,1000000000,637000000000,(495058825869/100000000000000),277777778,55555556⟩
theorem okp79:Valid p79:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp79:Covers (86932609/13421760) (159246821/24403200):=leaf p79 okp79 (by decide +kernel)
def p80:Plan:=⟨(159246821/24403200),(294129647/44739200),12,5,1,7,45860409,6893664,363704,1000000000,637000000000,(14910806613/2500000000000),277777778,55555556⟩
theorem okp80:Valid p80:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp80:Covers (159246821/24403200) (294129647/44739200):=leaf p80 okp80 (by decide +kernel)
def p81:Plan:=⟨(294129647/44739200),(1777840733/268435200),12,5,1,7,45809382,6944691,310744,1000000000,637000000000,(697812988183/100000000000000),277777778,55555556⟩
theorem okp81:Valid p81:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp81:Covers (294129647/44739200) (1777840733/268435200):=leaf p81 okp81 (by decide +kernel)
def p82:Plan:=⟨(1777840733/268435200),(55965737/8388600),12,5,1,7,45758355,6995718,271223,1000000000,637000000000,(399593213417/50000000000000),277777778,55555556⟩
theorem okp82:Valid p82:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp82:Covers (1777840733/268435200) (55965737/8388600):=leaf p82 okp82 (by decide +kernel)
def p83:Plan:=⟨(55965737/8388600),(120264429/17895680),12,5,1,7,45707329,7046744,256768,1000000000,637000000000,(843850102409/100000000000000),277777778,55555556⟩
theorem okp83:Valid p83:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp83:Covers (55965737/8388600) (120264429/17895680):=leaf p83 okp83 (by decide +kernel)
theorem covered:Covers (856263239/134217600) (120264429/17895680):=(join (join coverp77 (join coverp78 coverp79)) (join (join coverp80 coverp81) (join coverp82 coverp83)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P11
