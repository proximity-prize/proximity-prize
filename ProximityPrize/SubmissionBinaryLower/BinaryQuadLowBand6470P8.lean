import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P8
open BinaryQuadSimple6470
def p56:Plan:=⟨(751760431/134217600),(1516583713/268435200),10,4,1,9,46829917,5924156,973288,1000000000,590000000000,(121655104681/50000000000000),0,0⟩
theorem okp56:Valid p56:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp56:Covers (751760431/134217600) (1516583713/268435200):=leaf p56 okp56 (by decide +kernel)
def p57:Plan:=⟨(1516583713/268435200),(127470547/22369600),10,4,1,9,46778891,5975182,1000579,1000000000,590000000000,(29571186751/12500000000000),0,0⟩
theorem okp57:Valid p57:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp57:Covers (1516583713/268435200) (127470547/22369600):=leaf p57 okp57 (by decide +kernel)
def p58:Plan:=⟨(127470547/22369600),(308541883/53687040),10,4,1,9,46727864,6026209,1182584,1000000000,590000000000,(100036084651/50000000000000),0,0⟩
theorem okp58:Valid p58:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp58:Covers (127470547/22369600) (308541883/53687040):=leaf p58 okp58 (by decide +kernel)
def p59:Plan:=⟨(308541883/53687040),(777886133/134217600),10,4,1,9,46676837,6077236,1445904,1000000000,590000000000,(163563877343/100000000000000),0,0⟩
theorem okp59:Valid p59:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp59:Covers (308541883/53687040) (777886133/134217600):=leaf p59 okp59 (by decide +kernel)
def p60:Plan:=⟨(777886133/134217600),(522945039/89478400),10,4,1,9,46625810,6128263,1860390,1000000000,590000000000,(63533276319/50000000000000),0,0⟩
theorem okp60:Valid p60:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp60:Covers (777886133/134217600) (522945039/89478400):=leaf p60 okp60 (by decide +kernel)
def p61:Plan:=⟨(522945039/89478400),(98868623/16777200),10,4,1,9,46574784,6179289,2608410,1000000000,590000000000,(2830854617/3125000000000),0,0⟩
theorem okp61:Valid p61:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp61:Covers (522945039/89478400) (98868623/16777200):=leaf p61 okp61 (by decide +kernel)
def p62:Plan:=⟨(98868623/16777200),(51450349/8659200),10,4,1,9,46523757,6230316,4367394,1000000000,590000000000,(10815811157/20000000000000),0,0⟩
theorem okp62:Valid p62:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp62:Covers (98868623/16777200) (51450349/8659200):=leaf p62 okp62 (by decide +kernel)
theorem covered:Covers (751760431/134217600) (51450349/8659200):=(join (join coverp56 (join coverp57 coverp58)) (join (join coverp59 coverp60) (join coverp61 coverp62)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P8
