import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P9
open BinaryQuadSimple6470
def p63:Plan:=⟨(51450349/8659200),(4872799/813440),10,4,1,9,46472730,6281343,13427582,1000000000,590000000000,(439543277/2500000000000),0,0⟩
theorem okp63:Valid p63:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp63:Covers (51450349/8659200) (4872799/813440):=leaf p63 okp63 (by decide +kernel)
def p64:Plan:=⟨(4872799/813440),(3229110191/536870400),10,4,1,9,46447217,6306856,404649,1000000000,590000000000,(145822897553/25000000000000),0,0⟩
theorem okp64:Valid p64:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp64:Covers (4872799/813440) (3229110191/536870400):=leaf p64 okp64 (by decide +kernel)
def p65:Plan:=⟨(3229110191/536870400),(1621086521/268435200),10,4,1,9,46421703,6332370,417636,1000000000,590000000000,(282514192163/50000000000000),0,0⟩
theorem okp65:Valid p65:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp65:Covers (3229110191/536870400) (1621086521/268435200):=leaf p65 okp65 (by decide +kernel)
def p66:Plan:=⟨(1621086521/268435200),(1085078631/178956800),10,4,1,9,46396190,6357883,431467,1000000000,590000000000,(546794265507/100000000000000),0,0⟩
theorem okp66:Valid p66:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp66:Covers (1621086521/268435200) (1085078631/178956800):=leaf p66 okp66 (by decide +kernel)
def p67:Plan:=⟨(1085078631/178956800),(408537343/67108800),10,4,1,9,46370677,6383396,446262,1000000000,590000000000,(528549179433/100000000000000),0,0⟩
theorem okp67:Valid p67:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp67:Covers (1085078631/178956800) (408537343/67108800):=leaf p67 okp67 (by decide +kernel)
def p68:Plan:=⟨(408537343/67108800),(656272319/107374080),10,4,1,9,46345163,6408910,462132,1000000000,590000000000,(510285973547/100000000000000),0,0⟩
theorem okp68:Valid p68:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp68:Covers (408537343/67108800) (656272319/107374080):=leaf p68 okp68 (by decide +kernel)
def p69:Plan:=⟨(656272319/107374080),(549070741/89478400),10,4,1,9,46319650,6434423,479151,1000000000,590000000000,(61506481841/12500000000000),0,0⟩
theorem okp69:Valid p69:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp69:Covers (656272319/107374080) (549070741/89478400):=leaf p69 okp69 (by decide +kernel)
theorem covered:Covers (51450349/8659200) (549070741/89478400):=(join (join coverp63 (join coverp64 coverp65)) (join (join coverp66 coverp67) (join coverp68 coverp69)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P9
