import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P19
open BinaryQuadSimple6470
def p133:Plan:=⟨(1535531491/134217600),(258099057/22369600),12,5,1,9,46564879,12098394,620230,1000000000,798000000000,(428651579809/100000000000000),0,0⟩
theorem okp133:Valid p133:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp133:Covers (1535531491/134217600) (258099057/22369600):=leaf p133 okp133 (by decide +kernel)
def p134:Plan:=⟨(258099057/22369600),(1561657193/134217600),12,5,1,9,46462826,12200447,1271191,1000000000,798000000000,(2612589451/1250000000000),0,0⟩
theorem okp134:Valid p134:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp134:Covers (258099057/22369600) (1561657193/134217600):=leaf p134 okp134 (by decide +kernel)
def p135:Plan:=⟨(1561657193/134217600),(393680011/33554400),12,5,1,12,55224572,12302501,172997,1000000000,1071000000000,(2162644979801/100000000000000),0,0⟩
theorem okp135:Valid p135:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp135:Covers (1561657193/134217600) (393680011/33554400):=leaf p135 okp135 (by decide +kernel)
def p136:Plan:=⟨(393680011/33554400),(105852193/8947840),12,5,1,12,55122519,12404554,172512,1000000000,1071000000000,(33864300753/1562500000000),0,0⟩
theorem okp136:Valid p136:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp136:Covers (393680011/33554400) (105852193/8947840):=leaf p136 okp136 (by decide +kernel)
def p137:Plan:=⟨(105852193/8947840),(800422873/67108800),12,5,1,12,55020465,12506608,173754,1000000000,1071000000000,(268800919649/12500000000000),0,0⟩
theorem okp137:Valid p137:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp137:Covers (105852193/8947840) (800422873/67108800):=leaf p137 okp137 (by decide +kernel)
def p138:Plan:=⟨(800422873/67108800),(1613908597/134217600),12,5,1,12,54918412,12608661,175014,1000000000,1071000000000,(533381779031/25000000000000),0,0⟩
theorem okp138:Valid p138:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp138:Covers (800422873/67108800) (1613908597/134217600):=leaf p138 okp138 (by decide +kernel)
def p139:Plan:=⟨(1613908597/134217600),(67790477/5592400),12,5,1,12,54816358,12710715,176296,1000000000,1071000000000,(529154806281/25000000000000),0,0⟩
theorem okp139:Valid p139:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp139:Covers (1613908597/134217600) (67790477/5592400):=leaf p139 okp139 (by decide +kernel)
theorem covered:Covers (1535531491/134217600) (67790477/5592400):=(join (join coverp133 (join coverp134 coverp135)) (join (join coverp136 coverp137) (join coverp138 coverp139)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P19
