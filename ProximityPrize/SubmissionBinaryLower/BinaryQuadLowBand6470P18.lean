import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P18
open BinaryQuadSimple6470
def p126:Plan:=⟨(722045767/67108800),(291430877/26843520),12,5,1,7,41370054,11384019,1190815,1000000000,637000000000,(173992350593/100000000000000),0,0⟩
theorem okp126:Valid p126:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp126:Covers (722045767/67108800) (291430877/26843520):=leaf p126 okp126 (by decide +kernel)
def p127:Plan:=⟨(291430877/26843520),(122518103/11184800),12,5,1,9,47177200,11486073,298996,1000000000,798000000144,(446346346629/50000000000000),121527778,17361111⟩
theorem okp127:Valid p127:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp127:Covers (291430877/26843520) (122518103/11184800):=leaf p127 okp127 (by decide +kernel)
def p128:Plan:=⟨(122518103/11184800),(1483280087/134217600),12,5,1,9,47075147,11588126,305231,1000000000,798000000000,(218470972807/25000000000000),0,0⟩
theorem okp128:Valid p128:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp128:Covers (122518103/11184800) (1483280087/134217600):=leaf p128 okp128 (by decide +kernel)
def p129:Plan:=⟨(1483280087/134217600),(748171469/67108800),12,5,1,9,46973093,11690180,337681,1000000000,798000000000,(157878040077/20000000000000),0,0⟩
theorem okp129:Valid p129:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp129:Covers (1483280087/134217600) (748171469/67108800):=leaf p129 okp129 (by decide +kernel)
def p130:Plan:=⟨(748171469/67108800),(503135263/44739200),12,5,1,9,46871040,11792233,377897,1000000000,798000000000,(88115023229/12500000000000),0,0⟩
theorem okp130:Valid p130:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp130:Covers (748171469/67108800) (503135263/44739200):=leaf p130 okp130 (by decide +kernel)
def p131:Plan:=⟨(503135263/44739200),(865039/76260),12,5,1,9,46768986,11894287,429079,1000000000,798000000000,(620426494989/100000000000000),0,0⟩
theorem okp131:Valid p131:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp131:Covers (503135263/44739200) (865039/76260):=leaf p131 okp131 (by decide +kernel)
def p132:Plan:=⟨(865039/76260),(1535531491/134217600),12,5,1,9,46666933,11996340,496386,1000000000,798000000000,(267974432143/50000000000000),0,0⟩
theorem okp132:Valid p132:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp132:Covers (865039/76260) (1535531491/134217600):=leaf p132 okp132 (by decide +kernel)
theorem covered:Covers (722045767/67108800) (1535531491/134217600):=(join (join coverp126 (join coverp127 coverp128)) (join (join coverp129 coverp130) (join coverp131 coverp132)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P18
