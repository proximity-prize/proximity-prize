import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P20
open BinaryQuadSimple6470
def p140:Plan:=⟨(67790477/5592400),(1640034299/134217600),12,5,1,12,54714305,12812768,177597,1000000000,1071000000000,(13123312771/625000000000),0,0⟩
theorem okp140:Valid p140:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp140:Covers (67790477/5592400) (1640034299/134217600):=leaf p140 okp140 (by decide +kernel)
def p141:Plan:=⟨(1640034299/134217600),(33061943/2684352),12,5,1,12,54612251,12914822,185262,1000000000,1071000000000,(502884499211/25000000000000),0,0⟩
theorem okp141:Valid p141:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp141:Covers (1640034299/134217600) (33061943/2684352):=leaf p141 okp141 (by decide +kernel)
def p142:Plan:=⟨(33061943/2684352),(419805713/33554400),15,5,1,12,63271944,13118929,13470881,1000000000,1386000000675,(23995180463/100000000000000),120000000,13333333⟩
theorem okp142:Valid p142:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp142:Covers (33061943/2684352) (419805713/33554400):=leaf p142 okp142 (by decide +kernel)
def p143:Plan:=⟨(419805713/33554400),(284224759/22369600),15,5,1,12,63067837,13323036,30805887,1000000000,1386000000675,(2095814109/20000000000000),120000000,13333333⟩
theorem okp143:Valid p143:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp143:Covers (419805713/33554400) (284224759/22369600):=leaf p143 okp143 (by decide +kernel)
def p144:Plan:=⟨(284224759/22369600),(108217141/8388600),15,5,1,12,62863730,13527143,20401159,1000000000,1386000000675,(787609703/5000000000000),120000000,13333333⟩
theorem okp144:Valid p144:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp144:Covers (284224759/22369600) (108217141/8388600):=leaf p144 okp144 (by decide +kernel)
def p145:Plan:=⟨(108217141/8388600),(878799979/67108800),15,5,1,12,62659623,13731250,8346529,1000000000,1386000000675,(38453980617/100000000000000),120000000,13333333⟩
theorem okp145:Valid p145:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp145:Covers (108217141/8388600) (878799979/67108800):=leaf p145 okp145 (by decide +kernel)
def p146:Plan:=⟨(878799979/67108800),(1770662809/134217600),15,5,1,12,62557569,13833304,193163,1000000000,1386000000675,(25945985549/1562500000000),120000000,13333333⟩
theorem okp146:Valid p146:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp146:Covers (878799979/67108800) (1770662809/134217600):=leaf p146 okp146 (by decide +kernel)
theorem covered:Covers (67790477/5592400) (1770662809/134217600):=(join (join coverp140 (join coverp141 coverp142)) (join (join coverp143 coverp144) (join coverp145 coverp146)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P20
