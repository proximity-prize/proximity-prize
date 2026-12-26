import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P13
open BinaryQuadSimple6470
def p91:Plan:=⟨(986891749/134217600),(53761/7216),12,5,1,7,44941927,7812146,672855,1000000000,637000000000,(63793224841/20000000000000),277777778,55555556⟩
theorem okp91:Valid p91:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp91:Covers (986891749/134217600) (53761/7216):=leaf p91 okp91 (by decide +kernel)
def p92:Plan:=⟨(53761/7216),(1013017451/134217600),12,5,1,7,44839874,7914199,554780,1000000000,637000000000,(386565982269/100000000000000),277777778,55555556⟩
theorem okp92:Valid p92:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp92:Covers (53761/7216) (1013017451/134217600):=leaf p92 okp92 (by decide +kernel)
def p93:Plan:=⟨(1013017451/134217600),(513040151/67108800),12,5,1,7,44737820,8016253,471876,1000000000,637000000000,(113536327461/25000000000000),277777778,55555556⟩
theorem okp93:Valid p93:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp93:Covers (1013017451/134217600) (513040151/67108800):=leaf p93 okp93 (by decide +kernel)
def p94:Plan:=⟨(513040151/67108800),(346381051/44739200),12,5,1,7,44635767,8118306,457221,1000000000,637000000000,(234177034673/50000000000000),277777778,55555556⟩
theorem okp94:Valid p94:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp94:Covers (513040151/67108800) (346381051/44739200):=leaf p94 okp94 (by decide +kernel)
def p95:Plan:=⟨(346381051/44739200),(263051501/33554400),12,5,1,7,44533713,8220360,533943,1000000000,637000000000,(12523697671/3125000000000),277777778,55555556⟩
theorem okp95:Valid p95:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp95:Covers (346381051/44739200) (263051501/33554400):=leaf p95 okp95 (by decide +kernel)
def p96:Plan:=⟨(263051501/33554400),(213053771/26843520),12,5,1,7,44431660,8322413,641757,1000000000,637000000000,(8329594359/2500000000000),277777778,55555556⟩
theorem okp96:Valid p96:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp96:Covers (263051501/33554400) (213053771/26843520):=leaf p96 okp96 (by decide +kernel)
def p97:Plan:=⟨(213053771/26843520),(179721951/22369600),12,5,1,7,44329606,8424467,804495,1000000000,637000000000,(132794015243/50000000000000),277777778,55555556⟩
theorem okp97:Valid p97:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp97:Covers (213053771/26843520) (179721951/22369600):=leaf p97 okp97 (by decide +kernel)
theorem covered:Covers (986891749/134217600) (179721951/22369600):=(join (join coverp91 (join coverp92 coverp93)) (join (join coverp94 coverp95) (join coverp96 coverp97)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P13
