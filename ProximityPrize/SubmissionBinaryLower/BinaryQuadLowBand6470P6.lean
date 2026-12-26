import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P6
open BinaryQuadSimple6470
def p42:Plan:=⟨(30014567/6100800),(444567933/89478400),10,4,1,7,41635092,5209781,670979,1000000000,460000000000,(268279947339/100000000000000),60000000,20000000⟩
theorem okp42:Valid p42:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp42:Covers (30014567/6100800) (444567933/89478400):=leaf p42 okp42 (by decide +kernel)
def p43:Plan:=⟨(444567933/89478400),(26935333/5368704),10,4,1,7,41584065,5260808,819319,1000000000,460000000000,(219607381149/100000000000000),60000000,20000000⟩
theorem okp43:Valid p43:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp43:Covers (444567933/89478400) (26935333/5368704):=leaf p43 okp43 (by decide +kernel)
def p44:Plan:=⟨(26935333/5368704),(1359829501/268435200),10,4,1,7,41533039,5311834,1051982,1000000000,460000000000,(5342502729/3125000000000),60000000,20000000⟩
theorem okp44:Valid p44:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp44:Covers (26935333/5368704) (1359829501/268435200):=leaf p44 okp44 (by decide +kernel)
def p45:Plan:=⟨(1359829501/268435200),(7150481/1398100),10,4,1,7,41482012,5362861,1469907,1000000000,460000000000,(3057426447/2500000000000),60000000,20000000⟩
theorem okp45:Valid p45:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp45:Covers (1359829501/268435200) (7150481/1398100):=leaf p45 okp45 (by decide +kernel)
def p46:Plan:=⟨(7150481/1398100),(1385955203/268435200),10,4,1,7,41430985,5413888,2440542,1000000000,460000000000,(7362449169/10000000000000),60000000,20000000⟩
theorem okp46:Valid p46:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp46:Covers (7150481/1398100) (1385955203/268435200):=leaf p46 okp46 (by decide +kernel)
def p47:Plan:=⟨(1385955203/268435200),(699509027/134217600),10,4,1,7,41379958,5464915,7195172,1000000000,460000000000,(24961462243/100000000000000),60000000,20000000⟩
theorem okp47:Valid p47:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp47:Covers (1385955203/268435200) (699509027/134217600):=leaf p47 okp47 (by decide +kernel)
def p48:Plan:=⟨(699509027/134217600),(94138727/17895680),10,4,1,9,47238131,5515942,1094694,1000000000,590000000000,(218078650533/100000000000000),90000000,30000000⟩
theorem okp48:Valid p48:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp48:Covers (699509027/134217600) (94138727/17895680):=leaf p48 okp48 (by decide +kernel)
theorem covered:Covers (30014567/6100800) (94138727/17895680):=(join (join coverp42 (join coverp43 coverp44)) (join (join coverp45 coverp46) (join coverp47 coverp48)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P6
