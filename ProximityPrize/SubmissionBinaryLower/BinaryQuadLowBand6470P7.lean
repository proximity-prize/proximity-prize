import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P7
open BinaryQuadSimple6470
def p49:Plan:=⟨(94138727/17895680),(356285939/67108800),10,4,1,9,47187105,5566968,1497541,1000000000,590000000000,(79670720733/50000000000000),0,0⟩
theorem okp49:Valid p49:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp49:Covers (94138727/17895680) (356285939/67108800):=leaf p49 okp49 (by decide +kernel)
def p50:Plan:=⟨(356285939/67108800),(1438206607/268435200),10,4,1,9,47136078,5617995,1393973,1000000000,590000000000,(170331262051/100000000000000),0,0⟩
theorem okp50:Valid p50:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp50:Covers (356285939/67108800) (1438206607/268435200):=leaf p50 okp50 (by decide +kernel)
def p51:Plan:=⟨(1438206607/268435200),(241878243/44739200),10,4,1,9,47085051,5669022,1300554,1000000000,590000000000,(182485995813/100000000000000),0,0⟩
theorem okp51:Valid p51:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp51:Covers (1438206607/268435200) (241878243/44739200):=leaf p51 okp51 (by decide +kernel)
def p52:Plan:=⟨(241878243/44739200),(133121119/24403200),10,4,1,9,47034024,5720049,1218733,1000000000,590000000000,(194651696829/100000000000000),0,0⟩
theorem okp52:Valid p52:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp52:Covers (241878243/44739200) (133121119/24403200):=leaf p52 okp52 (by decide +kernel)
def p53:Plan:=⟨(133121119/24403200),(36934879/6710880),10,4,1,9,46982998,5771075,1146440,1000000000,590000000000,(206835040821/100000000000000),0,0⟩
theorem okp53:Valid p53:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp53:Covers (133121119/24403200) (36934879/6710880):=leaf p53 okp53 (by decide +kernel)
def p54:Plan:=⟨(36934879/6710880),(496819337/89478400),10,4,1,9,46931971,5822102,1082332,1000000000,590000000000,(218989774583/100000000000000),0,0⟩
theorem okp54:Valid p54:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp54:Covers (36934879/6710880) (496819337/89478400):=leaf p54 okp54 (by decide +kernel)
def p55:Plan:=⟨(496819337/89478400),(751760431/134217600),10,4,1,9,46880944,5873129,1024918,1000000000,590000000000,(577888689/250000000000),0,0⟩
theorem okp55:Valid p55:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp55:Covers (496819337/89478400) (751760431/134217600):=leaf p55 okp55 (by decide +kernel)
theorem covered:Covers (94138727/17895680) (751760431/134217600):=(join (join coverp49 (join coverp50 coverp51)) (join (join coverp52 coverp53) (join coverp54 coverp55)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P7
