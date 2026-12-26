import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P1
open BinaryQuadSimple6470
def p7:Plan:=⟨(359874901/134217600),(1412643/508400),21,8,3,7,105202490,2913577,1440254,1000000000,2620000000000,(574665548291/100000000000000),0,0⟩
theorem okp7:Valid p7:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp7:Covers (359874901/134217600) (1412643/508400):=leaf p7 okp7 (by decide +kernel)
def p8:Plan:=⟨(1412643/508400),(386000603/134217600),21,8,3,7,104896331,3015630,1510337,1000000000,2620000000000,(136773441147/25000000000000),0,0⟩
theorem okp8:Valid p8:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp8:Covers (1412643/508400) (386000603/134217600):=leaf p8 okp8 (by decide +kernel)
def p9:Plan:=⟨(386000603/134217600),(199531727/67108800),21,8,3,7,104590169,3117684,1359717,1000000000,2620000000000,(121009655871/20000000000000),0,0⟩
theorem okp9:Valid p9:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp9:Covers (386000603/134217600) (199531727/67108800):=leaf p9 okp9 (by decide +kernel)
def p10:Plan:=⟨(199531727/67108800),(27475087/8947840),21,8,3,7,104284010,3219737,1382672,1000000000,2620000000000,(297016856131/50000000000000),0,0⟩
theorem okp10:Valid p10:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp10:Covers (199531727/67108800) (27475087/8947840):=leaf p10 okp10 (by decide +kernel)
def p11:Plan:=⟨(27475087/8947840),(106297289/33554400),21,8,3,7,103977848,3321791,1406582,1000000000,2620000000000,(291491596581/50000000000000),0,0⟩
theorem okp11:Valid p11:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp11:Covers (27475087/8947840) (106297289/33554400):=leaf p11 okp11 (by decide +kernel)
def p12:Plan:=⟨(106297289/33554400),(438252007/134217600),21,8,3,7,103671689,3423844,1592338,1000000000,2620000000000,(128187958041/25000000000000),0,0⟩
theorem okp12:Valid p12:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp12:Covers (106297289/33554400) (438252007/134217600):=leaf p12 okp12 (by decide +kernel)
def p13:Plan:=⟨(438252007/134217600),(75219143/22369600),21,8,3,7,103365527,3525898,1699553,1000000000,2620000000000,(95926408493/20000000000000),0,0⟩
theorem okp13:Valid p13:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp13:Covers (438252007/134217600) (75219143/22369600):=leaf p13 okp13 (by decide +kernel)
theorem covered:Covers (359874901/134217600) (75219143/22369600):=(join (join coverp7 (join coverp8 coverp9)) (join (join coverp10 coverp11) (join coverp12 coverp13)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P1
