import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P3
open BinaryQuadSimple6470
def p21:Plan:=⟨(1046321077/268435200),(44140997/11184800),21,8,3,7,101528564,4138219,544087,1000000000,2620000000000,(1476087160787/100000000000000),0,0⟩
theorem okp21:Valid p21:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp21:Covers (1046321077/268435200) (44140997/11184800):=leaf p21 okp21 (by decide +kernel)
def p22:Plan:=⟨(44140997/11184800),(1072446779/268435200),21,8,3,7,101375483,4189246,577100,1000000000,2620000000000,(347639456847/25000000000000),0,0⟩
theorem okp22:Valid p22:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp22:Covers (44140997/11184800) (1072446779/268435200):=leaf p22 okp22 (by decide +kernel)
def p23:Plan:=⟨(1072446779/268435200),(108550963/26843520),21,8,3,7,101222405,4240272,614422,1000000000,2620000000000,(326266138531/25000000000000),0,0⟩
theorem okp23:Valid p23:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp23:Covers (1072446779/268435200) (108550963/26843520):=leaf p23 okp23 (by decide +kernel)
def p24:Plan:=⟨(108550963/26843520),(366190827/89478400),21,8,3,7,101069324,4291299,656994,1000000000,2620000000000,(304885129729/25000000000000),0,0⟩
theorem okp24:Valid p24:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp24:Covers (108550963/26843520) (366190827/89478400):=leaf p24 okp24 (by decide +kernel)
def p25:Plan:=⟨(366190827/89478400),(277908833/67108800),21,8,3,7,100916243,4342326,705990,1000000000,2620000000000,(1134011185517/100000000000000),0,0⟩
theorem okp25:Valid p25:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp25:Covers (366190827/89478400) (277908833/67108800):=leaf p25 okp25 (by decide +kernel)
def p26:Plan:=⟨(277908833/67108800),(27431663/6547200),21,8,3,7,100763162,4393353,776444,1000000000,2620000000000,(515149890227/50000000000000),0,0⟩
theorem okp26:Valid p26:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp26:Covers (277908833/67108800) (27431663/6547200):=leaf p26 okp26 (by decide +kernel)
def p27:Plan:=⟨(27431663/6547200),(189626839/44739200),21,8,3,7,100610081,4444380,892429,1000000000,2620000000000,(893370843493/100000000000000),0,0⟩
theorem okp27:Valid p27:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp27:Covers (27431663/6547200) (189626839/44739200):=leaf p27 okp27 (by decide +kernel)
theorem covered:Covers (1046321077/268435200) (189626839/44739200):=(join (join coverp21 (join coverp22 coverp23)) (join (join coverp24 coverp25) (join coverp26 coverp27)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P3
