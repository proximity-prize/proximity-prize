import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P4
open BinaryQuadSimple6470
def p28:Plan:=⟨(189626839/44739200),(230164777/53687040),21,8,3,7,100457003,4495406,989486,1000000000,2620000000000,(805118654657/100000000000000),0,0⟩
theorem okp28:Valid p28:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp28:Covers (189626839/44739200) (230164777/53687040):=leaf p28 okp28 (by decide +kernel)
def p29:Plan:=⟨(230164777/53687040),(72742921/16777200),21,8,3,7,100303922,4546433,1110487,1000000000,2620000000000,(716835974193/100000000000000),0,0⟩
theorem okp29:Valid p29:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp29:Covers (230164777/53687040) (72742921/16777200):=leaf p29 okp29 (by decide +kernel)
def p30:Plan:=⟨(72742921/16777200),(35665139/8134400),21,8,3,7,100150841,4597460,1265489,1000000000,2620000000000,(39284256479/6250000000000),0,0⟩
theorem okp30:Valid p30:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp30:Covers (72742921/16777200) (35665139/8134400):=leaf p30 okp30 (by decide +kernel)
def p31:Plan:=⟨(35665139/8134400),(19193749/4329600),21,8,3,7,99997760,4648487,1489035,1000000000,2620000000000,(16680356633/3125000000000),0,0⟩
theorem okp31:Valid p31:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp31:Covers (35665139/8134400) (19193749/4329600):=leaf p31 okp31 (by decide +kernel)
def p32:Plan:=⟨(19193749/4329600),(1203075289/268435200),21,8,3,7,99844682,4699513,2093759,1000000000,2620000000000,(189655960501/50000000000000),0,0⟩
theorem okp32:Valid p32:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp32:Covers (19193749/4329600) (1203075289/268435200):=leaf p32 okp32 (by decide +kernel)
def p33:Plan:=⟨(1203075289/268435200),(20268969/4473920),21,8,3,7,99691601,4750540,3529874,1000000000,2620000000000,(224815774919/100000000000000),0,0⟩
theorem okp33:Valid p33:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp33:Covers (1203075289/268435200) (20268969/4473920):=leaf p33 okp33 (by decide +kernel)
def p34:Plan:=⟨(20268969/4473920),(1229200991/268435200),21,8,3,7,99538520,4801567,7661204,1000000000,2620000000000,(103238476713/100000000000000),0,0⟩
theorem okp34:Valid p34:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp34:Covers (20268969/4473920) (1229200991/268435200):=leaf p34 okp34 (by decide +kernel)
theorem covered:Covers (189626839/44739200) (1229200991/268435200):=(join (join coverp28 (join coverp29 coverp30)) (join (join coverp31 coverp32) (join coverp33 coverp34)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P4
