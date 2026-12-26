import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P2
open BinaryQuadSimple6470
def p14:Plan:=⟨(75219143/22369600),(464377709/134217600),21,8,3,7,103059368,3627951,1936693,1000000000,2620000000000,(420224740931/100000000000000),0,0⟩
theorem okp14:Valid p14:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp14:Covers (75219143/22369600) (464377709/134217600):=leaf p14 okp14 (by decide +kernel)
def p15:Plan:=⟨(464377709/134217600),(5968007/1677720),21,8,3,7,102753206,3730005,3138993,1000000000,2620000000000,(129080871267/50000000000000),0,0⟩
theorem okp15:Valid p15:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp15:Covers (464377709/134217600) (5968007/1677720):=leaf p15 okp15 (by decide +kernel)
def p16:Plan:=⟨(5968007/1677720),(163501137/44739200),21,8,3,7,102447047,3832058,3348515,1000000000,2620000000000,(241624146631/100000000000000),0,0⟩
theorem okp16:Valid p16:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp16:Covers (5968007/1677720) (163501137/44739200):=leaf p16 okp16 (by decide +kernel)
def p17:Plan:=⟨(163501137/44739200),(251783131/67108800),21,8,3,7,102140885,3934112,6325013,1000000000,2620000000000,(7982155949/6250000000000),0,0⟩
theorem okp17:Valid p17:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp17:Covers (163501137/44739200) (251783131/67108800):=leaf p17 okp17 (by decide +kernel)
def p18:Plan:=⟨(251783131/67108800),(13602605/3579136),21,8,3,7,101987804,3985139,480998,1000000000,2620000000000,(1678080795133/100000000000000),0,0⟩
theorem okp18:Valid p18:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp18:Covers (251783131/67108800) (13602605/3579136):=leaf p18 okp18 (by decide +kernel)
def p19:Plan:=⟨(13602605/3579136),(46966283/12201600),21,8,3,7,101834726,4036165,506415,1000000000,2620000000000,(796293884477/50000000000000),0,0⟩
theorem okp19:Valid p19:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp19:Covers (13602605/3579136) (46966283/12201600):=leaf p19 okp19 (by decide +kernel)
def p20:Plan:=⟨(46966283/12201600),(1046321077/268435200),21,8,3,7,101681645,4087192,528753,1000000000,2620000000000,(1520087582199/100000000000000),0,0⟩
theorem okp20:Valid p20:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp20:Covers (46966283/12201600) (1046321077/268435200):=leaf p20 okp20 (by decide +kernel)
theorem covered:Covers (75219143/22369600) (1046321077/268435200):=(join (join coverp14 (join coverp15 coverp16)) (join (join coverp17 coverp18) (join coverp19 coverp20)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P2
