import ProximityPrize.SubmissionBinaryLower.BinaryQuadSimpleCertificates6470
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 1700000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P12
open BinaryQuadSimple6470
def p84:Plan:=⟨(120264429/17895680),(908514643/134217600),12,5,1,7,45656302,7097771,246787,1000000000,637000000000,(877643290347/100000000000000),277777778,55555556⟩
theorem okp84:Valid p84:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp84:Covers (120264429/17895680) (908514643/134217600):=leaf p84 okp84 (by decide +kernel)
def p85:Plan:=⟨(908514643/134217600),(153596249/22369600),12,5,1,7,45554248,7199825,8890069,1000000000,637000000000,(24344358167/100000000000000),277777778,55555556⟩
theorem okp85:Valid p85:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp85:Covers (908514643/134217600) (153596249/22369600):=leaf p85 okp85 (by decide +kernel)
def p86:Plan:=⟨(153596249/22369600),(186928069/26843520),12,5,1,7,45452195,7301878,2352214,1000000000,637000000000,(45968595607/50000000000000),277777778,55555556⟩
theorem okp86:Valid p86:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp86:Covers (153596249/22369600) (186928069/26843520):=leaf p86 okp86 (by decide +kernel)
def p87:Plan:=⟨(186928069/26843520),(21538709/3050400),12,5,1,7,45350141,7403932,1354651,1000000000,637000000000,(79758141039/50000000000000),277777778,55555556⟩
theorem okp87:Valid p87:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp87:Covers (186928069/26843520) (21538709/3050400):=leaf p87 okp87 (by decide +kernel)
def p88:Plan:=⟨(21538709/3050400),(320255349/44739200),12,5,1,7,45248088,7505985,950710,1000000000,637000000000,(28389550017/12500000000000),277777778,55555556⟩
theorem okp88:Valid p88:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp88:Covers (21538709/3050400) (320255349/44739200):=leaf p88 okp88 (by decide +kernel)
def p89:Plan:=⟨(320255349/44739200),(486914449/67108800),12,5,1,7,45146034,7608039,896253,1000000000,637000000000,(120364786839/50000000000000),277777778,55555556⟩
theorem okp89:Valid p89:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp89:Covers (320255349/44739200) (486914449/67108800):=leaf p89 okp89 (by decide +kernel)
def p90:Plan:=⟨(486914449/67108800),(986891749/134217600),12,5,1,7,45043981,7710092,854368,1000000000,637000000000,(25138679663/10000000000000),277777778,55555556⟩
theorem okp90:Valid p90:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals first | decide +kernel | (unfold Corners;decide +kernel)
theorem coverp90:Covers (486914449/67108800) (986891749/134217600):=leaf p90 okp90 (by decide +kernel)
theorem covered:Covers (120264429/17895680) (986891749/134217600):=(join (join coverp84 (join coverp85 coverp86)) (join (join coverp87 coverp88) (join coverp89 coverp90)))
end ProximityPrize.SubmissionBinaryLower.BinaryQuadLowBand6470P12
