import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (localWeight)
open up4 (Model)
open ukM (A mult mult_le)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def jXz:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,9,10,0,102036889,10583029,941874037,1000000000,3524571428608,(2838490356527/0x5435c92f8000000),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem a7:Valid jXz/\yes jXz:=
 ub9 jXz (by decide +kernel) (ub8 jXz ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem j_1:Covers 8 4 9 10 0 (10485748/1048575) (10837021601/1073740800):=
 cover_leaf jXz a7.1 a7.2
def jXA:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,9,10,0,101842327,10680310,941874037,1000000000,3524571430400,(708992718977/94812144981245952),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem a8:Valid jXA/\yes jXA:=
 ub9 jXA (by decide +kernel) (ub8 jXA ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_2:Covers 8 4 9 10 0 (10837021601/1073740800) (5215/512):=
 cover_leaf jXA a8.1 a8.2
theorem j_3:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):=(join j_1 j_2)
def jXB:Plan:=⟨(5215/512),(5263/512),2,10,8,4,9,10,0,101645719,10778614,938244461,1000000000,3524571430400,(3011620715/402472073428992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem a9:Valid jXB/\yes jXB:=
 ub9 jXB (by decide +kernel) (ub8 jXB ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_4:Covers 8 4 9 10 0 (5215/512) (5263/512):=
 cover_leaf jXB a9.1 a9.2
def jXC:Plan:=⟨(5263/512),(5311/512),2,10,8,4,9,10,0,101449111,10876918,938244461,1000000000,3524571430400,(33098594713/0xfba8226a80000),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem ab:Valid jXC/\yes jXC:=
 ub9 jXC (by decide +kernel) (ub8 jXC ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_5:Covers 8 4 9 10 0 (5263/512) (5311/512):=
 cover_leaf jXC ab.1 ab.2
theorem j_6:Covers 8 4 9 10 0 (5215/512) (5311/512):=(join j_4 j_5)
def jXD:Plan:=⟨(5311/512),(10717/1024),2,10,8,4,9,10,0,101254551,10974198,938244461,1000000000,3524571430400,(33069666073/0xfba8226a80000),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem ai:Valid jXD/\yes jXD:=
 ub9 jXD (by decide +kernel) (ub8 jXD ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_7:Covers 8 4 9 10 0 (5311/512) (10717/1024):=
 cover_leaf jXD ai.1 ai.2
def jXE:Plan:=⟨(10717/1024),(2703/256),2,10,8,4,9,10,0,101059991,11071478,934642752,1000000000,3524571430400,(33040737433/0xfab0d32000000),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem aj:Valid jXE/\yes jXE:=
 ub9 jXE (by decide +kernel) (ub8 jXE ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_8:Covers 8 4 9 10 0 (10717/1024) (2703/256):=
 cover_leaf jXE aj.1 aj.2
theorem j_9:Covers 8 4 9 10 0 (5311/512) (2703/256):=(join j_7 j_8)
def jXF:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100763441,11219753,934642752,1000000000,3524571430400,(263973153239/0x7d586990000000),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem ak:Valid jXF/\yes jXF:=
 ub9 jXF (by decide +kernel) (ub8 jXF ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem j_a:Covers 8 4 9 10 0 (2703/256) (107/10):=
 cover_leaf jXF ak.1 ak.2
theorem kZz:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join j_3 j_6) (join j_9 j_a))
def jXG:Plan:=⟨(9437173/1048575),(9742309301/1073740800),2,10,6,4,8,9,0,104174999,9513974,956677570,1000000000,3480769238208,(1728097369799/0x3351f7950000000),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem al:Valid jXG/\yes jXG:=
 ub9 jXG (by decide +kernel) (ub8 jXG ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem j_b:Covers 6 4 8 9 0 (9437173/1048575) (9742309301/1073740800):=
 cover_leaf jXG al.1 al.2
def jXI:Plan:=⟨(9742309301/1073740800),(4683/512),2,10,6,4,8,9,0,104021397,9590775,956677570,1000000000,3521658249920,(8634267350413/0x10099d5e90000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem am:Valid jXI/\yes jXI:=
 ub9 jXI (by decide +kernel) (ub8 jXI ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_c:Covers 6 4 8 9 0 (9742309301/1073740800) (4683/512):=
 cover_leaf jXI am.1 am.2
theorem j_d:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):=(join j_b j_c)
def jXJ:Plan:=⟨(4683/512),(9443/1024),2,10,6,4,8,9,0,103863701,9669623,956677570,1000000000,3521658249920,(8627882081677/0x10099d5e90000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem ao:Valid jXJ/\yes jXJ:=
 ub9 jXJ (by decide +kernel) (ub8 jXJ ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_e:Covers 6 4 8 9 0 (4683/512) (9443/1024):=
 cover_leaf jXJ ao.1 ao.2
def jXQ:Plan:=⟨(9443/1024),(595/64),2,10,6,4,8,9,0,103706005,9748471,952933232,1000000000,3521658249920,(477840668627/0xe3326dc0000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem ap:Valid jXQ/\yes jXQ:=
 ub9 jXQ (by decide +kernel) (ub8 jXQ ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_f:Covers 6 4 8 9 0 (9443/1024) (595/64):=
 cover_leaf jXQ ap.1 ap.2
theorem j_g:Covers 6 4 8 9 0 (4683/512) (595/64):=(join j_e j_f)
def jXS:Plan:=⟨(595/64),(4801/512),2,10,6,4,8,9,0,103538069,9832439,952933232,1000000000,3521658249920,(477470369747/0xe3326dc0000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem aq:Valid jXS/\yes jXS:=
 ub9 jXS (by decide +kernel) (ub8 jXS ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_h:Covers 6 4 8 9 0 (595/64) (4801/512):=
 cover_leaf jXS aq.1 aq.2
def jXT:Plan:=⟨(4801/512),(2421/256),2,10,6,4,8,9,0,103370133,9916407,952933232,1000000000,3521658249920,(28064710051/0xd5d51c0000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem av:Valid jXT/\yes jXT:=
 ub9 jXT (by decide +kernel) (ub8 jXT ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_i:Covers 6 4 8 9 0 (4801/512) (2421/256):=
 cover_leaf jXT av.1 av.2
theorem j_j:Covers 6 4 8 9 0 (595/64) (2421/256):=(join j_h j_i)
def jXU:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103263243,9969852,949218090,1000000000,3521658249920,(476864378417/0xe24faca8000000),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem aw:Valid jXU/\yes jXU:=
 ub9 jXU (by decide +kernel) (ub8 jXU ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem j_k:Covers 6 4 8 9 0 (2421/256) (2377/250):=
 cover_leaf jXU aw.1 aw.2
theorem kZA:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):=(join (join j_d j_g) (join j_j j_k))
def jXV:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,6,8,0,106304917,8449015,971953871,1000000000,3458333336896,(2192621124277/0x412cb1a8e000000),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem aA:Valid jXV/\yes jXV:=
 ub9 jXV (by decide +kernel) (ub8 jXV ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem j_l:Covers 6 4 6 8 0 (8388598/1048575) (8651791301/1073740800):=
 cover_leaf jXV aA.1 aA.2
def jXW:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,6,8,0,106184083,8509432,971953871,1000000000,3458333338368,(8765389229413/0x104b2c6a38000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aB:Valid jXW/\yes jXW:=
 ub9 jXW (by decide +kernel) (ub8 jXW ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_m:Covers 6 4 6 8 0 (8651791301/1073740800) (4155/512):=
 cover_leaf jXW aB.1 aB.2
theorem j_n:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):=(join j_l j_m)
def jXX:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,6,8,0,106063251,8569848,971953871,1000000000,3458333338368,(973366005117/0x1cf76b678000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aC:Valid jXX/\yes jXX:=
 ub9 jXX (by decide +kernel) (ub8 jXX ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_o:Covers 6 4 6 8 0 (4155/512) (8369/1024):=
 cover_leaf jXX aC.1 aC.2
def jXY:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,6,8,0,105942419,8630264,971953871,1000000000,3458333338368,(8755198862693/0x104b2c6a38000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aD:Valid jXY/\yes jXY:=
 ub9 jXY (by decide +kernel) (ub8 jXY ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_p:Covers 6 4 6 8 0 (8369/1024) (2107/256):=
 cover_leaf jXY aD.1 aD.2
theorem j_q:Covers 6 4 6 8 0 (4155/512) (2107/256):=(join j_o j_p)
def jXZ:Plan:=⟨(2107/256),(4245/512),2,10,6,4,6,8,0,105815443,8693752,968089240,1000000000,3458333338368,(2182152256069/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aF:Valid jXZ/\yes jXZ:=
 ub9 jXZ (by decide +kernel) (ub8 jXZ ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_r:Covers 6 4 6 8 0 (2107/256) (4245/512):=
 cover_leaf jXZ aF.1 aF.2
def jYf:Plan:=⟨(4245/512),(1069/128),2,10,6,4,6,8,0,105688467,8757240,968089240,1000000000,3458333338368,(242315515741/0x7367bd30000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aG:Valid jYf/\yes jYf:=
 ub9 jYf (by decide +kernel) (ub8 jYf ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_s:Covers 6 4 6 8 0 (4245/512) (1069/128):=
 cover_leaf jYf aG.1 aG.2
theorem j_t:Covers 6 4 6 8 0 (2107/256) (1069/128):=(join j_r j_s)
def jYg:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,6,8,0,105555347,8823800,968089240,1000000000,3458333338368,(2179463513669/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aH:Valid jYg/\yes jYg:=
 ub9 jYg (by decide +kernel) (ub8 jYg ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_u:Covers 6 4 6 8 0 (1069/128) (8617/1024):=
 cover_leaf jYg aH.1 aH.2
def jYq:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,6,8,0,105422227,8890360,968089240,1000000000,3458333338368,(2178087385669/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aI:Valid jYq/\yes jYq:=
 ub9 jYq (by decide +kernel) (ub8 jYq ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_v:Covers 6 4 6 8 0 (8617/1024) (4341/512):=
 cover_leaf jYq aI.1 aI.2
theorem j_w:Covers 6 4 6 8 0 (1069/128) (4341/512):=(join j_u j_v)
def jYt:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105377171,8912888,968089240,1000000000,3458333338368,(2177621619269/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem aJ:Valid jYt/\yes jYt:=
 ub9 jYt (by decide +kernel) (ub8 jYt ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_x:Covers 6 4 6 8 0 (4341/512) (17/2):=
 cover_leaf jYt aJ.1 aJ.2
theorem kZB:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join j_n j_q) (join j_t (join j_w j_x)))
def jYS:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,7,8,0,106304917,8449015,971953871,1000000000,3458333336896,(2192621124277/0x412cb1a8e000000),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem aK:Valid jYS/\yes jYS:=
 ub9 jYS (by decide +kernel) (ub8 jYS ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem j_y:Covers 6 4 7 8 0 (8388598/1048575) (8651791301/1073740800):=
 cover_leaf jYS aK.1 aK.2
def jZ3:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,7,8,0,106184083,8509432,971953871,1000000000,3458333338368,(8765389229413/0x104b2c6a38000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aL:Valid jZ3/\yes jZ3:=
 ub9 jZ3 (by decide +kernel) (ub8 jZ3 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_z:Covers 6 4 7 8 0 (8651791301/1073740800) (4155/512):=
 cover_leaf jZ3 aL.1 aL.2
theorem j_A:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):=(join j_y j_z)
def jZ4:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,7,8,0,106063251,8569848,971953871,1000000000,3458333338368,(973366005117/0x1cf76b678000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aM:Valid jZ4/\yes jZ4:=
 ub9 jZ4 (by decide +kernel) (ub8 jZ4 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_B:Covers 6 4 7 8 0 (4155/512) (8369/1024):=
 cover_leaf jZ4 aM.1 aM.2
def jZ5:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,7,8,0,105942419,8630264,971953871,1000000000,3458333338368,(8755198862693/0x104b2c6a38000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aN:Valid jZ5/\yes jZ5:=
 ub9 jZ5 (by decide +kernel) (ub8 jZ5 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_C:Covers 6 4 7 8 0 (8369/1024) (2107/256):=
 cover_leaf jZ5 aN.1 aN.2
theorem j_D:Covers 6 4 7 8 0 (4155/512) (2107/256):=(join j_B j_C)
def jZ6:Plan:=⟨(2107/256),(4245/512),2,10,6,4,7,8,0,105815443,8693752,968089240,1000000000,3458333338368,(2182152256069/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aO:Valid jZ6/\yes jZ6:=
 ub9 jZ6 (by decide +kernel) (ub8 jZ6 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_E:Covers 6 4 7 8 0 (2107/256) (4245/512):=
 cover_leaf jZ6 aO.1 aO.2
def jZ7:Plan:=⟨(4245/512),(1069/128),2,10,6,4,7,8,0,105688467,8757240,968089240,1000000000,3458333338368,(242315515741/0x7367bd30000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aP:Valid jZ7/\yes jZ7:=
 ub9 jZ7 (by decide +kernel) (ub8 jZ7 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_F:Covers 6 4 7 8 0 (4245/512) (1069/128):=
 cover_leaf jZ7 aP.1 aP.2
theorem j_G:Covers 6 4 7 8 0 (2107/256) (1069/128):=(join j_E j_F)
def jZ8:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,7,8,0,105555347,8823800,968089240,1000000000,3458333338368,(2179463513669/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aQ:Valid jZ8/\yes jZ8:=
 ub9 jZ8 (by decide +kernel) (ub8 jZ8 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_H:Covers 6 4 7 8 0 (1069/128) (8617/1024):=
 cover_leaf jZ8 aQ.1 aQ.2
def jZ9:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,7,8,0,105422227,8890360,968089240,1000000000,3458333338368,(2178087385669/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aR:Valid jZ9/\yes jZ9:=
 ub9 jZ9 (by decide +kernel) (ub8 jZ9 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_I:Covers 6 4 7 8 0 (8617/1024) (4341/512):=
 cover_leaf jZ9 aR.1 aR.2
theorem j_J:Covers 6 4 7 8 0 (1069/128) (4341/512):=(join j_H j_I)
def jZa:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105377171,8912888,968089240,1000000000,3458333338368,(2177621619269/0x40ea5a6b0000000),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem aS:Valid jZa/\yes jZa:=
 ub9 jZa (by decide +kernel) (ub8 jZa ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem j_K:Covers 6 4 7 8 0 (4341/512) (17/2):=
 cover_leaf jZa aS.1 aS.2
theorem kZC:Covers 6 4 7 8 0 (8388598/1048575) (17/2):=(join (join j_A j_D) (join j_G (join j_J j_K)))
def jZd:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,10,12,0,97791389,12705779,913600121,1000000000,3526000000000,(4141036269605/0x7a85f8904000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem aT:Valid jZd/\yes jZd:=
 ub9 jZd (by decide +kernel) (ub8 jZd ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_L:Covers 10 6 10 12 0 (12582898/1048575) (1626339697/134217600):=
 cover_leaf jZd aT.1 aT.2
def jZw:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,10,12,0,97545627,12828660,913600121,1000000000,3526000000000,(8273307314599/0xf50bf1208000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem aU:Valid jZw/\yes jZw:=
 ub9 jZw (by decide +kernel) (ub8 jZw ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_M:Covers 10 6 10 12 0 (1626339697/134217600) (783/64):=
 cover_leaf jZw aU.1 aU.2
theorem j_N:Covers 10 6 10 12 0 (12582898/1048575) (783/64):=(join j_L j_M)
def jZx:Plan:=⟨(783/64),(12649/1024),2,10,10,6,10,12,0,97297819,12952564,910184790,1000000000,3526000000000,(15271606255/0x73bc694000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem aV:Valid jZx/\yes jZx:=
 ub9 jZx (by decide +kernel) (ub8 jZx ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_O:Covers 10 6 10 12 0 (783/64) (12649/1024):=
 cover_leaf jZx aV.1 aV.2
def jZy:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,10,12,0,97050011,13076468,910184790,1000000000,3526000000000,(686501284099/91622200930467840),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem aW:Valid jZy/\yes jZy:=
 ub9 jZy (by decide +kernel) (ub8 jZy ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_P:Covers 10 6 10 12 0 (12649/1024) (6385/512):=
 cover_leaf jZy aW.1 aW.2
theorem j_Q:Covers 10 6 10 12 0 (783/64) (6385/512):=(join j_O j_P)
def jZz:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,96988571,13107188,910184790,1000000000,3526000000000,(686322524419/91622200930467840),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem aX:Valid jZz/\yes jZz:=
 ub9 jZz (by decide +kernel) (ub8 jZz ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_R:Covers 10 6 10 12 0 (6385/512) (25/2):=
 cover_leaf jZz aX.1 aX.2
theorem kZD:Covers 10 6 10 12 0 (12582898/1048575) (25/2):=(join j_N (join j_Q j_R))
def jZA:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,11,12,0,97791389,12705779,913600121,1000000000,3526000000000,(4141036269605/0x7a85f8904000000),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem aY:Valid jZA/\yes jZA:=
 ub9 jZA (by decide +kernel) (ub8 jZA ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem j_S:Covers 10 6 11 12 0 (12582898/1048575) (1626339697/134217600):=
 cover_leaf jZA aY.1 aY.2
def jZB:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,11,12,0,97545627,12828660,913600121,1000000000,3526000000000,(8273307314599/0xf50bf1208000000),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem aZ:Valid jZB/\yes jZB:=
 ub9 jZB (by decide +kernel) (ub8 jZB ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem j_T:Covers 10 6 11 12 0 (1626339697/134217600) (783/64):=
 cover_leaf jZB aZ.1 aZ.2
theorem j_U:Covers 10 6 11 12 0 (12582898/1048575) (783/64):=(join j_S j_T)
def jZC:Plan:=⟨(783/64),(12649/1024),2,10,10,6,11,12,0,97297819,12952564,910184790,1000000000,3526000000000,(15271606255/0x73bc694000000),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem a_:Valid jZC/\yes jZC:=
 ub9 jZC (by decide +kernel) (ub8 jZC ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem j_V:Covers 10 6 11 12 0 (783/64) (12649/1024):=
 cover_leaf jZC a_.1 a_.2
def jZD:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,11,12,0,97050011,13076468,910184790,1000000000,3526000000000,(686501284099/91622200930467840),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem b7:Valid jZD/\yes jZD:=
 ub9 jZD (by decide +kernel) (ub8 jZD ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem j_W:Covers 10 6 11 12 0 (12649/1024) (6385/512):=
 cover_leaf jZD b7.1 b7.2
theorem j_X:Covers 10 6 11 12 0 (783/64) (6385/512):=(join j_V j_W)
def jZE:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,96988571,13107188,910184790,1000000000,3526000000000,(686322524419/91622200930467840),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem b9:Valid jZE/\yes jZE:=
 ub9 jZE (by decide +kernel) (ub8 jZE ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem j_Y:Covers 10 6 11 12 0 (6385/512) (25/2):=
 cover_leaf jZE b9.1 b9.2
theorem kZE:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join j_U (join j_X j_Y))
def jZF:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,10,12,1,97791389,12705779,913600121,1000000000,3526000000000,(4141036269605/0x7a85f8904000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem ba:Valid jZF/\yes jZF:=
 ub9 jZF (by decide +kernel) (ub8 jZF ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem j_Z:Covers 10 8 10 12 1 (12582898/1048575) (1626339697/134217600):=
 cover_leaf jZF ba.1 ba.2
def jZG:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,10,12,1,97545627,12828660,913600121,1000000000,3526000000000,(8273307314599/0xf50bf1208000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem be:Valid jZG/\yes jZG:=
 ub9 jZG (by decide +kernel) (ub8 jZG ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem x00:Covers 10 8 10 12 1 (1626339697/134217600) (783/64):=
 cover_leaf jZG be.1 be.2
theorem x01:Covers 10 8 10 12 1 (12582898/1048575) (783/64):=(join j_Z x00)
def jZH:Plan:=⟨(783/64),(12649/1024),2,10,10,8,10,12,1,97297819,12952564,910184790,1000000000,3526000000000,(15271606255/0x73bc694000000),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem bf:Valid jZH/\yes jZH:=
 ub9 jZH (by decide +kernel) (ub8 jZH ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem x02:Covers 10 8 10 12 1 (783/64) (12649/1024):=
 cover_leaf jZH bf.1 bf.2
def jZI:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,10,12,1,97050011,13076468,910184790,1000000000,3526000000000,(686501284099/91622200930467840),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem bj:Valid jZI/\yes jZI:=
 ub9 jZI (by decide +kernel) (ub8 jZI ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem x03:Covers 10 8 10 12 1 (12649/1024) (6385/512):=
 cover_leaf jZI bj.1 bj.2
theorem x04:Covers 10 8 10 12 1 (783/64) (6385/512):=(join x02 x03)
def j_0:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,96988571,13107188,910184790,1000000000,3526000000000,(686322524419/91622200930467840),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem bl:Valid j_0/\yes j_0:=
 ub9 j_0 (by decide +kernel) (ub8 j_0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem x05:Covers 10 8 10 12 1 (6385/512) (25/2):=
 cover_leaf j_0 bl.1 bl.2
theorem kZF:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join x01 (join x04 x05))
