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
def jMh:Plan:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106286485,8458231,971953871,1000000000,3439285725696,(2192426816437/0x412cb1a8e000000),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem a7:Valid jMh/\yes jMh:=
 ub9 jMh (by decide +kernel) (ub8 jMh ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem jRZ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
 cover_leaf jMh a7.1 a7.2
def jMk:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106147219,8527864,971953871,1000000000,3439285727424,(8763834766693/0x104b2c6a38000000),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem a8:Valid jMk/\yes jMk:=
 ub9 jMk (by decide +kernel) (ub8 jMk ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT0:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
 cover_leaf jMk a8.1 a8.2
theorem jT1:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):=(join jRZ jT0)
def jMl:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,106003859,8599544,971953871,1000000000,3439285727424,(8757789633893/0x104b2c6a38000000),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem a9:Valid jMl/\yes jMl:=
 ub9 jMl (by decide +kernel) (ub8 jMl ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT2:Covers 6 6 7 8 0 (1041/128) (4199/512):=
 cover_leaf jMl a9.1 a9.2
def jMm:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105860499,8671224,968089240,1000000000,3439285727424,(727539340823/97451053720535040),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem ab:Valid jMm/\yes jMm:=
 ub9 jMm (by decide +kernel) (ub8 jMm ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT3:Covers 6 6 7 8 0 (4199/512) (2117/256):=
 cover_leaf jMm ab.1 ab.2
theorem jT4:Covers 6 6 7 8 0 (1041/128) (2117/256):=(join jT2 jT3)
def jMn:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105708947,8747000,968089240,1000000000,3439285727424,(2181051353669/0x40ea5a6b0000000),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem ai:Valid jMn/\yes jMn:=
 ub9 jMn (by decide +kernel) (ub8 jMn ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT5:Covers 6 6 7 8 0 (2117/256) (4271/512):=
 cover_leaf jMn ai.1 ai.2
def jMK:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105557395,8822776,968089240,1000000000,3439285727424,(2179484684869/0x40ea5a6b0000000),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem aj:Valid jMK/\yes jMK:=
 ub9 jMK (by decide +kernel) (ub8 jMK ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT6:Covers 6 6 7 8 0 (4271/512) (1077/128):=
 cover_leaf jMK aj.1 aj.2
theorem jT7:Covers 6 6 7 8 0 (2117/256) (1077/128):=(join jT5 jT6)
def jML:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105399699,8901624,968089240,1000000000,3439285727424,(725951500823/97451053720535040),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem ak:Valid jML/\yes jML:=
 ub9 jML (by decide +kernel) (ub8 jML ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT8:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
 cover_leaf jML ak.1 ak.2
def jMM:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105242003,8980472,964255220,1000000000,3439285727424,(2176224320069/0x40a889b28000000),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem al:Valid jMM/\yes jMM:=
 ub9 jMM (by decide +kernel) (ub8 jMM ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem jT9:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
 cover_leaf jMM al.1 al.2
theorem jTa:Covers 6 6 7 8 0 (1077/128) (4385/512):=(join jT8 jT9)
def jMN:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105069971,9066488,964255220,1000000000,3439285725696,(2174445939269/0x40a889b28000000),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem am:Valid jMN/\yes jMN:=
 ub9 jMN (by decide +kernel) (ub8 jMN ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem jTb:Covers 6 6 7 8 0 (4385/512) (4427/512):=
 cover_leaf jMN am.1 am.2
def jMO:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104897939,9152504,964255220,1000000000,3439285725696,(2172667558469/0x40a889b28000000),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem ao:Valid jMO/\yes jMO:=
 ub9 jMO (by decide +kernel) (ub8 jMO ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem jTj:Covers 6 6 7 8 0 (4427/512) (4469/512):=
 cover_leaf jMO ao.1 ao.2
theorem jTk:Covers 6 6 7 8 0 (4385/512) (4469/512):=(join jTb jTj)
def jMP:Plan:=⟨(4469/512),(89/10),2,10,6,6,7,8,0,104538311,9332318,960451449,1000000000,3439285725696,(8655197715187/0x1019cf7a08000000),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem ap:Valid jMP/\yes jMP:=
 ub9 jMP (by decide +kernel) (ub8 jMP ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem jTl:Covers 6 6 7 8 0 (4469/512) (89/10):=
 cover_leaf jMP ap.1 ap.2
theorem K04:Covers 6 6 7 8 0 (8388598/1048575) (89/10):=(join (join jT1 (join jT4 jT7)) (join jTa (join jTk jTl)))
def jMQ:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99933595,11634676,927521658,1000000000,3525033455552,(0xf462497447/0x1f18fb74a000000),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem aq:Valid jMQ/\yes jMQ:=
 ub9 jMQ (by decide +kernel) (ub8 jMQ ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem jTm:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
 cover_leaf jMQ aq.1 aq.2
def jPh:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99732889,11735029,927521658,1000000000,3525033455552,(0xf42a995fe9/0x1f18fb74a000000),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem av:Valid jPh/\yes jPh:=
 ub9 jPh (by decide +kernel) (ub8 jPh ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem jTn:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
 cover_leaf jPh av.1 av.2
theorem jTv:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):=(join jTm jTn)
def jPi:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99519897,11841525,924001649,1000000000,3525033455552,(348452452501/0xa5397053000000),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem aw:Valid jPi/\yes jPi:=
 ub9 jPi (by decide +kernel) (ub8 jPi ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem jTz:Covers 8 4 10 11 0 (2865/256) (2891/256):=
 cover_leaf jPi aw.1 aw.2
def jPj:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99306905,11948021,924001649,1000000000,3525033455552,(0xf32a46a9bf/0x1efac50f9000000),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem aA:Valid jPj/\yes jPj:=
 ub9 jPj (by decide +kernel) (ub8 jPj ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem jTA:Covers 8 4 10 11 0 (2891/256) (2917/256):=
 cover_leaf jPj aA.1 aA.2
theorem jTB:Covers 8 4 10 11 0 (2865/256) (2917/256):=(join jTz jTA)
def jPk:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99068943,12067002,920508256,1000000000,3525033455552,(347767152739/0xa4998620000000),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem aB:Valid jPk/\yes jPk:=
 ub9 jPk (by decide +kernel) (ub8 jPk ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem jTC:Covers 8 4 10 11 0 (2917/256) (2877/250):=
 cover_leaf jPk aB.1 aB.2
theorem K05:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):=(join jTv (join jTB jTC))
def jPT:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86409772,10637301,1065533751,10000000000,25313333333056,(2458597317419/0x8ee632bbc000000),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem aC:Valid jPT/\yes jPT:=
 ub9 jPT (by decide +kernel) (ub8 jPT ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem jTD:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
 cover_leaf jPT aC.1 aC.2
def jPU:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89810039,10788854,1029490299,1000000000,2809857156096,(6514603187455/0x114217d298000000),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem aD:Valid jPU/\yes jPU:=
 ub9 jPU (by decide +kernel) (ub8 jPU ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem jTE:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
 cover_leaf jPU aD.1 aD.2
theorem jTF:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):=(join jTD jTE)
def jPV:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89631863,10877942,1029490299,1000000000,2809857156096,(6509310023935/0x114217d298000000),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem aF:Valid jPV/\yes jPV:=
 ub9 jPV (by decide +kernel) (ub8 jPV ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem jTG:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
 cover_leaf jPV aF.1 aF.2
def jPW:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89453687,10967030,1025155600,1000000000,2809857156096,(1300803372083/0x36fe5ea80000000),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem aG:Valid jPW/\yes jPW:=
 ub9 jPW (by decide +kernel) (ub8 jPW ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem jTH:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
 cover_leaf jPW aG.1 aG.2
theorem jTI:Covers 8 8 9 10 1 (1317/128) (5355/512):=(join jTG jTH)
def jPX:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89287799,11049974,1025155600,1000000000,2809857156096,(1299817748531/0x36fe5ea80000000),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem aH:Valid jPX/\yes jPX:=
 ub9 jPX (by decide +kernel) (ub8 jPX ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem jTJ:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
 cover_leaf jPX aH.1 aH.2
def jPY:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89121911,11132918,1025155600,1000000000,2809857156096,(1619814057899/0x44bdf6520000000),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem aI:Valid jPY/\yes jPY:=
 ub9 jPY (by decide +kernel) (ub8 jPY ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem jTK:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
 cover_leaf jPY aI.1 aI.2
theorem jTL:Covers 8 8 9 10 1 (5355/512) (1359/128):=(join jTJ jTK)
def jPZ:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100767127,11217910,934642752,10000000000,35203827160320,(32997192217/0xfab0d32000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aJ:Valid jPZ/\yes jPZ:=
 ub9 jPZ (by decide +kernel) (ub8 jPZ ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTM:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
 cover_leaf jPZ aJ.1 aJ.2
def jR7:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100597143,11302902,931068589,10000000000,35203827160320,(350903272409/0xa67cf007000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aK:Valid jR7/\yes jR7:=
 ub9 jR7 (by decide +kernel) (ub8 jR7 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTN:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
 cover_leaf jR7 aK.1 aK.2
theorem jTO:Covers 8 8 9 10 1 (1359/128) (5519/512):=(join jTM jTN)
def jR9:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100412823,11395062,931068589,10000000000,35203827160320,(350617269209/0xa67cf007000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aL:Valid jR9/\yes jR9:=
 ub9 jR9 (by decide +kernel) (ub8 jR9 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTP:Covers 8 8 9 10 1 (5519/512) (1391/128):=
 cover_leaf jR9 aL.1 aL.2
def jRa:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100228503,11487222,931068589,10000000000,35203827160320,(350331266009/0xa67cf007000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aM:Valid jRa/\yes jRa:=
 ub9 jRa (by decide +kernel) (ub8 jRa ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTQ:Covers 8 8 9 10 1 (1391/128) (5609/512):=
 cover_leaf jRa aM.1 aM.2
theorem jTR:Covers 8 8 9 10 1 (5519/512) (5609/512):=(join jTP jTQ)
def jRb:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100031897,11585525,927521658,10000000000,35203827160320,(0xf47d8fcfe9/0x1f18fb74a000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aN:Valid jRb/\yes jRb:=
 ub9 jRb (by decide +kernel) (ub8 jRb ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTS:Covers 8 8 9 10 1 (5609/512) (5657/512):=
 cover_leaf jRb aN.1 aN.2
def jRc:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99835289,11683829,927521658,10000000000,35203827160320,(0xf44702cfe9/0x1f18fb74a000000),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem aO:Valid jRc/\yes jRc:=
 ub9 jRc (by decide +kernel) (ub8 jRc ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem jTT:Covers 8 8 9 10 1 (5657/512) (5705/512):=
 cover_leaf jRc aO.1 aO.2
theorem jTU:Covers 8 8 9 10 1 (5609/512) (5705/512):=(join jTS jTT)
def jRd:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79337884,11801589,1084518776,1000000000,2251333335040,(125550869011/0x8d09b1c0000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aP:Valid jRd/\yes jRd:=
 ub9 jRd (by decide +kernel) (ub8 jRd ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jTV:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
 cover_leaf jRd aP.1 aP.2
def jRe:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79220124,11919349,1079709377,1000000000,2251333335040,(1380155751121/0x608896218000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aQ:Valid jRe/\yes jRe:=
 ub9 jRe (by decide +kernel) (ub8 jRe ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jTW:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
 cover_leaf jRe aQ.1 aQ.2
theorem jTX:Covers 8 8 9 10 1 (5705/512) (1455/128):=(join jTV jTW)
def jRf:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79063452,12076021,1079709377,1000000000,2251333335040,(1378953293521/0x608896218000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aR:Valid jRf/\yes jRf:=
 ub9 jRf (by decide +kernel) (ub8 jRf ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jTY:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
 cover_leaf jRf aR.1 aR.2
def jRg:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78906780,12232693,1074942444,1000000000,2251333335040,(1377750835921/0x601b7ae20000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aS:Valid jRg/\yes jRg:=
 ub9 jRg (by decide +kernel) (ub8 jRg ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jTZ:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
 cover_leaf jRg aS.1 aS.2
theorem jUs:Covers 8 8 9 10 1 (1455/128) (5973/512):=(join jTY jTZ)
def jRh:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78700956,12438517,1065533751,1000000000,2251333335040,(1376171136721/0x5f4421d28000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aT:Valid jRh/\yes jRh:=
 ub9 jRh (by decide +kernel) (ub8 jRh ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jUt:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
 cover_leaf jRh aT.1 aT.2
def jRi:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78495133,12644340,1060890899,1000000000,2251333335040,(2056187691289/0x8e46cc6ac000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem aU:Valid jRi/\yes jRi:=
 ub9 jRi (by decide +kernel) (ub8 jRi ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jUz:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
 cover_leaf jRi aU.1 aU.2
theorem jUV:Covers 8 8 9 10 1 (5973/512) (3087/256):=(join jUt jUz)
def jRj:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95950669,12911604,920508256,1000000000,3139333333504,(6494213199743/0xf6e649300000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem aV:Valid jRj/\yes jRj:=
 ub9 jRj (by decide +kernel) (ub8 jRj ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX0:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
 cover_leaf jRj aV.1 aV.2
def jRk:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95683405,13178868,913600121,1000000000,3139333333504,(6485092815743/0xf50bf1208000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem aW:Valid jRk/\yes jRk:=
 ub9 jRk (by decide +kernel) (ub8 jRk ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX1:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
 cover_leaf jRk aW.1 aW.2
theorem jX2:Covers 8 8 9 10 1 (3087/256) (6435/512):=(join jX0 jX1)
def jRl:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95336269,13526004,906794900,1000000000,3139333333504,(358674051037/0xd8325e50000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem aX:Valid jRl/\yes jRl:=
 ub9 jRl (by decide +kernel) (ub8 jRl ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX3:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
 cover_leaf jRl aX.1 aX.2
def jRm:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94989134,13873139,900090311,1000000000,3139333333504,(358030115727/0xd699271c000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem aY:Valid jRm/\yes jRm:=
 ub9 jRm (by decide +kernel) (ub8 jRm ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX4:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
 cover_leaf jRm aY.1 aY.2
theorem jX5:Covers 8 8 9 10 1 (6435/512) (3387/256):=(join jX3 jX4)
def jRw:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94555982,14306291,893484137,1000000000,3139333333504,(357226618767/0xd505f1a4000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem aZ:Valid jRw/\yes jRw:=
 ub9 jRw (by decide +kernel) (ub8 jRw ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX6:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
 cover_leaf jRw aZ.1 aZ.2
def jRx:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94122831,14739442,886974229,1000000000,3139333333504,(3199510811791/0x76f3d7ef4000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem a_:Valid jRx/\yes jRx:=
 ub9 jRx (by decide +kernel) (ub8 jRx ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX7:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
 cover_leaf jRx a_.1 a_.2
theorem jX8:Covers 8 8 9 10 1 (3387/256) (7197/512):=(join jX6 jX7)
def jRy:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93606735,15255538,877385310,1000000000,3139333333504,(3191093673103/0x75aaa2538000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem b7:Valid jRy/\yes jRy:=
 ub9 jRy (by decide +kernel) (ub8 jRy ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jX9:Covers 8 8 9 10 1 (7197/512) (7449/512):=
 cover_leaf jRy b7.1 b7.2
def jRz:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93090640,15771633,868001501,1000000000,3139333333504,(264546576739/0x9b35f497000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem b9:Valid jRz/\yes jRz:=
 ub9 jRz (by decide +kernel) (ub8 jRz ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jXa:Covers 8 8 9 10 1 (7449/512) (7701/512):=
 cover_leaf jRz b9.1 b9.2
theorem jXb:Covers 8 8 9 10 1 (7197/512) (7701/512):=(join jX9 jXa)
def jRK:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92509008,16353265,855797603,1000000000,3139333333504,(791320472617/0x1cb15ea7b000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem ba:Valid jRK/\yes jRK:=
 ub9 jRK (by decide +kernel) (ub8 jRK ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jXc:Covers 8 8 9 10 1 (7701/512) (7985/512):=
 cover_leaf jRK ba.1 ba.2
def jRL:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91927377,16934896,846867533,1000000000,3139333333504,(349791629233/0xc9e8b134000000),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem be:Valid jRL/\yes jRL:=
 ub9 jRL (by decide +kernel) (ub8 jRL ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem jXd:Covers 8 8 9 10 1 (7985/512) (8269/512):=
 cover_leaf jRL be.1 be.2
theorem jXe:Covers 8 8 9 10 1 (7701/512) (8269/512):=(join jXc jXd)
def jRM:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79471153,17575920,906794900,1000000000,2609111110656,(930307418939/0x30a4eed20000000),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem bf:Valid jRM/\yes jRM:=
 ub9 jRM (by decide +kernel) (ub8 jRM ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem jXg:Covers 8 8 9 10 1 (8269/512) (4291/256):=
 cover_leaf jRM bf.1 bf.2
def jRN:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78830130,18216943,893484137,1000000000,2609111110656,(4636777541545/0xefa6afd88000000),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem bj:Valid jRN/\yes jRN:=
 ub9 jRN (by decide +kernel) (ub8 jRN ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem jXh:Covers 8 8 9 10 1 (4291/256) (8895/512):=
 cover_leaf jRN bj.1 bj.2
theorem jXi:Covers 8 8 9 10 1 (8269/512) (8895/512):=(join jXg jXh)
def jRO:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72527267,18612206,924001649,1000000000,2251333335040,(1311598218055/0x529cb8298000000),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem bl:Valid jRO/\yes jRO:=
 ub9 jRO (by decide +kernel) (ub8 jRO ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem jXj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
 cover_leaf jRO bl.1 bl.2
theorem K06:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):=(join (join (join (join jTF jTI) (join jTL jTO)) (join (join jTR jTU) (join jTX jUs))) (join (join (join jUV jX2) (join jX5 jX8)) (join (join jXb jXe) (join jXi jXj))))
def jRP:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104144279,9529334,956677570,1000000000,3444999999616,(1727848593095/0x3351f7950000000),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem bm:Valid jRP/\yes jRP:=
 ub9 jRP (by decide +kernel) (ub8 jRP ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem jXk:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
 cover_leaf jRP bm.1 bm.2
def jRQ:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103959957,9621495,956677570,1000000000,3444999999616,(8631779583373/0x10099d5e90000000),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem bo:Valid jRQ/\yes jRQ:=
 ub9 jRQ (by decide +kernel) (ub8 jRQ ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem jXl:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
 cover_leaf jRQ bo.1 bo.2
theorem jXn:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):=(join jXk jXl)
def jRR:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103763349,9719799,952933232,1000000000,3444999999616,(477967112147/0xe3326dc0000000),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem bq:Valid jRR/\yes jRR:=
 ub9 jRR (by decide +kernel) (ub8 jRR ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem jXo:Covers 6 6 8 9 0 (2349/256) (2373/256):=
 cover_leaf jRR bq.1 bq.2
def jRS:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103566741,9818103,952933232,1000000000,3444999999616,(477533591507/0xe3326dc0000000),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem bt:Valid jRS/\yes jRS:=
 ub9 jRS (by decide +kernel) (ub8 jRS ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem jXp:Covers 6 6 8 9 0 (2373/256) (2397/256):=
 cover_leaf jRS bt.1 bt.2
theorem jXq:Covers 6 6 8 9 0 (2349/256) (2397/256):=(join jXo jXp)
def jRT:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103280021,9961463,952933232,1000000000,3444999999616,(476901373907/0xe3326dc0000000),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem bu:Valid jRT/\yes jRT:=
 ub9 jRT (by decide +kernel) (ub8 jRT ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem jXr:Covers 6 6 8 9 0 (2397/256) (19/2):=
 cover_leaf jRT bu.1 bu.2
theorem K07:Covers 6 6 8 9 0 (9437173/1048575) (19/2):=(join jXn (join jXq jXr))
def jRU:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102036889,10583029,941874037,1000000000,3524571430400,(2838490356527/0x5435c92f8000000),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem bx:Valid jRU/\yes jRU:=
 ub9 jRU (by decide +kernel) (ub8 jRU ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem jXs:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
 cover_leaf jRU bx.1 bx.2
def jRV:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101842327,10680310,941874037,1000000000,3524571430400,(708992718977/94812144981245952),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem bA:Valid jRV/\yes jRV:=
 ub9 jRV (by decide +kernel) (ub8 jRV ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem jXt:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
 cover_leaf jRV bA.1 bA.2
theorem jXu:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):=(join jXs jXt)
def jRW:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101645719,10778614,938244461,1000000000,3524571430400,(3011620715/402472073428992),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem bB:Valid jRW/\yes jRW:=
 ub9 jRW (by decide +kernel) (ub8 jRW ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem jXv:Covers 8 4 8 10 0 (5215/512) (5263/512):=
 cover_leaf jRW bB.1 bB.2
def jRX:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101449111,10876918,938244461,1000000000,3524571430400,(33098594713/0xfba8226a80000),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem bC:Valid jRX/\yes jRX:=
 ub9 jRX (by decide +kernel) (ub8 jRX ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem jXw:Covers 8 4 8 10 0 (5263/512) (5311/512):=
 cover_leaf jRX bC.1 bC.2
theorem jXx:Covers 8 4 8 10 0 (5215/512) (5311/512):=(join jXv jXw)
def jRY:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101182871,11010038,938244461,1000000000,3524571430400,(33059008153/0xfba8226a80000),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem bD:Valid jRY/\yes jRY:=
 ub9 jRY (by decide +kernel) (ub8 jRY ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem jXy:Covers 8 4 8 10 0 (5311/512) (21/2):=
 cover_leaf jRY bD.1 bD.2
theorem K08:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join jXu (join jXx jXy))
