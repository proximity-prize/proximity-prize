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
def uAH8:Plan:=⟨(8388598/1048575),(2165307119/268435200),2,10,6,6,7,8,0,106293045,8458231,972135407,1000000000,3439285725696,(730831990379/97858354226921472),⟨237475198,42534722,67336310,0,427636558,427636558,0,3100198⟩⟩
private theorem uBGR : Valid uAH8 /\ Priced uAH8 :=
  ub9 uAH8 (by decide +kernel) (ub8 uAH8 ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem uDQJ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
  cover_leaf uAH8 uBGR.1 uBGR.2
def uAH9:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106153779,8527864,972135407,1000000000,3439285727424,(2921370461831/391433416907685888),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGS : Valid uAH9 /\ Priced uAH9 :=
  ub9 uAH9 (by decide +kernel) (ub8 uAH9 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQK:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
  cover_leaf uAH9 uBGS.1 uBGS.2
theorem uDQI:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):= (join uDQJ uDQK)
def uAIA:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,106010419,8599544,972135407,1000000000,3439285727424,(8758066252693/1174300250723057664),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGT : Valid uAIA /\ Priced uAIA :=
  ub9 uAIA (by decide +kernel) (ub8 uAIA ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQM:Covers 6 6 7 8 0 (1041/128) (4199/512):=
  cover_leaf uAIA uBGT.1 uBGT.2
def uAIB:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105867059,8671224,968270054,1000000000,3439285727424,(2182685836469/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGU : Valid uAIB /\ Priced uAIB :=
  ub9 uAIB (by decide +kernel) (ub8 uAIB ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQN:Covers 6 6 7 8 0 (4199/512) (2117/256):=
  cover_leaf uAIB uBGU.1 uBGU.2
theorem uDQL:Covers 6 6 7 8 0 (1041/128) (2117/256):= (join uDQM uDQN)
def uAIC:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105715507,8747000,968270054,1000000000,3439285727424,(2181119167669/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGV : Valid uAIC /\ Priced uAIC :=
  ub9 uAIC (by decide +kernel) (ub8 uAIC ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQP:Covers 6 6 7 8 0 (2117/256) (4271/512):=
  cover_leaf uAIC uBGV.1 uBGV.2
def uAID:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105563955,8822776,968270054,1000000000,3439285727424,(726517499623/97469255053737984),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGW : Valid uAID /\ Priced uAID :=
  ub9 uAID (by decide +kernel) (ub8 uAID ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQQ:Covers 6 6 7 8 0 (4271/512) (1077/128):=
  cover_leaf uAID uBGW.1 uBGW.2
theorem uDQO:Covers 6 6 7 8 0 (2117/256) (1077/128):= (join uDQP uDQQ)
def uAIE:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105406259,8901624,968270054,1000000000,3439285727424,(2177922316469/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGX : Valid uAIE /\ Priced uAIE :=
  ub9 uAIE (by decide +kernel) (ub8 uAIE ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQS:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
  cover_leaf uAIE uBGX.1 uBGX.2
def uAIF:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105248563,8980472,964435318,1000000000,3439285727424,(2176292134069/291249713666064384),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGY : Valid uAIF /\ Priced uAIF :=
  ub9 uAIF (by decide +kernel) (ub8 uAIF ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQT:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
  cover_leaf uAIF uBGY.1 uBGY.2
theorem uDQR:Covers 6 6 7 8 0 (1077/128) (4385/512):= (join uDQS uDQT)
def uAIG:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105076531,9066488,964435318,1000000000,3439285725696,(197683068479/26477246696914944),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGZ : Valid uAIG /\ Priced uAIG :=
  ub9 uAIG (by decide +kernel) (ub8 uAIG ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQV:Covers 6 6 7 8 0 (4385/512) (4427/512):=
  cover_leaf uAIG uBGZ.1 uBGZ.2
def uAIH:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104904499,9152504,964435318,1000000000,3439285725696,(2172735372469/291249713666064384),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGa : Valid uAIH /\ Priced uAIH :=
  ub9 uAIH (by decide +kernel) (ub8 uAIH ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQW:Covers 6 6 7 8 0 (4427/512) (4469/512):=
  cover_leaf uAIH uBGa.1 uBGa.2
theorem uDQU:Covers 6 6 7 8 0 (4385/512) (4469/512):= (join uDQV uDQW)
def uAII:Plan:=⟨(4469/512),(89/10),2,10,6,6,7,8,0,104544871,9332318,960630837,1000000000,3439285725696,(8655463336147/1160403195499905024),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGb : Valid uAII /\ Priced uAII :=
  ub9 uAII (by decide +kernel) (ub8 uAII ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQX:Covers 6 6 7 8 0 (4469/512) (89/10):=
  cover_leaf uAII uBGb.1 uBGb.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join uDQI (join uDQL uDQO)) (join uDQR (join uDQU uDQX)))
def uAJN:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99940155,11634676,927694895,1000000000,3525033455552,(349883846029/46692412906536960),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHg : Valid uAJN /\ Priced uAJN :=
  ub9 uAJN (by decide +kernel) (ub8 uAJN ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR5:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
  cover_leaf uAJN uBHg.1 uBHg.2
def uAJO:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99739449,11735029,927694895,1000000000,3525033455552,(116524139073/15564137635512320),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHh : Valid uAJO /\ Priced uAJO :=
  ub9 uAJO (by decide +kernel) (ub8 uAJO ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR6:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
  cover_leaf uAJO uBHh.1 uBHh.2
theorem uDR4:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):= (join uDR5 uDR6)
def uAJP:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99526457,11841525,924174229,1000000000,3525033455552,(1045387264543/139545635954098176),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHi : Valid uAJP /\ Priced uAJP :=
  ub9 uAJP (by decide +kernel) (ub8 uAJP ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR8:Covers 8 4 10 11 0 (2865/256) (2891/256):=
  cover_leaf uAJP uBHi.1 uBHi.2
def uAJQ:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99313465,11948021,924174229,1000000000,3525033455552,(94946930365/12685966904918016),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHj : Valid uAJQ /\ Priced uAJQ :=
  ub9 uAJQ (by decide +kernel) (ub8 uAJQ ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR9:Covers 8 4 10 11 0 (2891/256) (2917/256):=
  cover_leaf uAJQ uBHj.1 uBHj.2
theorem uDR7:Covers 8 4 10 11 0 (2865/256) (2917/256):= (join uDR8 uDR9)
def uAJR:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99075503,12067002,920680183,1000000000,3525033455552,(1043331365257/139018052673994752),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHk : Valid uAJR /\ Priced uAJR :=
  ub9 uAJR (by decide +kernel) (ub8 uAJR ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDSA:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  cover_leaf uAJR uBHk.1 uBHk.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join uDR4 (join uDR7 uDSA))
def uAJg:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86414972,10637301,1065732765,10000000000,25313333333056,(2458669165819/643681036680560640),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem uBHz : Valid uAJg /\ Priced uAJg :=
  ub9 uAJg (by decide +kernel) (ub8 uAJg ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem uDSS:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
  cover_leaf uAJg uBHz.1 uBHz.2
def uAJh:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89815959,10788854,1029682581,1000000000,2809857156096,(6514779055855/1243814909246963712),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBH0 : Valid uAJh /\ Priced uAJh :=
  ub9 uAJh (by decide +kernel) (ub8 uAJh ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDST:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
  cover_leaf uAJh uBH0.1 uBH0.2
theorem uDSR:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):= (join uDSS uDST)
def uAJt:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89637783,10877942,1029682581,1000000000,2809857156096,(6509485892335/1243814909246963712),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIC : Valid uAJt /\ Priced uAJt :=
  ub9 uAJt (by decide +kernel) (ub8 uAJt ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSl:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
  cover_leaf uAJt uBIC.1 uBIC.2
def uAJu:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89459607,10967030,1025347073,1000000000,2809857156096,(6504192728815/1238577790945591296),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBID : Valid uAJu /\ Priced uAJu :=
  ub9 uAJu (by decide +kernel) (ub8 uAJu ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSm:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
  cover_leaf uAJu uBID.1 uBID.2
theorem uDSk:Covers 8 8 9 10 1 (1317/128) (5355/512):= (join uDSl uDSm)
def uAJv:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89293719,11049974,1025347073,1000000000,2809857156096,(6499264611055/1238577790945591296),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIE : Valid uAJv /\ Priced uAJv :=
  ub9 uAJv (by decide +kernel) (ub8 uAJv ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSo:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
  cover_leaf uAJv uBIE.1 uBIE.2
def uAJw:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89127831,11132918,1025347073,1000000000,2809857156096,(1619857010459/309644447736397824),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIF : Valid uAJw /\ Priced uAJw :=
  ub9 uAJw (by decide +kernel) (ub8 uAJw ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSp:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
  cover_leaf uAJw uBIF.1 uBIF.2
theorem uDSn:Covers 8 8 9 10 1 (5355/512) (1359/128):= (join uDSo uDSp)
def uAJx:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100773687,11217910,934817319,10000000000,35203827160320,(32998167607/4411021522894848),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIG : Valid uAJx /\ Priced uAJx :=
  ub9 uAJx (by decide +kernel) (ub8 uAJx ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSr:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
  cover_leaf uAJx uBIG.1 uBIG.2
def uAJy:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100603703,11302902,931242489,10000000000,35203827160320,(1052740354027/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIH : Valid uAJy /\ Priced uAJy :=
  ub9 uAJy (by decide +kernel) (ub8 uAJy ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSs:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
  cover_leaf uAJy uBIH.1 uBIH.2
theorem uDSq:Covers 8 8 9 10 1 (1359/128) (5519/512):= (join uDSr uDSs)
def uAJz:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100419383,11395062,931242489,10000000000,35203827160320,(1051882344427/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBII : Valid uAJz /\ Priced uAJz :=
  ub9 uAJz (by decide +kernel) (ub8 uAJz ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSu:Covers 8 8 9 10 1 (5519/512) (1391/128):=
  cover_leaf uAJz uBII.1 uBII.2
def uAJ0:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100235063,11487222,931242489,10000000000,35203827160320,(1051024334827/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIJ : Valid uAJ0 /\ Priced uAJ0 :=
  ub9 uAJ0 (by decide +kernel) (ub8 uAJ0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSv:Covers 8 8 9 10 1 (1391/128) (5609/512):=
  cover_leaf uAJ0 uBIJ.1 uBIJ.2
theorem uDSt:Covers 8 8 9 10 1 (5519/512) (5609/512):= (join uDSu uDSv)
def uAJ1:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100038457,11585525,927694895,10000000000,35203827160320,(1050109133897/140077238719610880),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIK : Valid uAJ1 /\ Priced uAJ1 :=
  ub9 uAJ1 (by decide +kernel) (ub8 uAJ1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSx:Covers 8 8 9 10 1 (5609/512) (5657/512):=
  cover_leaf uAJ1 uBIK.1 uBIK.2
def uAJ2:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99841849,11683829,927694895,10000000000,35203827160320,(1049193923657/140077238719610880),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIL : Valid uAJ2 /\ Priced uAJ2 :=
  ub9 uAJ2 (by decide +kernel) (ub8 uAJ2 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSy:Covers 8 8 9 10 1 (5657/512) (5705/512):=
  cover_leaf uAJ2 uBIL.1 uBIL.2
theorem uDSw:Covers 8 8 9 10 1 (5609/512) (5705/512):= (join uDSx uDSy)
def uAJ3:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79342764,11801589,1084721336,1000000000,2251333335040,(1381097013121/436766499693133824),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIM : Valid uAJ3 /\ Priced uAJ3 :=
  ub9 uAJ3 (by decide +kernel) (ub8 uAJ3 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS0:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
  cover_leaf uAJ3 uBIM.1 uBIM.2
def uAJ4:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79225004,11919349,1079911038,1000000000,2251333335040,(153354800569/48314401987493888),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIN : Valid uAJ4 /\ Priced uAJ4 :=
  ub9 uAJ4 (by decide +kernel) (ub8 uAJ4 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS1:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
  cover_leaf uAJ4 uBIN.1 uBIN.2
theorem uDSz:Covers 8 8 9 10 1 (5705/512) (1455/128):= (join uDS0 uDS1)
def uAJ5:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79068332,12076021,1079911038,1000000000,2251333335040,(153221194169/48314401987493888),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIO : Valid uAJ5 /\ Priced uAJ5 :=
  ub9 uAJ5 (by decide +kernel) (ub8 uAJ5 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS3:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
  cover_leaf uAJ5 uBIO.1 uBIO.2
def uAJ6:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78911660,12232693,1075143216,1000000000,2251333335040,(153087587769/48101093242044416),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIP : Valid uAJ6 /\ Priced uAJ6 :=
  ub9 uAJ6 (by decide +kernel) (ub8 uAJ6 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS4:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
  cover_leaf uAJ6 uBIP.1 uBIP.2
theorem uDS2:Covers 8 8 9 10 1 (1455/128) (5973/512):= (join uDS3 uDS4)
def uAJ7:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78705836,12438517,1065732765,1000000000,2251333335040,(458736196907/143040230373457920),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIQ : Valid uAJ7 /\ Priced uAJ7 :=
  ub9 uAJ7 (by decide +kernel) (ub8 uAJ7 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS6:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
  cover_leaf uAJ7 uBIQ.1 uBIQ.2
def uAJ8:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78500013,12644340,1061089046,1000000000,2251333335040,(2056242400969/640876324319133696),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIR : Valid uAJ8 /\ Priced uAJ8 :=
  ub9 uAJ8 (by decide +kernel) (ub8 uAJ8 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS7:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
  cover_leaf uAJ8 uBIR.1 uBIR.2
theorem uDS5:Covers 8 8 9 10 1 (5973/512) (3087/256):= (join uDS6 uDS7)
def uAJ9:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95956509,12911604,920680183,1000000000,3139333333504,(6494412489743/1112144421391958016),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBIS : Valid uAJ9 /\ Priced uAJ9 :=
  ub9 uAJ9 (by decide +kernel) (ub8 uAJ9 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDS9:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
  cover_leaf uAJ9 uBIS.1 uBIS.2
def uAKA:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95689245,13178868,913770758,1000000000,3139333333504,(6485292105743/1103798115464380416),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBIT : Valid uAKA /\ Priced uAKA :=
  ub9 uAKA (by decide +kernel) (ub8 uAKA ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDTA:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
  cover_leaf uAKA uBIT.1 uBIT.2
theorem uDS8:Covers 8 8 9 10 1 (3087/256) (6435/512):= (join uDS9 uDTA)
def uAJi:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95342109,13526004,906964266,1000000000,3139333333504,(119561628079/20288447193284608),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH1 : Valid uAJi /\ Priced uAJi :=
  ub9 uAJi (by decide +kernel) (ub8 uAJi ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSV:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
  cover_leaf uAJi uBH1.1 uBH1.2
def uAJj:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94994974,13873139,900258424,1000000000,3139333333504,(358040948927/60415320141070336),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH2 : Valid uAJj /\ Priced uAJj :=
  ub9 uAJj (by decide +kernel) (ub8 uAJj ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSW:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
  cover_leaf uAJj uBH2.1 uBH2.2
theorem uDSU:Covers 8 8 9 10 1 (6435/512) (3387/256):= (join uDSV uDSW)
def uAJk:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94561822,14306291,893651017,1000000000,3139333333504,(357237451967/59971904563314688),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH3 : Valid uAJk /\ Priced uAJk :=
  ub9 uAJk (by decide +kernel) (ub8 uAJk ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSY:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
  cover_leaf uAJk uBH3.1 uBH3.2
def uAJl:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94128671,14739442,887139893,1000000000,3139333333504,(3199606057811/535814553854803968),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH4 : Valid uAJl /\ Priced uAJl :=
  ub9 uAJl (by decide +kernel) (ub8 uAJl ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSZ:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
  cover_leaf uAJl uBH4.1 uBH4.2
theorem uDSX:Covers 8 8 9 10 1 (3387/256) (7197/512):= (join uDSY uDSZ)
def uAJm:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93612575,15255538,877549183,1000000000,3139333333504,(3191188919123/530021958977323008),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH5 : Valid uAJm /\ Priced uAJm :=
  ub9 uAJm (by decide +kernel) (ub8 uAJm ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSb:Covers 8 8 9 10 1 (7197/512) (7449/512):=
  cover_leaf uAJm uBH5.1 uBH5.2
def uAJn:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93096480,15771633,868163622,1000000000,3139333333504,(793663017217/131088317486727168),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH6 : Valid uAJn /\ Priced uAJn :=
  ub9 uAJn (by decide +kernel) (ub8 uAJn ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSc:Covers 8 8 9 10 1 (7449/512) (7701/512):=
  cover_leaf uAJn uBH6.1 uBH6.2
theorem uDSa:Covers 8 8 9 10 1 (7197/512) (7701/512):= (join uDSb uDSc)
def uAJo:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92514848,16353265,855957444,1000000000,3139333333504,(791343759617/129245246323163136),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH7 : Valid uAJo /\ Priced uAJo :=
  ub9 uAJo (by decide +kernel) (ub8 uAJo ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSe:Covers 8 8 9 10 1 (7701/512) (7985/512):=
  cover_leaf uAJo uBH7.1 uBH7.2
def uAJp:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91933217,16934896,847025706,1000000000,3139333333504,(1049405203139/170528798725373952),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH8 : Valid uAJp /\ Priced uAJp :=
  ub9 uAJp (by decide +kernel) (ub8 uAJp ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSf:Covers 8 8 9 10 1 (7985/512) (8269/512):=
  cover_leaf uAJp uBH8.1 uBH8.2
theorem uDSd:Covers 8 8 9 10 1 (7701/512) (8269/512):= (join uDSe uDSf)
def uAJq:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79476353,17575920,906964266,1000000000,2609111110656,(4651656824695/1095576148437368832),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem uBH9 : Valid uAJq /\ Priced uAJq :=
  ub9 uAJq (by decide +kernel) (ub8 uAJq ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem uDSh:Covers 8 8 9 10 1 (8269/512) (4291/256):=
  cover_leaf uAJq uBH9.1 uBH9.2
def uAJr:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78835330,18216943,893651017,1000000000,2609111110656,(662413895935/154213468877094912),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem uBIA : Valid uAJr /\ Priced uAJr :=
  ub9 uAJr (by decide +kernel) (ub8 uAJr ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem uDSi:Covers 8 8 9 10 1 (4291/256) (8895/512):=
  cover_leaf uAJr uBIA.1 uBIA.2
theorem uDSg:Covers 8 8 9 10 1 (8269/512) (8895/512):= (join uDSh uDSi)
def uAJs:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72532147,18612206,924174229,1000000000,2251333335040,(119239073965/33829245079781376),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIB : Valid uAJs /\ Priced uAJs :=
  ub9 uAJs (by decide +kernel) (ub8 uAJs ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDSj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  cover_leaf uAJs uBIB.1 uBIB.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join uDSR uDSk) (join uDSn uDSq)) (join (join uDSt uDSw) (join uDSz uDS2))) (join (join (join uDS5 uDS8) (join uDSU uDSX)) (join (join uDSa uDSd) (join uDSg uDSj))))
def uALv:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104150839,9529334,956856253,1000000000,3444999999616,(8639508586435/1155843650702278656),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKE : Valid uALv /\ Priced uALv :=
  ub9 uALv (by decide +kernel) (ub8 uALv ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVj:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
  cover_leaf uALv uBKE.1 uBKE.2
def uALw:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103966517,9621495,956856253,1000000000,3444999999616,(8632045204333/1155843650702278656),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKF : Valid uALw /\ Priced uALw :=
  ub9 uALw (by decide +kernel) (ub8 uALw ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVk:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
  cover_leaf uALw uBKF.1 uBKF.2
theorem uDVi:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):= (join uDVj uDVk)
def uALx:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103769909,9719799,953111215,1000000000,3444999999616,(68283082421/9137458700615680),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKG : Valid uALx /\ Priced uALx :=
  ub9 uALx (by decide +kernel) (ub8 uALx ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVm:Covers 6 6 8 9 0 (2349/256) (2373/256):=
  cover_leaf uALx uBKG.1 uBKG.2
def uALy:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103573301,9818103,953111215,1000000000,3444999999616,(68221150901/9137458700615680),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKH : Valid uALy /\ Priced uALy :=
  ub9 uALy (by decide +kernel) (ub8 uALy ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVn:Covers 6 6 8 9 0 (2373/256) (2397/256):=
  cover_leaf uALy uBKH.1 uBKH.2
theorem uDVl:Covers 6 6 8 9 0 (2349/256) (2397/256):= (join uDVm uDVn)
def uALz:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103286581,9961463,949395379,1000000000,3444999999616,(476915838707/63712845371539456),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKI : Valid uALz /\ Priced uALz :=
  ub9 uALz (by decide +kernel) (ub8 uALz ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVo:Covers 6 6 8 9 0 (2397/256) (19/2):=
  cover_leaf uALz uBKI.1 uBKI.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join uDVi (join uDVl uDVo))
def uAOk:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102043449,10583029,942049954,1000000000,3524571430400,(2838575305247/379319413465153536),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM3 : Valid uAOk /\ Priced uAOk :=
  ub9 uAOk (by decide +kernel) (ub8 uAOk ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZl:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAOk uBM3.1 uBM3.2
def uAOl:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101848887,10680310,942049954,1000000000,3524571430400,(709013956157/94829853366288384),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM4 : Valid uAOl /\ Priced uAOl :=
  ub9 uAOl (by decide +kernel) (ub8 uAOl ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZm:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAOl uBM4.1 uBM4.2
theorem uDZk:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):= (join uDZl uDZm)
def uAOm:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101652279,10778614,938419701,1000000000,3524571430400,(33128803255/4428019693780992),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM5 : Valid uAOm /\ Priced uAOm :=
  ub9 uAOm (by decide +kernel) (ub8 uAOm ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZo:Covers 8 4 8 10 0 (5215/512) (5263/512):=
  cover_leaf uAOm uBM5.1 uBM5.2
def uAOn:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101455671,10876918,938419701,1000000000,3524571430400,(33099570103/4428019693780992),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM6 : Valid uAOn /\ Priced uAOn :=
  ub9 uAOn (by decide +kernel) (ub8 uAOn ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZp:Covers 8 4 8 10 0 (5263/512) (5311/512):=
  cover_leaf uAOn uBM6.1 uBM6.2
theorem uDZn:Covers 8 4 8 10 0 (5215/512) (5311/512):= (join uDZo uDZp)
def uAOo:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101189431,11010038,934817319,1000000000,3524571430400,(33059983543/4411021522894848),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM7 : Valid uAOo /\ Priced uAOo :=
  ub9 uAOo (by decide +kernel) (ub8 uAOo ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZq:Covers 8 4 8 10 0 (5311/512) (21/2):=
  cover_leaf uAOo uBM7.1 uBM7.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join uDZk (join uDZn uDZq))
