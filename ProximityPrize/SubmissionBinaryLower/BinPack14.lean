import ProximityPrize.SubmissionBinaryLower.Binary6410PointSurplus
import ProximityPrize.SubmissionBinaryLower.KeyLookup68
import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.u1S
open uke ukI
set_option maxHeartbeats 1950000
set_option maxRecDepth 65536
noncomputable def ujj (c:T3Cert):Bool:=
 uje.recoveryRow c || ukI.uAD6 c
end ProximityPrize.SubmissionBinaryLower.u1S
end
section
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
def uAOD:Plan:=⟨(71/10),(465/64),2,8,4,4,6,7,0,96156561,7618553,1084721336,12672,34731648,(6815197598707/1310299499079401472),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem uBMW : Valid uAOD ∧ Priced uAOD :=
  ub9 uAOD (by decide +kernel) (ub8 uAOD ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=
  cover_leaf uAOD uBMW.1 uBMW.2
def uAOE:Plan:=⟨(465/64),(1979/100),0,6,4,4,6,7,0,70895039,20751300,880722962,12672,18170496,(271108444379/118208634957070336),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem uBMX : Valid uAOE ∧ Priced uAOE :=
  ub9 uAOE (by decide +kernel) (ub8 uAOE ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=
  cover_leaf uAOE uBMX.1 uBMX.2
theorem uBix:Covers 4 4 6 7 0 (71/10) (1979/100):= (join uDY5 uDY6)
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uANS:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98782051,12213728,920680183,1000000000,3524558815680,(1041993517589/139018052673994752),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLl : Valid uANS ∧ Priced uANS :=
  ub9 uANS (by decide +kernel) (ub8 uANS ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  cover_leaf uANS uBLl.1 uBLl.2
def uANT:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98555705,12326901,917212458,1000000000,3524558815680,(2077333062877/276988887463624704),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLm : Valid uANT ∧ Priced uANT :=
  ub9 uANT (by decide +kernel) (ub8 uANT ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  cover_leaf uANT uBLm.1 uBLm.2
theorem uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):= (join uDXz uDX0)
def uANU:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98240317,12484595,917212458,1000000000,3524558815680,(4149041890397/553977774927249408),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLn : Valid uANU ∧ Priced uANU :=
  ub9 uANU (by decide +kernel) (ub8 uANU ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf uANU uBLn.1 uBLn.2
theorem uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):= (join uDXy uDX1)
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uANV:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96500663,13354422,906964266,1000000000,3524099995392,(684902956093/91298012369780736),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLo : Valid uANV ∧ Priced uANV :=
  ub9 uANV (by decide +kernel) (ub8 uANV ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX3:Covers 10 10 11 12 1 (631/50) (81509/6400):=
  cover_leaf uANV uBLo.1 uBLo.2
def uANW:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96257851,13475828,903598904,1000000000,3524099995392,(2730985191431/363836975754510336),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLp : Valid uANW ∧ Priced uANW :=
  ub9 uANW (by decide +kernel) (ub8 uANW ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX4:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
  cover_leaf uANW uBLp.1 uBLp.2
theorem uDX2:Covers 10 10 11 12 1 (631/50) (1645/128):= (join uDX3 uDX4)
def uANX:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,96018235,13595636,903598904,1000000000,3524099995392,(2728259559431/363836975754510336),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLq : Valid uANX ∧ Priced uANX :=
  ub9 uANX (by decide +kernel) (ub8 uANX ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX6:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
  cover_leaf uANX uBLq.1 uBLq.2
def uANY:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95778621,13715443,900258424,1000000000,3524099995392,(908511316727/120830640282140672),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLr : Valid uANY ∧ Priced uANY :=
  ub9 uANY (by decide +kernel) (ub8 uANY ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX7:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
  cover_leaf uANY uBLr.1 uBLr.2
theorem uDX5:Covers 10 10 11 12 1 (1645/128) (6697/512):= (join uDX6 uDX7)
def uANZ:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95549245,13830131,900258424,1000000000,3524099995392,(2722924798181/362491920846422016),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLs : Valid uANZ ∧ Priced uANZ :=
  ub9 uANZ (by decide +kernel) (ub8 uANZ ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX9:Covers 10 10 11 12 1 (6697/512) (6753/512):=
  cover_leaf uANZ uBLs.1 uBLs.2
def uANa:Plan:=⟨(6753/512),(6809/512),2,10,10,10,11,12,1,95319869,13944819,896942552,1000000000,3524099995392,(4071922555733/541735161641828352),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLt : Valid uANa ∧ Priced uANa :=
  ub9 uANa (by decide +kernel) (ub8 uANa ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDYA:Covers 10 10 11 12 1 (6753/512) (6809/512):=
  cover_leaf uANa uBLt.1 uBLt.2
theorem uDX8:Covers 10 10 11 12 1 (6697/512) (6809/512):= (join uDX9 uDYA)
def uANb:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70895039,14352369,1070417308,1000000000,1823636362752,(271108444379/143668979091636224),⟨262073864,29119319,29119319,0,0,107007576,0,8917298⟩⟩
private theorem uBLu : Valid uANb ∧ Priced uANb :=
  ub9 uANb (by decide +kernel) (ub8 uANb ⟨0,0,107007576,0,0⟩ ⟨29119319,0,107007576,0,0⟩ (by decide +kernel))
theorem uDYB:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
  cover_leaf uANb uBLu.1 uBLu.2
theorem uBiv:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join uDX2 uDX5) (join uDX8 uDYB))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uAOp:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95708991,13750258,900258424,15084748800,53188824268800,(908247302977/120830640282140672),⟨117849600,13094400,13094400,0,56601600,6430936273,0,0⟩⟩
private theorem uBM8 : Valid uAOp ∧ Priced uAOp :=
  ub9 uAOp (by decide +kernel) (ub8 uAOp ⟨0,0,56601600,0,56601600⟩ ⟨13094400,0,56601600,0,56601600⟩ (by decide +kernel))
theorem uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  cover_leaf uAOp uBM8.1 uBM8.2
def uAOq:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95471421,13869043,900258424,35712,125920512,(907346516727/120830640282140672),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBM9 : Valid uAOq ∧ Priced uAOq :=
  ub9 uAOq (by decide +kernel) (ub8 uAOq ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  cover_leaf uAOq uBM9.1 uBM9.2
theorem uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):= (join uDZs uDZt)
def uAOr:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95242045,13983731,896942552,35712,125920512,(4070623284053/541735161641828352),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBNA : Valid uAOr ∧ Priced uAOr :=
  ub9 uAOr (by decide +kernel) (ub8 uAOr ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  cover_leaf uAOr uBNA.1 uBNA.2
def uAOs:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,95012669,14098419,896942552,35712,125920512,(4066793851733/541735161641828352),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBNB : Valid uAOs ∧ Priced uAOs :=
  ub9 uAOs (by decide +kernel) (ub8 uAOs ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  cover_leaf uAOs uBNB.1 uBNB.2
theorem uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):= (join uDZv uDZw)
def uAOt:Plan:=⟨(1721/128),(1747/128),2,10,10,10,12,13,1,94586685,14311411,893651017,678528,2391168384,(4059682048853/539747141069832192),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem uBNC : Valid uAOt ∧ Priced uAOt :=
  ub9 uAOt (by decide +kernel) (ub8 uAOt ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem uDZx:Covers 10 10 12 13 1 (1721/128) (1747/128):=
  cover_leaf uAOt uBNC.1 uBNC.2
def uAOu:Plan:=⟨(1747/128),(1771/128),2,10,10,10,12,13,1,94193469,14508019,890383552,678528,2391168384,(2696528505995/358515772194029568),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem uBND : Valid uAOu ∧ Priced uAOu :=
  ub9 uAOu (by decide +kernel) (ub8 uAOu ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem uDZy:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  cover_leaf uAOu uBND.1 uBND.2
def uAOv:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82417278,14634995,968270054,26496,70805376,(594876584195/146203882580606976),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem uBNE : Valid uAOv ∧ Priced uAOv :=
  ub9 uAOv (by decide +kernel) (ub8 uAOv ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  cover_leaf uAOv uBNE.1 uBNE.2
def uAOw:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82290303,14761970,964435318,26496,70805376,(37155026375/9101553552064512),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem uBNF : Valid uAOw ∧ Priced uAOw :=
  ub9 uAOw (by decide +kernel) (ub8 uAOw ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  cover_leaf uAOw uBNF.1 uBNF.2
theorem uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):= (join uDZ0 uDZ1)
def uAOx:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70895039,16908271,983918876,13248,24514560,(271108444379/132059356073033728),⟨0,0,0,0,0,0,1469,113⟩⟩
private theorem uBNG : Valid uAOx ∧ Priced uAOx :=
  ub9 uAOx (by decide +kernel) (ub8 uAOx ⟨0,0,0,1469,0⟩ ⟨0,0,0,1469,0⟩ (by decide +kernel))
theorem uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf uAOx uBNG.1 uBNG.2
theorem uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):= (join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
def uAOy:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93639695,14784906,887139893,10000000000,35260000002560,(4035761120383/535814553854803968),⟨0,0,0,0,4120113839,0,38773148,0⟩⟩
private theorem uBNH : Valid uAOy ∧ Priced uAOy :=
  ub9 uAOy (by decide +kernel) (ub8 uAOy ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  cover_leaf uAOy uBNH.1 uBNH.2
def uAOz:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82207385,11639181,1065732765,10000000000,25470000001728,(43700059541/10057516198133760),⟨0,0,0,0,726102941,3674214357,0,0⟩⟩
private theorem uBNI : Valid uAOz ∧ Priced uAOz :=
  ub9 uAOz (by decide +kernel) (ub8 uAOz ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
  cover_leaf uAOz uBNI.1 uBNI.2
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uAOY:Plan:=⟨(1203/100),(1569/128),2,10,10,6,9,12,0,97503035,12853236,910354789,18432,64991232,(687819357427/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMr : Valid uAOY ∧ Priced uAOY :=
  ub9 uAOY (by decide +kernel) (ub8 uAOY ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZV:Covers 10 6 9 12 0 (1203/100) (1569/128):=
  cover_leaf uAOY uBMr.1 uBMr.2
def uAOZ:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97257275,12976116,910354789,18432,64991232,(687104318707/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMs : Valid uAOZ ∧ Priced uAOZ :=
  ub9 uAOZ (by decide +kernel) (ub8 uAOZ ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZX:Covers 10 6 9 12 0 (1569/128) (99/8):=
  cover_leaf uAOZ uBMs.1 uBMs.2
def uAOa:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,97011515,13098996,910354789,18432,64991232,(686389279987/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMt : Valid uAOa ∧ Priced uAOa :=
  ub9 uAOa (by decide +kernel) (ub8 uAOa ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZY:Covers 10 6 9 12 0 (99/8) (1599/128):=
  cover_leaf uAOa uBMt.1 uBMt.2
theorem uDZW:Covers 10 6 9 12 0 (1569/128) (1599/128):= (join uDZX uDZY)
def uAOb:Plan:=⟨(1599/128),(407/32),2,10,10,6,9,12,0,96536379,13336564,906964266,82944,292322304,(685006871795/91298012369780736),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMu : Valid uAOb ∧ Priced uAOb :=
  ub9 uAOb (by decide +kernel) (ub8 uAOb ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZZ:Covers 10 6 9 12 0 (1599/128) (407/32):=
  cover_leaf uAOb uBMu.1 uBMu.2
def uAOc:Plan:=⟨(407/32),(1657/128),2,10,10,6,9,12,0,96061243,13574132,903598904,82944,292322304,(2728748775431/363836975754510336),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMv : Valid uAOc ∧ Priced uAOc :=
  ub9 uAOc (by decide +kernel) (ub8 uAOc ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZa:Covers 10 6 9 12 0 (407/32) (1657/128):=
  cover_leaf uAOc uBMv.1 uBMv.2
def uAOd:Plan:=⟨(1657/128),(1685/128),2,10,10,6,9,12,0,95602493,13803507,900258424,82944,292322304,(2723530494181/362491920846422016),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMw : Valid uAOd ∧ Priced uAOd :=
  ub9 uAOd (by decide +kernel) (ub8 uAOd ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZb:Covers 10 6 9 12 0 (1657/128) (1685/128):=
  cover_leaf uAOd uBMw.1 uBMw.2
def uAOe:Plan:=⟨(1685/128),(107/8),2,10,10,6,9,12,0,95160125,14024691,896942552,82944,292322304,(4069255629653/541735161641828352),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMx : Valid uAOe ∧ Priced uAOe :=
  ub9 uAOe (by decide +kernel) (ub8 uAOe ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZc:Covers 10 6 9 12 0 (1685/128) (107/8):=
  cover_leaf uAOe uBMx.1 uBMx.2
def uAOf:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94947133,14131187,896942552,82944,292322304,(4065699728213/541735161641828352),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMy : Valid uAOf ∧ Priced uAOf :=
  ub9 uAOf (by decide +kernel) (ub8 uAOf ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZe:Covers 10 6 9 12 0 (107/8) (1725/128):=
  cover_leaf uAOf uBMy.1 uBMy.2
def uAOg:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94734141,14237683,893651017,82944,292322304,(4062143826773/539747141069832192),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMz : Valid uAOg ∧ Priced uAOg :=
  ub9 uAOg (by decide +kernel) (ub8 uAOg ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZf:Covers 10 6 9 12 0 (1725/128) (869/64):=
  cover_leaf uAOg uBMz.1 uBMz.2
theorem uDZd:Covers 10 6 9 12 0 (107/8) (869/64):= (join uDZe uDZf)
def uAOh:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82695806,14356467,972135407,20736,55289088,(595745591555/146787531340382208),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem uBM0 : Valid uAOh ∧ Priced uAOh :=
  ub9 uAOh (by decide +kernel) (ub8 uAOh ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem uDZh:Covers 10 6 9 12 0 (869/64) (3505/256):=
  cover_leaf uAOh uBM0.1 uBM0.2
def uAOi:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82577022,14475251,972135407,20736,55289088,(595374985475/146787531340382208),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem uBM1 : Valid uAOi ∧ Priced uAOi :=
  ub9 uAOi (by decide +kernel) (ub8 uAOi ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem uDZi:Covers 10 6 9 12 0 (3505/256) (1767/128):=
  cover_leaf uAOi uBM1.1 uBM1.2
theorem uDZg:Covers 10 6 9 12 0 (869/64) (1767/128):= (join uDZh uDZi)
def uAOj:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70895039,20751300,880722962,10368,19049472,(271108444379/118208634957070336),⟨0,0,0,0,0,1356,0,113⟩⟩
private theorem uBM2 : Valid uAOj ∧ Priced uAOj :=
  ub9 uAOj (by decide +kernel) (ub8 uAOj ⟨0,0,1356,0,0⟩ ⟨0,0,1356,0,0⟩ (by decide +kernel))
theorem uDZj:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  cover_leaf uAOj uBM2.1 uBM2.2
theorem uBiz:Covers 10 6 9 12 0 (1203/100) (1979/100):= (join (join (join uDZV uDZW) (join uDZZ uDZa)) (join (join uDZb uDZc) (join uDZd (join uDZg uDZj))))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uAOF:Plan:=⟨(21/2),(1367/128),2,10,8,4,8,10,0,100812599,11198454,934817319,274176,966352896,(33003953335/4411021522894848),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMY : Valid uAOF ∧ Priced uAOF :=
  ub9 uAOF (by decide +kernel) (ub8 uAOF ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDY7:Covers 8 4 8 10 0 (21/2) (1367/128):=
  cover_leaf uAOF uBMY.1 uBMY.2
def uAOM:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100624183,11292662,931242489,274176,966352896,(1052835688427/140612907476975616),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMf : Valid uAOM ∧ Priced uAOM :=
  ub9 uAOM (by decide +kernel) (ub8 uAOM ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZH:Covers 8 4 8 10 0 (1367/128) (2757/256):=
  cover_leaf uAOM uBMf.1 uBMf.2
def uAON:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100435767,11386870,931242489,274176,966352896,(350652870649/46870969158991872),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMg : Valid uAON ∧ Priced uAON :=
  ub9 uAON (by decide +kernel) (ub8 uAON ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZI:Covers 8 4 8 10 0 (2757/256) (695/64):=
  cover_leaf uAON uBMg.1 uBMg.2
theorem uDZG:Covers 8 4 8 10 0 (1367/128) (695/64):= (join uDZH uDZI)
def uAOO:Plan:=⟨(695/64),(353/32),2,10,8,4,8,10,0,100075321,11567093,927694895,274176,966352896,(1050280735817/140077238719610880),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMh : Valid uAOO ∧ Priced uAOO :=
  ub9 uAOO (by decide +kernel) (ub8 uAOO ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZJ:Covers 8 4 8 10 0 (695/64) (353/32):=
  cover_leaf uAOO uBMh.1 uBMh.2
def uAOP:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99878713,11665397,927694895,274176,966352896,(28361230421/3785871316746240),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem uBMi : Valid uAOP ∧ Priced uAOP :=
  ub9 uAOP (by decide +kernel) (ub8 uAOP ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem uDZL:Covers 8 4 8 10 0 (353/32) (89/8):=
  cover_leaf uAOP uBMi.1 uBMi.2
def uAOQ:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99682105,11763701,927694895,274176,966352896,(1048450315337/140077238719610880),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem uBMj : Valid uAOQ ∧ Priced uAOQ :=
  ub9 uAOQ (by decide +kernel) (ub8 uAOQ ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem uDZM:Covers 8 4 8 10 0 (89/8) (359/32):=
  cover_leaf uAOQ uBMj.1 uBMj.2
theorem uDZK:Covers 8 4 8 10 0 (353/32) (359/32):= (join uDZL uDZM)
def uAOR:Plan:=⟨(359/32),(1461/128),2,10,8,4,8,10,0,99272505,11968501,924174229,274176,966254976,(348076499125/46515211984699392),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMk : Valid uAOR ∧ Priced uAOR :=
  ub9 uAOR (by decide +kernel) (ub8 uAOR ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZN:Covers 8 4 8 10 0 (359/32) (1461/128):=
  cover_leaf uAOR uBMk.1 uBMk.2
def uAOS:Plan:=⟨(1461/128),(1487/128),2,10,8,4,8,10,0,98846521,12181493,920680183,274176,966254976,(1042287436319/139018052673994752),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMl : Valid uAOS ∧ Priced uAOS :=
  ub9 uAOS (by decide +kernel) (ub8 uAOS ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZO:Covers 8 4 8 10 0 (1461/128) (1487/128):=
  cover_leaf uAOS uBMl.1 uBMl.2
def uAOT:Plan:=⟨(1487/128),(757/64),2,10,8,4,8,10,0,98404153,12402677,917212458,274176,966254976,(2075981768413/276988887463624704),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMm : Valid uAOT ∧ Priced uAOT :=
  ub9 uAOT (by decide +kernel) (ub8 uAOT ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZP:Covers 8 4 8 10 0 (1487/128) (757/64):=
  cover_leaf uAOT uBMm.1 uBMm.2
def uAOU:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98174777,12517365,917212458,274176,966254976,(2073936565981/276988887463624704),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMn : Valid uAOU ∧ Priced uAOU :=
  ub9 uAOU (by decide +kernel) (ub8 uAOU ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZR:Covers 8 4 8 10 0 (757/64) (191/16):=
  cover_leaf uAOU uBMn.1 uBMn.2
def uAOV:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97945403,12632052,913770758,274176,966254976,(8287565525527/1103798115464380416),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMo : Valid uAOV ∧ Priced uAOV :=
  ub9 uAOV (by decide +kernel) (ub8 uAOV ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZS:Covers 8 4 8 10 0 (191/16) (771/64):=
  cover_leaf uAOV uBMo.1 uBMo.2
theorem uDZQ:Covers 8 4 8 10 0 (757/64) (771/64):= (join uDZR uDZS)
def uAOW:Plan:=⟨(771/64),(785/64),2,10,8,4,8,10,0,97486651,12861428,910354789,274176,966254976,(229257229393/30546437863374848),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMp : Valid uAOW ∧ Priced uAOW :=
  ub9 uAOW (by decide +kernel) (ub8 uAOW ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZT:Covers 8 4 8 10 0 (771/64) (785/64):=
  cover_leaf uAOW uBMp.1 uBMp.2
def uAOX:Plan:=⟨(785/64),(799/64),2,10,8,4,8,10,0,97027899,13090804,910354789,274176,966254976,(686436949235/91639313590124544),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMq : Valid uAOX ∧ Priced uAOX :=
  ub9 uAOX (by decide +kernel) (ub8 uAOX ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZU:Covers 8 4 8 10 0 (785/64) (799/64):=
  cover_leaf uAOX uBMq.1 uBMq.2
def uAOG:Plan:=⟨(799/64),(813/64),2,10,8,4,8,10,0,96569147,13320180,906964266,274176,966254976,(685102210291/91298012369780736),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMZ : Valid uAOG ∧ Priced uAOG :=
  ub9 uAOG (by decide +kernel) (ub8 uAOG ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDY8:Covers 8 4 8 10 0 (799/64) (813/64):=
  cover_leaf uAOG uBMZ.1 uBMZ.2
def uAOH:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96339771,13434868,903598904,274176,966254976,(910639010477/121278991918170112),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMa : Valid uAOH ∧ Priced uAOH :=
  ub9 uAOH (by decide +kernel) (ub8 uAOH ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZA:Covers 8 4 8 10 0 (813/64) (205/16):=
  cover_leaf uAOH uBMa.1 uBMa.2
def uAOI:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96110395,13549556,903598904,274176,966254976,(2729307879431/363836975754510336),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMb : Valid uAOI ∧ Priced uAOI :=
  ub9 uAOI (by decide +kernel) (ub8 uAOI ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZB:Covers 8 4 8 10 0 (205/16) (827/64):=
  cover_leaf uAOI uBMb.1 uBMb.2
theorem uDY9:Covers 8 4 8 10 0 (813/64) (827/64):= (join uDZA uDZB)
def uAOJ:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77480110,13664243,1034054910,64512,149625216,(2039259167129/624548252913500160),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem uBMc : Valid uAOJ ∧ Priced uAOJ :=
  ub9 uAOJ (by decide +kernel) (ub8 uAOJ ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem uDZD:Covers 8 4 8 10 0 (827/64) (417/32):=
  cover_leaf uAOJ uBMc.1 uBMc.2
def uAOK:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77365422,13778931,1034054910,64512,149625216,(2038009612697/624548252913500160),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem uBMd : Valid uAOK ∧ Priced uAOK :=
  ub9 uAOK (by decide +kernel) (ub8 uAOK ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem uDZE:Covers 8 4 8 10 0 (417/32) (841/64):=
  cover_leaf uAOK uBMd.1 uBMd.2
theorem uDZC:Covers 8 4 8 10 0 (827/64) (841/64):= (join uDZD uDZE)
def uAOL:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70895039,20751300,880722962,8064,14599296,(271108444379/118208634957070336),⟨819,91,91,0,0,1130,0,113⟩⟩
private theorem uBMe : Valid uAOL ∧ Priced uAOL :=
  ub9 uAOL (by decide +kernel) (ub8 uAOL ⟨0,0,1130,0,0⟩ ⟨91,0,1130,0,0⟩ (by decide +kernel))
theorem uDZF:Covers 8 4 8 10 0 (841/64) (1979/100):=
  cover_leaf uAOL uBMe.1 uBMe.2
theorem uBiy:Covers 8 4 8 10 0 (21/2) (1979/100):= (join (join (join uDY7 (join uDZG uDZJ)) (join (join uDZK uDZN) (join uDZO uDZP))) (join (join uDZQ (join uDZT uDZU)) (join (join uDY8 uDY9) (join uDZC uDZF))))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uANc:Plan:=⟨(14680048/1048575),(15134081951/1073740800),2,12,12,10,13,14,0,105466593,14779377,821314952,1000000000,4278000000000,(1285735781821/124014405183602688),⟨0,0,0,0,0,474435379,0,0⟩⟩
private theorem uBLv : Valid uANc ∧ Priced uANc :=
  ub9 uANc (by decide +kernel) (ub8 uANc ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYD:Covers 12 10 13 14 0 (14680048/1048575) (15134081951/1073740800):=
  cover_leaf uANc uBLv.1 uBLv.2
def uANd:Plan:=⟨(15134081951/1073740800),(7265/512),2,12,12,10,13,14,0,105267935,14878706,818554227,1000000000,4278000000000,(2569417936567/247195099333656576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBLw : Valid uANd ∧ Priced uANd :=
  ub9 uANd (by decide +kernel) (ub8 uANd ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYE:Covers 12 10 13 14 0 (15134081951/1073740800) (7265/512):=
  cover_leaf uANd uBLw.1 uBLw.2
theorem uDYC:Covers 12 10 13 14 0 (14680048/1048575) (7265/512):= (join uDYD uDYE)
def uANv:Plan:=⟨(7265/512),(457/32),2,12,12,10,13,14,0,105075423,14974962,818554227,1000000000,4278000000000,(2567427843767/247195099333656576),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBME : Valid uANv ∧ Priced uANv :=
  ub9 uANv (by decide +kernel) (ub8 uANv ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYf:Covers 12 10 13 14 0 (7265/512) (457/32):=
  cover_leaf uANv uBME.1 uBME.2
def uANw:Plan:=⟨(457/32),(7359/512),2,12,12,10,13,14,0,104882911,15071218,815811999,1000000000,4278000000000,(855145916989/82122324735688704),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMF : Valid uANw ∧ Priced uANw :=
  ub9 uANw (by decide +kernel) (ub8 uANw ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYg:Covers 12 10 13 14 0 (457/32) (7359/512):=
  cover_leaf uANw uBMF.1 uBMF.2
theorem uDYe:Covers 12 10 13 14 0 (7265/512) (7359/512):= (join uDYf uDYg)
def uANx:Plan:=⟨(7359/512),(14809/1024),2,12,12,10,13,14,0,104696543,15164402,815811999,1000000000,4278000000000,(1137034096099/109496432980918272),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMG : Valid uANx ∧ Priced uANx :=
  ub9 uANx (by decide +kernel) (ub8 uANx ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYi:Covers 12 10 13 14 0 (7359/512) (14809/1024):=
  cover_leaf uANx uBMG.1 uBMG.2
def uANy:Plan:=⟨(14809/1024),(3725/256),2,12,12,10,13,14,0,104510175,15257586,815811999,1000000000,4278000000000,(378731875489/36498810993639424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMH : Valid uANy ∧ Priced uANy :=
  ub9 uANy (by decide +kernel) (ub8 uANy ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYj:Covers 12 10 13 14 0 (14809/1024) (3725/256):=
  cover_leaf uANy uBMH.1 uBMH.2
theorem uDYh:Covers 12 10 13 14 0 (7359/512) (3725/256):= (join uDYi uDYj)
def uANz:Plan:=⟨(3725/256),(3747/256),2,12,12,10,13,14,0,104329951,15347698,813088083,1000000000,4278000000000,(1135384798691/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMI : Valid uANz ∧ Priced uANz :=
  ub9 uANz (by decide +kernel) (ub8 uANz ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYl:Covers 12 10 13 14 0 (3725/256) (3747/256):=
  cover_leaf uANz uBMI.1 uBMI.2
def uAN0:Plan:=⟨(3747/256),(3769/256),2,12,12,10,13,14,0,104149727,15437810,813088083,1000000000,4278000000000,(1134573970915/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMJ : Valid uAN0 ∧ Priced uAN0 :=
  ub9 uAN0 (by decide +kernel) (ub8 uAN0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYm:Covers 12 10 13 14 0 (3747/256) (3769/256):=
  cover_leaf uAN0 uBMJ.1 uBMJ.2
theorem uDYk:Covers 12 10 13 14 0 (3725/256) (3769/256):= (join uDYl uDYm)
def uAN1:Plan:=⟨(3769/256),(15159/1024),2,12,12,10,13,14,0,103979743,15522802,813088083,1000000000,4278000000000,(1133809212899/109130835164135424),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMK : Valid uAN1 ∧ Priced uAN1 :=
  ub9 uAN1 (by decide +kernel) (ub8 uAN1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYo:Covers 12 10 13 14 0 (3769/256) (15159/1024):=
  cover_leaf uAN1 uBMK.1 uBMK.2
def uAN2:Plan:=⟨(15159/1024),(7621/512),2,12,12,10,13,14,0,103809759,15607794,810382296,1000000000,4278000000000,(377681484961/36255890193514496),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBML : Valid uAN2 ∧ Priced uAN2 :=
  ub9 uAN2 (by decide +kernel) (ub8 uAN2 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYp:Covers 12 10 13 14 0 (15159/1024) (7621/512):=
  cover_leaf uAN2 uBML.1 uBML.2
theorem uDYn:Covers 12 10 13 14 0 (3769/256) (7621/512):= (join uDYo uDYp)
def uAN3:Plan:=⟨(7621/512),(15321/1024),2,12,12,10,13,14,0,103647967,15688690,810382296,1000000000,4278000000000,(5085265342429/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMM : Valid uAN3 ∧ Priced uAN3 :=
  ub9 uAN3 (by decide +kernel) (ub8 uAN3 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYr:Covers 12 10 13 14 0 (7621/512) (15321/1024):=
  cover_leaf uAN3 uBMM.1 uBMM.2
def uAN4:Plan:=⟨(15321/1024),(1925/128),2,12,12,10,13,14,0,103486177,15769585,810382296,1000000000,4278000000000,(5082054619879/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMN : Valid uAN4 ∧ Priced uAN4 :=
  ub9 uAN4 (by decide +kernel) (ub8 uAN4 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYs:Covers 12 10 13 14 0 (15321/1024) (1925/128):=
  cover_leaf uAN4 uBMN.1 uBMN.2
theorem uDYq:Covers 12 10 13 14 0 (7621/512) (1925/128):= (join uDYr uDYs)
def uAN5:Plan:=⟨(1925/128),(15475/1024),2,12,12,10,13,14,0,103332577,15846385,810382296,1000000000,4278000000000,(5079006427879/489454517612445696),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMO : Valid uAN5 ∧ Priced uAN5 :=
  ub9 uAN5 (by decide +kernel) (ub8 uAN5 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYu:Covers 12 10 13 14 0 (1925/128) (15475/1024):=
  cover_leaf uAN5 uBMO.1 uBMO.2
def uAN6:Plan:=⟨(15475/1024),(7775/512),2,12,12,10,13,14,0,103178977,15923185,807694459,1000000000,4278000000000,(5075958235879/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMP : Valid uAN6 ∧ Priced uAN6 :=
  ub9 uAN6 (by decide +kernel) (ub8 uAN6 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYv:Covers 12 10 13 14 0 (15475/1024) (7775/512):=
  cover_leaf uAN6 uBMP.1 uBMP.2
theorem uDYt:Covers 12 10 13 14 0 (1925/128) (7775/512):= (join uDYu uDYv)
def uAN7:Plan:=⟨(7775/512),(15619/1024),2,12,12,10,13,14,0,103037665,15993841,807694459,1000000000,4278000000000,(5073153899239/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMQ : Valid uAN7 ∧ Priced uAN7 :=
  ub9 uAN7 (by decide +kernel) (ub8 uAN7 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYx:Covers 12 10 13 14 0 (7775/512) (15619/1024):=
  cover_leaf uAN7 uBMQ.1 uBMQ.2
def uAN8:Plan:=⟨(15619/1024),(1961/128),2,12,12,10,13,14,0,102896353,16064497,807694459,1000000000,4278000000000,(5070349562599/487831118423261184),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMR : Valid uAN8 ∧ Priced uAN8 :=
  ub9 uAN8 (by decide +kernel) (ub8 uAN8 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDYy:Covers 12 10 13 14 0 (15619/1024) (1961/128):=
  cover_leaf uAN8 uBMR.1 uBMR.2
theorem uDYw:Covers 12 10 13 14 0 (7775/512) (1961/128):= (join uDYx uDYy)
def uAN9:Plan:=⟨(1961/128),(1969/128),2,12,12,10,13,14,0,102765281,16130033,805024392,1000000000,4278000000000,(5067748438759/486218451954696192),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMS : Valid uAN9 ∧ Priced uAN9 :=
  ub9 uAN9 (by decide +kernel) (ub8 uAN9 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY0:Covers 12 10 13 14 0 (1961/128) (1969/128):=
  cover_leaf uAN9 uBMS.1 uBMS.2
def uAOA:Plan:=⟨(1969/128),(1977/128),2,12,12,10,13,14,0,102634209,16195569,805024392,1000000000,4278000000000,(10110378233393/972436903909392384),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMT : Valid uAOA ∧ Priced uAOA :=
  ub9 uAOA (by decide +kernel) (ub8 uAOA ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY1:Covers 12 10 13 14 0 (1969/128) (1977/128):=
  cover_leaf uAOA uBMT.1 uBMT.2
theorem uDYz:Covers 12 10 13 14 0 (1961/128) (1977/128):= (join uDY0 uDY1)
def uAOB:Plan:=⟨(1977/128),(3969/256),2,12,12,10,13,14,0,102511329,16257009,805024392,1000000000,4278000000000,(273124446749/26282078484037632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMU : Valid uAOB ∧ Priced uAOB :=
  ub9 uAOB (by decide +kernel) (ub8 uAOB ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY3:Covers 12 10 13 14 0 (1977/128) (3969/256):=
  cover_leaf uAOB uBMU.1 uBMU.2
def uAOC:Plan:=⟨(3969/256),(249/16),2,12,12,10,13,14,0,102388449,16318449,805024392,1000000000,4278000000000,(10100830826033/972436903909392384),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem uBMV : Valid uAOC ∧ Priced uAOC :=
  ub9 uAOC (by decide +kernel) (ub8 uAOC ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem uDY4:Covers 12 10 13 14 0 (3969/256) (249/16):=
  cover_leaf uAOC uBMV.1 uBMV.2
theorem uDY2:Covers 12 10 13 14 0 (1977/128) (249/16):= (join uDY3 uDY4)
def uANe:Plan:=⟨(249/16),(1999/128),1,10,12,10,13,14,0,80676480,16375793,931242489,1000000000,2796291663744,(97744562005/23435484579495936),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBLx : Valid uANe ∧ Priced uANe :=
  ub9 uANe (by decide +kernel) (ub8 uANe ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYG:Covers 12 10 13 14 0 (249/16) (1999/128):=
  cover_leaf uANe uBLx.1 uBLx.2
def uANf:Plan:=⟨(1999/128),(1003/64),1,10,12,10,13,14,0,80619136,16433137,927694895,1000000000,2796291663744,(293148838399/70038619359805440),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBLy : Valid uANf ∧ Priced uANf :=
  ub9 uANf (by decide +kernel) (ub8 uANf ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYH:Covers 12 10 13 14 0 (1999/128) (1003/64):=
  cover_leaf uANf uBLy.1 uBLy.2
theorem uDYF:Covers 12 10 13 14 0 (249/16) (1003/64):= (join uDYG uDYH)
def uANg:Plan:=⟨(1003/64),(8057/512),1,10,12,10,13,14,0,80551552,16500721,927694895,1000000000,2796291663744,(293048839423/70038619359805440),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBLz : Valid uANg ∧ Priced uANg :=
  ub9 uANg (by decide +kernel) (ub8 uANg ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYJ:Covers 12 10 13 14 0 (1003/64) (8057/512):=
  cover_leaf uANg uBLz.1 uBLz.2
def uANh:Plan:=⟨(8057/512),(4045/256),1,10,12,10,13,14,0,80483968,16568305,927694895,1000000000,2796291663744,(292948840447/70038619359805440),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL0 : Valid uANh ∧ Priced uANh :=
  ub9 uANh (by decide +kernel) (ub8 uANh ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYK:Covers 12 10 13 14 0 (8057/512) (4045/256):=
  cover_leaf uANh uBL0.1 uBL0.2
theorem uDYI:Covers 12 10 13 14 0 (1003/64) (4045/256):= (join uDYJ uDYK)
def uANi:Plan:=⟨(4045/256),(127/8),1,10,12,10,13,14,0,80406144,16646129,924174229,1000000000,2796291663744,(32537076679/7752535330783232),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL1 : Valid uANi ∧ Priced uANi :=
  ub9 uANi (by decide +kernel) (ub8 uANi ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYM:Covers 12 10 13 14 0 (4045/256) (127/8):=
  cover_leaf uANi uBL1.1 uBL1.2
def uANj:Plan:=⟨(127/8),(4083/256),1,10,12,10,13,14,0,80328320,16723953,924174229,1000000000,2796291663744,(292718539775/69772817977049088),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL2 : Valid uANj ∧ Priced uANj :=
  ub9 uANj (by decide +kernel) (ub8 uANj ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYN:Covers 12 10 13 14 0 (127/8) (4083/256):=
  cover_leaf uANj uBL2.1 uBL2.2
theorem uDYL:Covers 12 10 13 14 0 (4045/256) (4083/256):= (join uDYM uDYN)
def uANk:Plan:=⟨(4083/256),(16419/1024),1,10,12,10,13,14,0,80239233,16813040,920680183,1000000000,2796291663744,(48764454055/11584837722832896),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL3 : Valid uANk ∧ Priced uANk :=
  ub9 uANk (by decide +kernel) (ub8 uANk ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYP:Covers 12 10 13 14 0 (4083/256) (16419/1024):=
  cover_leaf uANk uBL3.1 uBL3.2
def uANl:Plan:=⟨(16419/1024),(8253/512),1,10,12,10,13,14,0,80150145,16902128,920680183,1000000000,2796291663744,(16247494861/3861612574277632),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL4 : Valid uANl ∧ Priced uANl :=
  ub9 uANl (by decide +kernel) (ub8 uANl ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYQ:Covers 12 10 13 14 0 (16419/1024) (8253/512):=
  cover_leaf uANl uBL4.1 uBL4.2
theorem uDYO:Covers 12 10 13 14 0 (4083/256) (8253/512):= (join uDYP uDYQ)
def uANm:Plan:=⟨(8253/512),(16603/1024),1,10,12,10,13,14,0,80050817,17001456,917212458,1000000000,2796291663744,(146153969653/34623610932953088),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL5 : Valid uANm ∧ Priced uANm :=
  ub9 uANm (by decide +kernel) (ub8 uANm ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYS:Covers 12 10 13 14 0 (8253/512) (16603/1024):=
  cover_leaf uANm uBL5.1 uBL5.2
def uANn:Plan:=⟨(16603/1024),(4175/256),1,10,12,10,13,14,0,79951489,17100784,917212458,1000000000,2796291663744,(146080485557/34623610932953088),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL6 : Valid uANn ∧ Priced uANn :=
  ub9 uANn (by decide +kernel) (ub8 uANn ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYT:Covers 12 10 13 14 0 (16603/1024) (4175/256):=
  cover_leaf uANn uBL6.1 uBL6.2
theorem uDYR:Covers 12 10 13 14 0 (8253/512) (4175/256):= (join uDYS uDYT)
def uANo:Plan:=⟨(4175/256),(8403/512),1,10,12,10,13,14,0,79842945,17209328,913770758,1000000000,2796291663744,(48666727783/11497897036087296),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL7 : Valid uANo ∧ Priced uANo :=
  ub9 uANo (by decide +kernel) (ub8 uANo ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYV:Covers 12 10 13 14 0 (4175/256) (8403/512):=
  cover_leaf uANo uBL7.1 uBL7.2
def uANp:Plan:=⟨(8403/512),(1057/64),1,10,12,10,13,14,0,79734401,17317872,910354789,1000000000,2796291663744,(145919881141/34364742596296704),⟨262586806,23871528,23871528,0,0,38230614,0,2730759⟩⟩
private theorem uBL8 : Valid uANp ∧ Priced uANp :=
  ub9 uANp (by decide +kernel) (ub8 uANp ⟨0,0,38230614,0,0⟩ ⟨23871528,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYW:Covers 12 10 13 14 0 (8403/512) (1057/64):=
  cover_leaf uANp uBL8.1 uBL8.2
theorem uDYU:Covers 12 10 13 14 0 (4175/256) (1057/64):= (join uDYV uDYW)
def uANq:Plan:=⟨(1057/64),(17031/1024),1,10,12,10,13,14,0,79612545,17439728,910354789,1000000000,2796291660544,(4654792645495/1099671763081494528),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem uBL9 : Valid uANq ∧ Priced uANq :=
  ub9 uANq (by decide +kernel) (ub8 uANq ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYY:Covers 12 10 13 14 0 (1057/64) (17031/1024):=
  cover_leaf uANq uBL9.1 uBL9.2
def uANr:Plan:=⟨(17031/1024),(8575/512),1,10,12,10,13,14,0,79490689,17561584,906964266,1000000000,2796291660544,(4651986911095/1095576148437368832),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem uBMA : Valid uANr ∧ Priced uANr :=
  ub9 uANr (by decide +kernel) (ub8 uANr ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYZ:Covers 12 10 13 14 0 (17031/1024) (8575/512):=
  cover_leaf uANr uBMA.1 uBMA.2
theorem uDYX:Covers 12 10 13 14 0 (1057/64) (8575/512):= (join uDYY uDYZ)
def uANs:Plan:=⟨(8575/512),(17293/1024),1,10,12,10,13,14,0,79344257,17708016,903598904,1000000000,2796291660544,(4648615314295/1091510927263531008),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem uBMB : Valid uANs ∧ Priced uANs :=
  ub9 uANs (by decide +kernel) (ub8 uANs ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYb:Covers 12 10 13 14 0 (8575/512) (17293/1024):=
  cover_leaf uANs uBMB.1 uBMB.2
def uANt:Plan:=⟨(17293/1024),(4359/256),1,10,12,10,13,14,0,79197826,17854447,900258424,1000000000,2796291660544,(4645243741945/1087475762539266048),⟨0,0,0,0,0,38230614,0,2730759⟩⟩
private theorem uBMC : Valid uANt ∧ Priced uANt :=
  ub9 uANt (by decide +kernel) (ub8 uANt ⟨0,0,38230614,0,0⟩ ⟨0,0,38230614,0,0⟩ (by decide +kernel))
theorem uDYc:Covers 12 10 13 14 0 (17293/1024) (4359/256):=
  cover_leaf uANt uBMC.1 uBMC.2
theorem uDYa:Covers 12 10 13 14 0 (8575/512) (4359/256):= (join uDYb uDYc)
def uANu:Plan:=⟨(4359/256),(82837421/4194300),0,6,12,10,13,14,0,70895039,20709356,880722962,1000000000,2031749998720,(271108444379/118208634957070336),⟨0,0,0,0,0,107855903,0,7703994⟩⟩
private theorem uBMD : Valid uANu ∧ Priced uANu :=
  ub9 uANu (by decide +kernel) (ub8 uANu ⟨0,0,107855903,0,0⟩ ⟨0,0,107855903,0,0⟩ (by decide +kernel))
theorem uDYd:Covers 12 10 13 14 0 (4359/256) (82837421/4194300):=
  cover_leaf uANu uBMD.1 uBMD.2
theorem uBiw:Covers 12 10 13 14 0 (14680048/1048575) (82837421/4194300):= (join (join (join (join uDYC uDYe) (join uDYh uDYk)) (join (join uDYn uDYq) (join uDYt (join uDYw uDYz)))) (join (join (join uDY2 uDYF) (join uDYI (join uDYL uDYO))) (join (join uDYR uDYU) (join uDYX (join uDYa uDYd)))))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uALH:Plan:=⟨(10485748/1048575),(5426375113/536870400),2,6,8,4,7,10,0,78381049,10598389,1140608659,1000000000,2253000000000,(2441984234509/688904562366480384),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem uBJa : Valid uALH ∧ Priced uALH :=
  ub9 uALH (by decide +kernel) (ub8 uALH ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem uDUm:Covers 8 4 7 10 0 (10485748/1048575) (5426375113/536870400):=
  cover_leaf uALH uBJa.1 uBJa.2
def uALI:Plan:=⟨(5426375113/536870400),(2615/256),2,10,8,4,7,10,0,101787447,10711030,942049954,1000000000,3523857142272,(708815051837/94829853366288384),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJb : Valid uALI ∧ Priced uALI :=
  ub9 uALI (by decide +kernel) (ub8 uALI ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUn:Covers 8 4 7 10 0 (5426375113/536870400) (2615/256):=
  cover_leaf uALI uBJb.1 uBJb.2
theorem uDUl:Covers 8 4 7 10 0 (10485748/1048575) (2615/256):= (join uDUm uDUn)
def uALJ:Plan:=⟨(2615/256),(2639/256),2,10,8,4,7,10,0,101590839,10809334,938419701,1000000000,3523857142272,(33119667895/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJc : Valid uALJ ∧ Priced uALJ :=
  ub9 uALJ (by decide +kernel) (ub8 uALJ ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUp:Covers 8 4 7 10 0 (2615/256) (2639/256):=
  cover_leaf uALJ uBJc.1 uBJc.2
def uALK:Plan:=⟨(2639/256),(2663/256),2,10,8,4,7,10,0,101394231,10907638,938419701,1000000000,3523857142272,(33090434743/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJd : Valid uALK ∧ Priced uALK :=
  ub9 uALK (by decide +kernel) (ub8 uALK ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUq:Covers 8 4 7 10 0 (2639/256) (2663/256):=
  cover_leaf uALK uBJd.1 uBJd.2
theorem uDUo:Covers 8 4 7 10 0 (2615/256) (2663/256):= (join uDUp uDUq)
def uALL:Plan:=⟨(2663/256),(2687/256),2,10,8,4,7,10,0,101197623,11005942,938419701,1000000000,3523857142272,(33061201591/4428019693780992),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJe : Valid uALL ∧ Priced uALL :=
  ub9 uALL (by decide +kernel) (ub8 uALL ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUs:Covers 8 4 7 10 0 (2663/256) (2687/256):=
  cover_leaf uALL uBJe.1 uBJe.2
def uALM:Plan:=⟨(2687/256),(2711/256),2,10,8,4,7,10,0,101001015,11104246,934817319,1000000000,3523857142272,(33031968439/4411021522894848),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJf : Valid uALM ∧ Priced uALM :=
  ub9 uALM (by decide +kernel) (ub8 uALM ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUt:Covers 8 4 7 10 0 (2687/256) (2711/256):=
  cover_leaf uALM uBJf.1 uBJf.2
theorem uDUr:Covers 8 4 7 10 0 (2663/256) (2711/256):= (join uDUs uDUt)
def uALN:Plan:=⟨(2711/256),(5469/512),2,10,8,4,7,10,0,100808503,11200502,934817319,1000000000,3523857142272,(33003344311/4411021522894848),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJg : Valid uALN ∧ Priced uALN :=
  ub9 uALN (by decide +kernel) (ub8 uALN ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUv:Covers 8 4 7 10 0 (2711/256) (5469/512):=
  cover_leaf uALN uBJg.1 uBJg.2
def uALO:Plan:=⟨(5469/512),(1379/128),2,10,8,4,7,10,0,100615991,11296758,931242489,1000000000,3523857142272,(1052797554667/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJh : Valid uALO ∧ Priced uALO :=
  ub9 uALO (by decide +kernel) (ub8 uALO ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUw:Covers 8 4 7 10 0 (5469/512) (1379/128):=
  cover_leaf uALO uBJh.1 uBJh.2
theorem uDUu:Covers 8 4 7 10 0 (2711/256) (1379/128):= (join uDUv uDUw)
def uALP:Plan:=⟨(1379/128),(11125/1024),2,10,8,4,7,10,0,100425527,11391990,931242489,1000000000,3523857142272,(1051910944747/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJi : Valid uALP ∧ Priced uALP :=
  ub9 uALP (by decide +kernel) (ub8 uALP ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUy:Covers 8 4 7 10 0 (1379/128) (11125/1024):=
  cover_leaf uALP uBJi.1 uBJi.2
def uALQ:Plan:=⟨(11125/1024),(5609/512),2,10,8,4,7,10,0,100235063,11487222,931242489,1000000000,3523857142272,(1051024334827/140612907476975616),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem uBJj : Valid uALQ ∧ Priced uALQ :=
  ub9 uALQ (by decide +kernel) (ub8 uALQ ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem uDUz:Covers 8 4 7 10 0 (11125/1024) (5609/512):=
  cover_leaf uALQ uBJj.1 uBJj.2
theorem uDUx:Covers 8 4 7 10 0 (1379/128) (5609/512):= (join uDUy uDUz)
def uALR:Plan:=⟨(5609/512),(11313/1024),2,10,8,4,7,10,0,100040505,11584501,927694895,1000000000,3520682537280,(350039555779/46692412906536960),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJk : Valid uALR ∧ Priced uALR :=
  ub9 uALR (by decide +kernel) (ub8 uALR ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU1:Covers 8 4 7 10 0 (5609/512) (11313/1024):=
  cover_leaf uALR uBJk.1 uBJk.2
def uALS:Plan:=⟨(11313/1024),(713/64),2,10,8,4,7,10,0,99845945,11681781,927694895,1000000000,3520682537280,(1049212990537/140077238719610880),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJl : Valid uALS ∧ Priced uALS :=
  ub9 uALS (by decide +kernel) (ub8 uALS ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU2:Covers 8 4 7 10 0 (11313/1024) (713/64):=
  cover_leaf uALS uBJl.1 uBJl.2
theorem uDU0:Covers 8 4 7 10 0 (5609/512) (713/64):= (join uDU1 uDU2)
def uALT:Plan:=⟨(713/64),(11509/1024),2,10,8,4,7,10,0,99639097,11785205,927694895,1000000000,3520682537280,(1048250113097/140077238719610880),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJm : Valid uALT ∧ Priced uALT :=
  ub9 uALT (by decide +kernel) (ub8 uALT ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU4:Covers 8 4 7 10 0 (713/64) (11509/1024):=
  cover_leaf uALT uBJm.1 uBJm.2
def uALU:Plan:=⟨(11509/1024),(5805/512),2,10,8,4,7,10,0,99432249,11888629,924174229,1000000000,3520682537280,(116106418919/15505070661566464),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJn : Valid uALU ∧ Priced uALU :=
  ub9 uALU (by decide +kernel) (ub8 uALU ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU5:Covers 8 4 7 10 0 (11509/1024) (5805/512):=
  cover_leaf uALU uBJn.1 uBJn.2
theorem uDU3:Covers 8 4 7 10 0 (713/64) (5805/512):= (join uDU4 uDU5)
def uALV:Plan:=⟨(5805/512),(2929/256),2,10,8,4,7,10,0,99215161,11997173,924174229,1000000000,3520682537280,(1043968066079/139545635954098176),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJo : Valid uALV ∧ Priced uALV :=
  ub9 uALV (by decide +kernel) (ub8 uALV ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU7:Covers 8 4 7 10 0 (5805/512) (2929/256):=
  cover_leaf uALV uBJo.1 uBJo.2
def uALW:Plan:=⟨(2929/256),(5911/512),2,10,8,4,7,10,0,98998073,12105717,920680183,1000000000,3520682537280,(1042978361887/139018052673994752),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem uBJp : Valid uALW ∧ Priced uALW :=
  ub9 uALW (by decide +kernel) (ub8 uALW ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem uDU8:Covers 8 4 7 10 0 (2929/256) (5911/512):=
  cover_leaf uALW uBJp.1 uBJp.2
theorem uDU6:Covers 8 4 7 10 0 (5805/512) (5911/512):= (join uDU7 uDU8)
def uALX:Plan:=⟨(5911/512),(1979/100),0,6,8,4,7,10,0,70895039,20751300,880722962,1000000000,1701857140672,(271108444379/118208634957070336),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem uBJq : Valid uALX ∧ Priced uALX :=
  ub9 uALX (by decide +kernel) (ub8 uALX ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem uDU9:Covers 8 4 7 10 0 (5911/512) (1979/100):=
  cover_leaf uALX uBJq.1 uBJq.2
theorem uBio:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join uDUl uDUo) (join uDUr uDUu)) (join (join uDUx uDU0) (join uDU3 (join uDU6 uDU9))))
def uALY:Plan:=⟨(527/50),(136081/12800),2,10,8,6,9,10,1,100914017,11147745,934817319,1000000000,3524124993472,(264152263391/35288172183158784),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJr : Valid uALY ∧ Priced uALY :=
  ub9 uALY (by decide +kernel) (ub8 uALY ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVB:Covers 8 6 9 10 1 (527/50) (136081/12800):=
  cover_leaf uALY uBJr.1 uBJr.2
def uALZ:Plan:=⟨(136081/12800),(2745/256),2,10,8,6,9,10,1,100722487,11243510,934817319,1000000000,3524124993472,(32990554807/4411021522894848),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJs : Valid uALZ ∧ Priced uALZ :=
  ub9 uALZ (by decide +kernel) (ub8 uALZ ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVC:Covers 8 6 9 10 1 (136081/12800) (2745/256):=
  cover_leaf uALZ uBJs.1 uBJs.2
theorem uDVA:Covers 8 6 9 10 1 (527/50) (2745/256):= (join uDVB uDVC)
def uALd:Plan:=⟨(2745/256),(11073/1024),2,10,8,6,9,10,1,100532023,11338742,931242489,1000000000,3524124993472,(1052406683627/140612907476975616),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJw : Valid uALd ∧ Priced uALd :=
  ub9 uALd (by decide +kernel) (ub8 uALd ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVI:Covers 8 6 9 10 1 (2745/256) (11073/1024):=
  cover_leaf uALd uBJw.1 uBJw.2
def uALe:Plan:=⟨(11073/1024),(5583/512),2,10,8,6,9,10,1,100341559,11433974,931242489,1000000000,3524124993472,(1051520073707/140612907476975616),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem uBJx : Valid uALe ∧ Priced uALe :=
  ub9 uALe (by decide +kernel) (ub8 uALe ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem uDVJ:Covers 8 6 9 10 1 (11073/1024) (5583/512):=
  cover_leaf uALe uBJx.1 uBJx.2
theorem uDVH:Covers 8 6 9 10 1 (2745/256) (5583/512):= (join uDVI uDVJ)
def uALf:Plan:=⟨(5583/512),(11259/1024),2,10,8,6,9,10,1,100151095,11529206,931242489,1000000000,3521694439680,(1050633463787/140612907476975616),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJy : Valid uALf ∧ Priced uALf :=
  ub9 uALf (by decide +kernel) (ub8 uALf ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVL:Covers 8 6 9 10 1 (5583/512) (11259/1024):=
  cover_leaf uALf uBJy.1 uBJy.2
def uALg:Plan:=⟨(11259/1024),(1419/128),2,10,8,6,9,10,1,99960633,11624437,927694895,1000000000,3521694439680,(116638540353/15564137635512320),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJz : Valid uALg ∧ Priced uALg :=
  ub9 uALg (by decide +kernel) (ub8 uALg ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVM:Covers 8 6 9 10 1 (11259/1024) (1419/128):=
  cover_leaf uALg uBJz.1 uBJz.2
theorem uDVK:Covers 8 6 9 10 1 (5583/512) (1419/128):= (join uDVL uDVM)
def uALh:Plan:=⟨(1419/128),(5725/512),2,10,8,6,9,10,1,99759929,11724789,927694895,1000000000,3524124991488,(1048812586057/140077238719610880),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ0 : Valid uALh ∧ Priced uALh :=
  ub9 uALh (by decide +kernel) (ub8 uALh ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVO:Covers 8 6 9 10 1 (1419/128) (5725/512):=
  cover_leaf uALh uBJ0.1 uBJ0.2
def uALi:Plan:=⟨(5725/512),(2887/256),2,10,8,6,9,10,1,99559225,11825141,924174229,1000000000,3524124991488,(1045536653855/139545635954098176),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ1 : Valid uALi ∧ Priced uALi :=
  ub9 uALi (by decide +kernel) (ub8 uALi ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVP:Covers 8 6 9 10 1 (5725/512) (2887/256):=
  cover_leaf uALi uBJ1.1 uBJ1.2
theorem uDVN:Covers 8 6 9 10 1 (1419/128) (2887/256):= (join uDVO uDVP)
def uALj:Plan:=⟨(2887/256),(11651/1024),2,10,8,6,9,10,1,99348281,11930613,924174229,1000000000,3521694439680,(1044574960159/139545635954098176),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJ2 : Valid uALj ∧ Priced uALj :=
  ub9 uALj (by decide +kernel) (ub8 uALj ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVR:Covers 8 6 9 10 1 (2887/256) (11651/1024):=
  cover_leaf uALj uBJ2.1 uBJ2.2
def uALk:Plan:=⟨(11651/1024),(5877/512),2,10,8,6,9,10,1,99137337,12036085,924174229,1000000000,3521694439680,(115957029607/15505070661566464),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem uBJ3 : Valid uALk ∧ Priced uALk :=
  ub9 uALk (by decide +kernel) (ub8 uALk ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem uDVS:Covers 8 6 9 10 1 (11651/1024) (5877/512):=
  cover_leaf uALk uBJ3.1 uBJ3.2
theorem uDVQ:Covers 8 6 9 10 1 (2887/256) (5877/512):= (join uDVR uDVS)
def uALl:Plan:=⟨(5877/512),(11861/1024),2,10,8,6,9,10,1,98918201,12145653,920680183,1000000000,3524124991488,(1042614225439/139018052673994752),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ4 : Valid uALl ∧ Priced uALl :=
  ub9 uALl (by decide +kernel) (ub8 uALl ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVU:Covers 8 6 9 10 1 (5877/512) (11861/1024):=
  cover_leaf uALl uBJ4.1 uBJ4.2
def uALm:Plan:=⟨(11861/1024),(187/16),2,10,8,6,9,10,1,98699065,12255221,920680183,1000000000,3524124991488,(1041615184415/139018052673994752),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ5 : Valid uALm ∧ Priced uALm :=
  ub9 uALm (by decide +kernel) (ub8 uALm ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVV:Covers 8 6 9 10 1 (11861/1024) (187/16):=
  cover_leaf uALm uBJ5.1 uBJ5.2
theorem uDVT:Covers 8 6 9 10 1 (5877/512) (187/16):= (join uDVU uDVV)
def uALn:Plan:=⟨(187/16),(12079/1024),2,10,8,6,9,10,1,98471737,12368885,917212458,1000000000,3524124991488,(2076584372701/276988887463624704),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ6 : Valid uALn ∧ Priced uALn :=
  ub9 uALn (by decide +kernel) (ub8 uALn ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVX:Covers 8 6 9 10 1 (187/16) (12079/1024):=
  cover_leaf uALn uBJ6.1 uBJ6.2
def uALo:Plan:=⟨(12079/1024),(6095/512),2,10,8,6,9,10,1,98244409,12482549,917212458,1000000000,3524124991488,(2074557431005/276988887463624704),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem uBJ7 : Valid uALo ∧ Priced uALo :=
  ub9 uALo (by decide +kernel) (ub8 uALo ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem uDVY:Covers 8 6 9 10 1 (12079/1024) (6095/512):=
  cover_leaf uALo uBJ7.1 uBJ7.2
theorem uDVW:Covers 8 6 9 10 1 (187/16) (6095/512):= (join uDVX uDVY)
def uALp:Plan:=⟨(6095/512),(769/64),2,10,8,6,9,10,1,98010939,12599284,913770758,1000000000,3524124991488,(8289902899735/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBJ8 : Valid uALp ∧ Priced uALp :=
  ub9 uALp (by decide +kernel) (ub8 uALp ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVa:Covers 8 6 9 10 1 (6095/512) (769/64):=
  cover_leaf uALp uBJ8.1 uBJ8.2
def uALq:Plan:=⟨(769/64),(6209/512),2,10,8,6,9,10,1,97777467,12716020,913770758,1000000000,3524124991488,(8281576004119/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBJ9 : Valid uALq ∧ Priced uALq :=
  ub9 uALq (by decide +kernel) (ub8 uALq ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVb:Covers 8 6 9 10 1 (769/64) (6209/512):=
  cover_leaf uALq uBJ9.1 uBJ9.2
theorem uDVZ:Covers 8 6 9 10 1 (6095/512) (6209/512):= (join uDVa uDVb)
def uALr:Plan:=⟨(6209/512),(12533/1024),2,10,8,6,9,10,1,97541947,12833780,913770758,1000000000,3524124991488,(8273176065559/1103798115464380416),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKA : Valid uALr ∧ Priced uALr :=
  ub9 uALr (by decide +kernel) (ub8 uALr ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVd:Covers 8 6 9 10 1 (6209/512) (12533/1024):=
  cover_leaf uALr uBKA.1 uBKA.2
def uALs:Plan:=⟨(12533/1024),(1581/128),2,10,8,6,9,10,1,97306427,12951540,910354789,1000000000,3524124991488,(687247326451/91639313590124544),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKB : Valid uALs ∧ Priced uALs :=
  ub9 uALs (by decide +kernel) (ub8 uALs ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVe:Covers 8 6 9 10 1 (12533/1024) (1581/128):=
  cover_leaf uALs uBKB.1 uBKB.2
theorem uDVc:Covers 8 6 9 10 1 (6209/512) (1581/128):= (join uDVd uDVe)
def uALt:Plan:=⟨(1581/128),(12763/1024),2,10,8,6,9,10,1,97070907,13069300,910354789,1000000000,3524124991488,(686562081011/91639313590124544),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKC : Valid uALt ∧ Priced uALt :=
  ub9 uALt (by decide +kernel) (ub8 uALt ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVg:Covers 8 6 9 10 1 (1581/128) (12763/1024):=
  cover_leaf uALt uBKC.1 uBKC.2
def uALu:Plan:=⟨(12763/1024),(6439/512),2,10,8,6,9,10,1,96835387,13187060,906964266,1000000000,3524124991488,(228625611857/30432670789926912),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem uBKD : Valid uALu ∧ Priced uALu :=
  ub9 uALu (by decide +kernel) (ub8 uALu ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem uDVh:Covers 8 6 9 10 1 (12763/1024) (6439/512):=
  cover_leaf uALu uBKD.1 uBKD.2
theorem uDVf:Covers 8 6 9 10 1 (1581/128) (6439/512):= (join uDVg uDVh)
def uALa:Plan:=⟨(6439/512),(13001/1024),1,8,8,6,9,10,1,77831341,13313012,1042911918,1000000000,2292999998848,(2048745919177/629897706621370368),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem uBJt : Valid uALa ∧ Priced uALa :=
  ub9 uALa (by decide +kernel) (ub8 uALa ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem uDVE:Covers 8 6 9 10 1 (6439/512) (13001/1024):=
  cover_leaf uALa uBJt.1 uBJt.2
def uALb:Plan:=⟨(13001/1024),(3281/256),1,8,8,6,9,10,1,77705389,13438964,1042911918,1000000000,2292999998848,(2047333871305/629897706621370368),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem uBJu : Valid uALb ∧ Priced uALb :=
  ub9 uALb (by decide +kernel) (ub8 uALb ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem uDVF:Covers 8 6 9 10 1 (13001/1024) (3281/256):=
  cover_leaf uALb uBJu.1 uBJu.2
theorem uDVD:Covers 8 6 9 10 1 (6439/512) (3281/256):= (join uDVE uDVF)
def uALc:Plan:=⟨(3281/256),(74448821/4194300),0,6,8,6,9,10,1,70895039,18612206,934817319,1000000000,1765874998656,(271108444379/125469056651231232),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem uBJv : Valid uALc ∧ Priced uALc :=
  ub9 uALc (by decide +kernel) (ub8 uALc ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem uDVG:Covers 8 6 9 10 1 (3281/256) (74448821/4194300):=
  cover_leaf uALc uBJv.1 uBJv.2
theorem uBip:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join uDVA (join uDVH uDVK)) (join uDVN (join uDVQ uDVT))) (join (join uDVW (join uDVZ uDVc)) (join uDVf (join uDVD uDVG))))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uAO0:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,9,10,0,102043449,10583029,942049954,1000000000,3524571428608,(2838575305247/379319413465153536),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem uBNJ : Valid uAO0 ∧ Priced uAO0 :=
  ub9 uAO0 (by decide +kernel) (ub8 uAO0 ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem uDZ5:Covers 8 4 9 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAO0 uBNJ.1 uBNJ.2
def uAO1:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,9,10,0,101848887,10680310,942049954,1000000000,3524571430400,(709013956157/94829853366288384),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNK : Valid uAO1 ∧ Priced uAO1 :=
  ub9 uAO1 (by decide +kernel) (ub8 uAO1 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ6:Covers 8 4 9 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAO1 uBNK.1 uBNK.2
theorem uDZ4:Covers 8 4 9 10 0 (10485748/1048575) (5215/512):= (join uDZ5 uDZ6)
def uAO2:Plan:=⟨(5215/512),(5263/512),2,10,8,4,9,10,0,101652279,10778614,938419701,1000000000,3524571430400,(33128803255/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNL : Valid uAO2 ∧ Priced uAO2 :=
  ub9 uAO2 (by decide +kernel) (ub8 uAO2 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ8:Covers 8 4 9 10 0 (5215/512) (5263/512):=
  cover_leaf uAO2 uBNL.1 uBNL.2
def uAO3:Plan:=⟨(5263/512),(5311/512),2,10,8,4,9,10,0,101455671,10876918,938419701,1000000000,3524571430400,(33099570103/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNM : Valid uAO3 ∧ Priced uAO3 :=
  ub9 uAO3 (by decide +kernel) (ub8 uAO3 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDZ9:Covers 8 4 9 10 0 (5263/512) (5311/512):=
  cover_leaf uAO3 uBNM.1 uBNM.2
theorem uDZ7:Covers 8 4 9 10 0 (5215/512) (5311/512):= (join uDZ8 uDZ9)
def uAO4:Plan:=⟨(5311/512),(10717/1024),2,10,8,4,9,10,0,101261111,10974198,938419701,1000000000,3524571430400,(33070641463/4428019693780992),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNN : Valid uAO4 ∧ Priced uAO4 :=
  ub9 uAO4 (by decide +kernel) (ub8 uAO4 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaB:Covers 8 4 9 10 0 (5311/512) (10717/1024):=
  cover_leaf uAO4 uBNN.1 uBNN.2
def uAO5:Plan:=⟨(10717/1024),(2703/256),2,10,8,4,9,10,0,101066551,11071478,934817319,1000000000,3524571430400,(33041712823/4411021522894848),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNO : Valid uAO5 ∧ Priced uAO5 :=
  ub9 uAO5 (by decide +kernel) (ub8 uAO5 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaC:Covers 8 4 9 10 0 (10717/1024) (2703/256):=
  cover_leaf uAO5 uBNO.1 uBNO.2
theorem uDaA:Covers 8 4 9 10 0 (5311/512) (2703/256):= (join uDaB uDaC)
def uAO6:Plan:=⟨(2703/256),(107/10),2,10,8,4,9,10,0,100770001,11219753,934817319,1000000000,3524571430400,(263980956359/35288172183158784),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem uBNP : Valid uAO6 ∧ Priced uAO6 :=
  ub9 uAO6 (by decide +kernel) (ub8 uAO6 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem uDaD:Covers 8 4 9 10 0 (2703/256) (107/10):=
  cover_leaf uAO6 uBNP.1 uBNP.2
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join uDZ4 uDZ7) (join uDaA uDaD))
def uAO7:Plan:=⟨(9437173/1048575),(9742309301/1073740800),2,10,6,4,8,9,0,104181559,9513974,956856253,1000000000,3480769238208,(8640752469955/1155843650702278656),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem uBNQ : Valid uAO7 ∧ Priced uAO7 :=
  ub9 uAO7 (by decide +kernel) (ub8 uAO7 ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem uDaH:Covers 6 4 8 9 0 (9437173/1048575) (9742309301/1073740800):=
  cover_leaf uAO7 uBNQ.1 uBNQ.2
def uAO8:Plan:=⟨(9742309301/1073740800),(4683/512),2,10,6,4,8,9,0,104027957,9590775,956856253,1000000000,3521658249920,(8634532971373/1155843650702278656),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNR : Valid uAO8 ∧ Priced uAO8 :=
  ub9 uAO8 (by decide +kernel) (ub8 uAO8 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaI:Covers 6 4 8 9 0 (9742309301/1073740800) (4683/512):=
  cover_leaf uAO8 uBNR.1 uBNR.2
theorem uDaG:Covers 6 4 8 9 0 (9437173/1048575) (4683/512):= (join uDaH uDaI)
def uAO9:Plan:=⟨(4683/512),(9443/1024),2,10,6,4,8,9,0,103870261,9669623,956856253,1000000000,3521658249920,(8628147702637/1155843650702278656),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNS : Valid uAO9 ∧ Priced uAO9 :=
  ub9 uAO9 (by decide +kernel) (ub8 uAO9 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaK:Covers 6 4 8 9 0 (4683/512) (9443/1024):=
  cover_leaf uAO9 uBNS.1 uBNS.2
def uAPA:Plan:=⟨(9443/1024),(595/64),2,10,6,4,8,9,0,103712565,9748471,953111215,1000000000,3521658249920,(68265019061/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNT : Valid uAPA ∧ Priced uAPA :=
  ub9 uAPA (by decide +kernel) (ub8 uAPA ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaL:Covers 6 4 8 9 0 (9443/1024) (595/64):=
  cover_leaf uAPA uBNT.1 uBNT.2
theorem uDaJ:Covers 6 4 8 9 0 (4683/512) (595/64):= (join uDaK uDaL)
def uAPB:Plan:=⟨(595/64),(4801/512),2,10,6,4,8,9,0,103544629,9832439,953111215,1000000000,3521658249920,(68212119221/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNU : Valid uAPB ∧ Priced uAPB :=
  ub9 uAPB (by decide +kernel) (ub8 uAPB ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaN:Covers 6 4 8 9 0 (595/64) (4801/512):=
  cover_leaf uAPB uBNU.1 uBNU.2
def uAPC:Plan:=⟨(4801/512),(2421/256),2,10,6,4,8,9,0,103376693,9916407,953111215,1000000000,3521658249920,(68159219381/9137458700615680),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNV : Valid uAPC ∧ Priced uAPC :=
  ub9 uAPC (by decide +kernel) (ub8 uAPC ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaO:Covers 6 4 8 9 0 (4801/512) (2421/256):=
  cover_leaf uAPC uBNV.1 uBNV.2
theorem uDaM:Covers 6 4 8 9 0 (595/64) (2421/256):= (join uDaN uDaO)
def uAPD:Plan:=⟨(2421/256),(2377/250),2,10,6,4,8,9,0,103269803,9969852,949395379,1000000000,3521658249920,(1258255523/168107771428864),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem uBNW : Valid uAPD ∧ Priced uAPD :=
  ub9 uAPD (by decide +kernel) (ub8 uAPD ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem uDaP:Covers 6 4 8 9 0 (2421/256) (2377/250):=
  cover_leaf uAPD uBNW.1 uBNW.2
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join uDaG uDaJ) (join uDaM uDaP))
def uAPE:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,6,8,0,106311477,8449015,972135407,1000000000,3458333336896,(730896759659/97858354226921472),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem uBNX : Valid uAPE ∧ Priced uAPE :=
  ub9 uAPE (by decide +kernel) (ub8 uAPE ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem uDaR:Covers 6 4 6 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPE uBNX.1 uBNX.2
def uAPF:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,6,8,0,106190643,8509432,972135407,1000000000,3458333338368,(2921888616071/391433416907685888),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNY : Valid uAPF ∧ Priced uAPF :=
  ub9 uAPF (by decide +kernel) (ub8 uAPF ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaS:Covers 6 4 6 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPF uBNY.1 uBNY.2
theorem uDaQ:Covers 6 4 6 8 0 (8388598/1048575) (4155/512):= (join uDaR uDaS)
def uAPG:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,6,8,0,106069811,8569848,972135407,1000000000,3458333338368,(8760570664853/1174300250723057664),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNZ : Valid uAPG ∧ Priced uAPG :=
  ub9 uAPG (by decide +kernel) (ub8 uAPG ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaU:Covers 6 4 6 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPG uBNZ.1 uBNZ.2
def uAPH:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,6,8,0,105948979,8630264,972135407,1000000000,3458333338368,(8755475481493/1174300250723057664),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNa : Valid uAPH ∧ Priced uAPH :=
  ub9 uAPH (by decide +kernel) (ub8 uAPH ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaV:Covers 6 4 6 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPH uBNa.1 uBNa.2
theorem uDaT:Covers 6 4 6 8 0 (4155/512) (2107/256):= (join uDaU uDaV)
def uAPI:Plan:=⟨(2107/256),(4245/512),2,10,6,4,6,8,0,105822003,8693752,968270054,1000000000,3458333338368,(727406690023/97469255053737984),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNb : Valid uAPI ∧ Priced uAPI :=
  ub9 uAPI (by decide +kernel) (ub8 uAPI ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaX:Covers 6 4 6 8 0 (2107/256) (4245/512):=
  cover_leaf uAPI uBNb.1 uBNb.2
def uAPJ:Plan:=⟨(4245/512),(1069/128),2,10,6,4,6,8,0,105695027,8757240,968270054,1000000000,3458333338368,(2180907455669/292407765161213952),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNc : Valid uAPJ ∧ Priced uAPJ :=
  ub9 uAPJ (by decide +kernel) (ub8 uAPJ ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaY:Covers 6 4 6 8 0 (4245/512) (1069/128):=
  cover_leaf uAPJ uBNc.1 uBNc.2
theorem uDaW:Covers 6 4 6 8 0 (2107/256) (1069/128):= (join uDaX uDaY)
def uAPK:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,6,8,0,105561907,8823800,968270054,1000000000,3458333338368,(128207725157/17200456774189056),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNd : Valid uAPK ∧ Priced uAPK :=
  ub9 uAPK (by decide +kernel) (ub8 uAPK ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaa:Covers 6 4 6 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPK uBNd.1 uBNd.2
def uAPL:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,6,8,0,105428787,8890360,968270054,1000000000,3458333338368,(726051733223/97469255053737984),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNe : Valid uAPL ∧ Priced uAPL :=
  ub9 uAPL (by decide +kernel) (ub8 uAPL ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDab:Covers 6 4 6 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPL uBNe.1 uBNe.2
theorem uDaZ:Covers 6 4 6 8 0 (1069/128) (4341/512):= (join uDaa uDab)
def uAPM:Plan:=⟨(4341/512),(17/2),2,10,6,4,6,8,0,105383731,8912888,964435318,1000000000,3458333338368,(311098490467/41607101952294912),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem uBNf : Valid uAPM ∧ Priced uAPM :=
  ub9 uAPM (by decide +kernel) (ub8 uAPM ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDac:Covers 6 4 6 8 0 (4341/512) (17/2):=
  cover_leaf uAPM uBNf.1 uBNf.2
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join uDaQ uDaT) (join uDaW (join uDaZ uDac)))
def uAPN:Plan:=⟨(8388598/1048575),(8651791301/1073740800),2,10,6,4,7,8,0,106311477,8449015,972135407,1000000000,3458333336896,(730896759659/97858354226921472),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem uBNg : Valid uAPN ∧ Priced uAPN :=
  ub9 uAPN (by decide +kernel) (ub8 uAPN ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem uDae:Covers 6 4 7 8 0 (8388598/1048575) (8651791301/1073740800):=
  cover_leaf uAPN uBNg.1 uBNg.2
def uAPO:Plan:=⟨(8651791301/1073740800),(4155/512),2,10,6,4,7,8,0,106190643,8509432,972135407,1000000000,3458333338368,(2921888616071/391433416907685888),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNh : Valid uAPO ∧ Priced uAPO :=
  ub9 uAPO (by decide +kernel) (ub8 uAPO ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDaf:Covers 6 4 7 8 0 (8651791301/1073740800) (4155/512):=
  cover_leaf uAPO uBNh.1 uBNh.2
theorem uDad:Covers 6 4 7 8 0 (8388598/1048575) (4155/512):= (join uDae uDaf)
def uAPP:Plan:=⟨(4155/512),(8369/1024),2,10,6,4,7,8,0,106069811,8569848,972135407,1000000000,3458333338368,(8760570664853/1174300250723057664),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNi : Valid uAPP ∧ Priced uAPP :=
  ub9 uAPP (by decide +kernel) (ub8 uAPP ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDah:Covers 6 4 7 8 0 (4155/512) (8369/1024):=
  cover_leaf uAPP uBNi.1 uBNi.2
def uAPQ:Plan:=⟨(8369/1024),(2107/256),2,10,6,4,7,8,0,105948979,8630264,972135407,1000000000,3458333338368,(8755475481493/1174300250723057664),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNj : Valid uAPQ ∧ Priced uAPQ :=
  ub9 uAPQ (by decide +kernel) (ub8 uAPQ ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDai:Covers 6 4 7 8 0 (8369/1024) (2107/256):=
  cover_leaf uAPQ uBNj.1 uBNj.2
theorem uDag:Covers 6 4 7 8 0 (4155/512) (2107/256):= (join uDah uDai)
def uAPR:Plan:=⟨(2107/256),(4245/512),2,10,6,4,7,8,0,105822003,8693752,968270054,1000000000,3458333338368,(727406690023/97469255053737984),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNk : Valid uAPR ∧ Priced uAPR :=
  ub9 uAPR (by decide +kernel) (ub8 uAPR ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDak:Covers 6 4 7 8 0 (2107/256) (4245/512):=
  cover_leaf uAPR uBNk.1 uBNk.2
def uAPS:Plan:=⟨(4245/512),(1069/128),2,10,6,4,7,8,0,105695027,8757240,968270054,1000000000,3458333338368,(2180907455669/292407765161213952),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNl : Valid uAPS ∧ Priced uAPS :=
  ub9 uAPS (by decide +kernel) (ub8 uAPS ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDal:Covers 6 4 7 8 0 (4245/512) (1069/128):=
  cover_leaf uAPS uBNl.1 uBNl.2
theorem uDaj:Covers 6 4 7 8 0 (2107/256) (1069/128):= (join uDak uDal)
def uAPT:Plan:=⟨(1069/128),(8617/1024),2,10,6,4,7,8,0,105561907,8823800,968270054,1000000000,3458333338368,(128207725157/17200456774189056),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNm : Valid uAPT ∧ Priced uAPT :=
  ub9 uAPT (by decide +kernel) (ub8 uAPT ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDan:Covers 6 4 7 8 0 (1069/128) (8617/1024):=
  cover_leaf uAPT uBNm.1 uBNm.2
def uAPU:Plan:=⟨(8617/1024),(4341/512),2,10,6,4,7,8,0,105428787,8890360,968270054,1000000000,3458333338368,(726051733223/97469255053737984),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNn : Valid uAPU ∧ Priced uAPU :=
  ub9 uAPU (by decide +kernel) (ub8 uAPU ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDao:Covers 6 4 7 8 0 (8617/1024) (4341/512):=
  cover_leaf uAPU uBNn.1 uBNn.2
theorem uDam:Covers 6 4 7 8 0 (1069/128) (4341/512):= (join uDan uDao)
def uAPV:Plan:=⟨(4341/512),(17/2),2,10,6,4,7,8,0,105383731,8912888,964435318,1000000000,3458333338368,(311098490467/41607101952294912),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem uBNo : Valid uAPV ∧ Priced uAPV :=
  ub9 uAPV (by decide +kernel) (ub8 uAPV ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem uDap:Covers 6 4 7 8 0 (4341/512) (17/2):=
  cover_leaf uAPV uBNo.1 uBNo.2
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join uDad uDag) (join uDaj (join uDam uDap)))
def uAPW:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,10,12,0,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNp : Valid uAPW ∧ Priced uAPW :=
  ub9 uAPW (by decide +kernel) (ub8 uAPW ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDar:Covers 10 6 10 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAPW uBNp.1 uBNp.2
def uAPX:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,10,12,0,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNq : Valid uAPX ∧ Priced uAPX :=
  ub9 uAPX (by decide +kernel) (ub8 uAPX ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDas:Covers 10 6 10 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAPX uBNq.1 uBNq.2
theorem uDaq:Covers 10 6 10 12 0 (12582898/1048575) (783/64):= (join uDar uDas)
def uAPY:Plan:=⟨(783/64),(12649/1024),2,10,10,6,10,12,0,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNr : Valid uAPY ∧ Priced uAPY :=
  ub9 uAPY (by decide +kernel) (ub8 uAPY ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDau:Covers 10 6 10 12 0 (783/64) (12649/1024):=
  cover_leaf uAPY uBNr.1 uBNr.2
def uAPZ:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,10,12,0,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNs : Valid uAPZ ∧ Priced uAPZ :=
  ub9 uAPZ (by decide +kernel) (ub8 uAPZ ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDav:Covers 10 6 10 12 0 (12649/1024) (6385/512):=
  cover_leaf uAPZ uBNs.1 uBNs.2
theorem uDat:Covers 10 6 10 12 0 (783/64) (6385/512):= (join uDau uDav)
def uAPa:Plan:=⟨(6385/512),(25/2),2,10,10,6,10,12,0,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBNt : Valid uAPa ∧ Priced uAPa :=
  ub9 uAPa (by decide +kernel) (ub8 uAPa ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDaw:Covers 10 6 10 12 0 (6385/512) (25/2):=
  cover_leaf uAPa uBNt.1 uBNt.2
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join uDaq (join uDat uDaw))
def uAIJ:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,6,11,12,0,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGc : Valid uAIJ ∧ Priced uAIJ :=
  ub9 uAIJ (by decide +kernel) (ub8 uAIJ ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQZ:Covers 10 6 11 12 0 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIJ uBGc.1 uBGc.2
def uAIK:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,6,11,12,0,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGd : Valid uAIK ∧ Priced uAIK :=
  ub9 uAIK (by decide +kernel) (ub8 uAIK ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQa:Covers 10 6 11 12 0 (1626339697/134217600) (783/64):=
  cover_leaf uAIK uBGd.1 uBGd.2
theorem uDQY:Covers 10 6 11 12 0 (12582898/1048575) (783/64):= (join uDQZ uDQa)
def uAIL:Plan:=⟨(783/64),(12649/1024),2,10,10,6,11,12,0,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGe : Valid uAIL ∧ Priced uAIL :=
  ub9 uAIL (by decide +kernel) (ub8 uAIL ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQc:Covers 10 6 11 12 0 (783/64) (12649/1024):=
  cover_leaf uAIL uBGe.1 uBGe.2
def uAIM:Plan:=⟨(12649/1024),(6385/512),2,10,10,6,11,12,0,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGf : Valid uAIM ∧ Priced uAIM :=
  ub9 uAIM (by decide +kernel) (ub8 uAIM ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQd:Covers 10 6 11 12 0 (12649/1024) (6385/512):=
  cover_leaf uAIM uBGf.1 uBGf.2
theorem uDQb:Covers 10 6 11 12 0 (783/64) (6385/512):= (join uDQc uDQd)
def uAIN:Plan:=⟨(6385/512),(25/2),2,10,10,6,11,12,0,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem uBGg : Valid uAIN ∧ Priced uAIN :=
  ub9 uAIN (by decide +kernel) (ub8 uAIN ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem uDQe:Covers 10 6 11 12 0 (6385/512) (25/2):=
  cover_leaf uAIN uBGg.1 uBGg.2
theorem uBiK:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join uDQY (join uDQb uDQe))
def uAIO:Plan:=⟨(12582898/1048575),(1626339697/134217600),2,10,10,8,10,12,1,97797949,12705779,913770758,1000000000,3526000000000,(4141153252445/551899057732190208),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGh : Valid uAIO ∧ Priced uAIO :=
  ub9 uAIO (by decide +kernel) (ub8 uAIO ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQg:Covers 10 8 10 12 1 (12582898/1048575) (1626339697/134217600):=
  cover_leaf uAIO uBGh.1 uBGh.2
def uAIP:Plan:=⟨(1626339697/134217600),(783/64),2,10,10,8,10,12,1,97552187,12828660,913770758,1000000000,3526000000000,(8273541280279/1103798115464380416),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGi : Valid uAIP ∧ Priced uAIP :=
  ub9 uAIP (by decide +kernel) (ub8 uAIP ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQh:Covers 10 8 10 12 1 (1626339697/134217600) (783/64):=
  cover_leaf uAIP uBGi.1 uBGi.2
theorem uDQf:Covers 10 8 10 12 1 (12582898/1048575) (783/64):= (join uDQg uDQh)
def uAIQ:Plan:=⟨(783/64),(12649/1024),2,10,10,8,10,12,1,97304379,12952564,910354789,1000000000,3526000000000,(687241367795/91639313590124544),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGj : Valid uAIQ ∧ Priced uAIQ :=
  ub9 uAIQ (by decide +kernel) (ub8 uAIQ ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQj:Covers 10 8 10 12 1 (783/64) (12649/1024):=
  cover_leaf uAIQ uBGj.1 uBGj.2
def uAIR:Plan:=⟨(12649/1024),(6385/512),2,10,10,8,10,12,1,97056571,13076468,910354789,1000000000,3526000000000,(228840123473/30546437863374848),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGk : Valid uAIR ∧ Priced uAIR :=
  ub9 uAIR (by decide +kernel) (ub8 uAIR ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQk:Covers 10 8 10 12 1 (12649/1024) (6385/512):=
  cover_leaf uAIR uBGk.1 uBGk.2
theorem uDQi:Covers 10 8 10 12 1 (783/64) (6385/512):= (join uDQj uDQk)
def uAIS:Plan:=⟨(6385/512),(25/2),2,10,10,8,10,12,1,96995131,13107188,906964266,1000000000,3526000000000,(76260178971/10144223596642304),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem uBGl : Valid uAIS ∧ Priced uAIS :=
  ub9 uAIS (by decide +kernel) (ub8 uAIS ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem uDQl:Covers 10 8 10 12 1 (6385/512) (25/2):=
  cover_leaf uAIS uBGl.1 uBGl.2
theorem uBiL:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join uDQf (join uDQi uDQl))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
private theorem uBGR : Valid uAH8 ∧ Priced uAH8 :=
  ub9 uAH8 (by decide +kernel) (ub8 uAH8 ⟨0,0,427636558,0,402834974⟩ ⟨67336310,0,427636554,0,427636558⟩ (by decide +kernel))
theorem uDQJ:Covers 6 6 7 8 0 (8388598/1048575) (2165307119/268435200):=
  cover_leaf uAH8 uBGR.1 uBGR.2
def uAH9:Plan:=⟨(2165307119/268435200),(1041/128),2,10,6,6,7,8,0,106153779,8527864,972135407,1000000000,3439285727424,(2921370461831/391433416907685888),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGS : Valid uAH9 ∧ Priced uAH9 :=
  ub9 uAH9 (by decide +kernel) (ub8 uAH9 ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQK:Covers 6 6 7 8 0 (2165307119/268435200) (1041/128):=
  cover_leaf uAH9 uBGS.1 uBGS.2
theorem uDQI:Covers 6 6 7 8 0 (8388598/1048575) (1041/128):= (join uDQJ uDQK)
def uAIA:Plan:=⟨(1041/128),(4199/512),2,10,6,6,7,8,0,106010419,8599544,972135407,1000000000,3439285727424,(8758066252693/1174300250723057664),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGT : Valid uAIA ∧ Priced uAIA :=
  ub9 uAIA (by decide +kernel) (ub8 uAIA ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQM:Covers 6 6 7 8 0 (1041/128) (4199/512):=
  cover_leaf uAIA uBGT.1 uBGT.2
def uAIB:Plan:=⟨(4199/512),(2117/256),2,10,6,6,7,8,0,105867059,8671224,968270054,1000000000,3439285727424,(2182685836469/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGU : Valid uAIB ∧ Priced uAIB :=
  ub9 uAIB (by decide +kernel) (ub8 uAIB ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQN:Covers 6 6 7 8 0 (4199/512) (2117/256):=
  cover_leaf uAIB uBGU.1 uBGU.2
theorem uDQL:Covers 6 6 7 8 0 (1041/128) (2117/256):= (join uDQM uDQN)
def uAIC:Plan:=⟨(2117/256),(4271/512),2,10,6,6,7,8,0,105715507,8747000,968270054,1000000000,3439285727424,(2181119167669/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGV : Valid uAIC ∧ Priced uAIC :=
  ub9 uAIC (by decide +kernel) (ub8 uAIC ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQP:Covers 6 6 7 8 0 (2117/256) (4271/512):=
  cover_leaf uAIC uBGV.1 uBGV.2
def uAID:Plan:=⟨(4271/512),(1077/128),2,10,6,6,7,8,0,105563955,8822776,968270054,1000000000,3439285727424,(726517499623/97469255053737984),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGW : Valid uAID ∧ Priced uAID :=
  ub9 uAID (by decide +kernel) (ub8 uAID ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQQ:Covers 6 6 7 8 0 (4271/512) (1077/128):=
  cover_leaf uAID uBGW.1 uBGW.2
theorem uDQO:Covers 6 6 7 8 0 (2117/256) (1077/128):= (join uDQP uDQQ)
def uAIE:Plan:=⟨(1077/128),(8693/1024),2,10,6,6,7,8,0,105406259,8901624,968270054,1000000000,3439285727424,(2177922316469/292407765161213952),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGX : Valid uAIE ∧ Priced uAIE :=
  ub9 uAIE (by decide +kernel) (ub8 uAIE ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQS:Covers 6 6 7 8 0 (1077/128) (8693/1024):=
  cover_leaf uAIE uBGX.1 uBGX.2
def uAIF:Plan:=⟨(8693/1024),(4385/512),2,10,6,6,7,8,0,105248563,8980472,964435318,1000000000,3439285727424,(2176292134069/291249713666064384),⟨24801587,0,24801587,0,0,24801587,0,3100198⟩⟩
private theorem uBGY : Valid uAIF ∧ Priced uAIF :=
  ub9 uAIF (by decide +kernel) (ub8 uAIF ⟨0,0,24801584,0,0⟩ ⟨24801584,0,0,0,0⟩ (by decide +kernel))
theorem uDQT:Covers 6 6 7 8 0 (8693/1024) (4385/512):=
  cover_leaf uAIF uBGY.1 uBGY.2
theorem uDQR:Covers 6 6 7 8 0 (1077/128) (4385/512):= (join uDQS uDQT)
def uAIG:Plan:=⟨(4385/512),(4427/512),2,10,6,6,7,8,0,105076531,9066488,964435318,1000000000,3439285725696,(197683068479/26477246696914944),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGZ : Valid uAIG ∧ Priced uAIG :=
  ub9 uAIG (by decide +kernel) (ub8 uAIG ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQV:Covers 6 6 7 8 0 (4385/512) (4427/512):=
  cover_leaf uAIG uBGZ.1 uBGZ.2
def uAIH:Plan:=⟨(4427/512),(4469/512),2,10,6,6,7,8,0,104904499,9152504,964435318,1000000000,3439285725696,(2172735372469/291249713666064384),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGa : Valid uAIH ∧ Priced uAIH :=
  ub9 uAIH (by decide +kernel) (ub8 uAIH ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQW:Covers 6 6 7 8 0 (4427/512) (4469/512):=
  cover_leaf uAIH uBGa.1 uBGa.2
theorem uDQU:Covers 6 6 7 8 0 (4385/512) (4469/512):= (join uDQV uDQW)
def uAII:Plan:=⟨(4469/512),(89/10),2,10,6,6,7,8,0,104544871,9332318,960630837,1000000000,3439285725696,(8655463336147/1160403195499905024),⟨0,0,0,0,0,24801587,0,3100198⟩⟩
private theorem uBGb : Valid uAII ∧ Priced uAII :=
  ub9 uAII (by decide +kernel) (ub8 uAII ⟨0,0,24801584,0,0⟩ ⟨0,0,24801584,0,0⟩ (by decide +kernel))
theorem uDQX:Covers 6 6 7 8 0 (4469/512) (89/10):=
  cover_leaf uAII uBGb.1 uBGb.2
theorem cover0:Covers 6 6 7 8 0 (8388598/1048575) (89/10):= (join (join uDQI (join uDQL uDQO)) (join uDQR (join uDQU uDQX)))
def uAJN:Plan:=⟨(11534323/1048575),(5956954063/536870400),2,10,8,4,10,11,0,99940155,11634676,927694895,1000000000,3525033455552,(349883846029/46692412906536960),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHg : Valid uAJN ∧ Priced uAJN :=
  ub9 uAJN (by decide +kernel) (ub8 uAJN ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR5:Covers 8 4 10 11 0 (11534323/1048575) (5956954063/536870400):=
  cover_leaf uAJN uBHg.1 uBHg.2
def uAJO:Plan:=⟨(5956954063/536870400),(2865/256),2,10,8,4,10,11,0,99739449,11735029,927694895,1000000000,3525033455552,(116524139073/15564137635512320),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHh : Valid uAJO ∧ Priced uAJO :=
  ub9 uAJO (by decide +kernel) (ub8 uAJO ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR6:Covers 8 4 10 11 0 (5956954063/536870400) (2865/256):=
  cover_leaf uAJO uBHh.1 uBHh.2
theorem uDR4:Covers 8 4 10 11 0 (11534323/1048575) (2865/256):= (join uDR5 uDR6)
def uAJP:Plan:=⟨(2865/256),(2891/256),2,10,8,4,10,11,0,99526457,11841525,924174229,1000000000,3525033455552,(1045387264543/139545635954098176),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHi : Valid uAJP ∧ Priced uAJP :=
  ub9 uAJP (by decide +kernel) (ub8 uAJP ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR8:Covers 8 4 10 11 0 (2865/256) (2891/256):=
  cover_leaf uAJP uBHi.1 uBHi.2
def uAJQ:Plan:=⟨(2891/256),(2917/256),2,10,8,4,10,11,0,99313465,11948021,924174229,1000000000,3525033455552,(94946930365/12685966904918016),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHj : Valid uAJQ ∧ Priced uAJQ :=
  ub9 uAJQ (by decide +kernel) (ub8 uAJQ ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDR9:Covers 8 4 10 11 0 (2891/256) (2917/256):=
  cover_leaf uAJQ uBHj.1 uBHj.2
theorem uDR7:Covers 8 4 10 11 0 (2865/256) (2917/256):= (join uDR8 uDR9)
def uAJR:Plan:=⟨(2917/256),(2877/250),2,10,8,4,10,11,0,99075503,12067002,920680183,1000000000,3525033455552,(1043331365257/139018052673994752),⟨3819444,0,636574,0,2630471,3267045,0,57870⟩⟩
private theorem uBHk : Valid uAJR ∧ Priced uAJR :=
  ub9 uAJR (by decide +kernel) (ub8 uAJR ⟨0,0,3267041,0,2630471⟩ ⟨636574,0,2630467,0,2630471⟩ (by decide +kernel))
theorem uDSA:Covers 8 4 10 11 0 (2917/256) (2877/250):=
  cover_leaf uAJR uBHk.1 uBHk.2
theorem cover1:Covers 8 4 10 11 0 (11534323/1048575) (2877/250):= (join uDR4 (join uDR7 uDSA))
def uAJg:Plan:=⟨(10485748/1048575),(2723149019/268435200),1,10,8,8,9,10,1,86414972,10637301,1065732765,10000000000,25313333333056,(2458669165819/643681036680560640),⟨5358796296,570023148,1938657407,0,2180705376,1477580376,0,66550926⟩⟩
private theorem uBHz : Valid uAJg ∧ Priced uAJg :=
  ub9 uAJg (by decide +kernel) (ub8 uAJg ⟨0,0,1477580376,0,812071116⟩ ⟨1938657407,0,1477580376,0,2180705375⟩ (by decide +kernel))
theorem uDSS:Covers 8 8 9 10 1 (10485748/1048575) (2723149019/268435200):=
  cover_leaf uAJg uBHz.1 uBHz.2
def uAJh:Plan:=⟨(2723149019/268435200),(1317/128),2,8,8,8,9,10,1,89815959,10788854,1029682581,1000000000,2809857156096,(6514779055855/1243814909246963712),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBH0 : Valid uAJh ∧ Priced uAJh :=
  ub9 uAJh (by decide +kernel) (ub8 uAJh ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDST:Covers 8 8 9 10 1 (2723149019/268435200) (1317/128):=
  cover_leaf uAJh uBH0.1 uBH0.2
theorem uDSR:Covers 8 8 9 10 1 (10485748/1048575) (1317/128):= (join uDSS uDST)
def uAJt:Plan:=⟨(1317/128),(10623/1024),2,8,8,8,9,10,1,89637783,10877942,1029682581,1000000000,2809857156096,(6509485892335/1243814909246963712),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIC : Valid uAJt ∧ Priced uAJt :=
  ub9 uAJt (by decide +kernel) (ub8 uAJt ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSl:Covers 8 8 9 10 1 (1317/128) (10623/1024):=
  cover_leaf uAJt uBIC.1 uBIC.2
def uAJu:Plan:=⟨(10623/1024),(5355/512),2,8,8,8,9,10,1,89459607,10967030,1025347073,1000000000,2809857156096,(6504192728815/1238577790945591296),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBID : Valid uAJu ∧ Priced uAJu :=
  ub9 uAJu (by decide +kernel) (ub8 uAJu ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSm:Covers 8 8 9 10 1 (10623/1024) (5355/512):=
  cover_leaf uAJu uBID.1 uBID.2
theorem uDSk:Covers 8 8 9 10 1 (1317/128) (5355/512):= (join uDSl uDSm)
def uAJv:Plan:=⟨(5355/512),(10791/1024),2,8,8,8,9,10,1,89293719,11049974,1025347073,1000000000,2809857156096,(6499264611055/1238577790945591296),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIE : Valid uAJv ∧ Priced uAJv :=
  ub9 uAJv (by decide +kernel) (ub8 uAJv ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSo:Covers 8 8 9 10 1 (5355/512) (10791/1024):=
  cover_leaf uAJv uBIE.1 uBIE.2
def uAJw:Plan:=⟨(10791/1024),(1359/128),2,8,8,8,9,10,1,89127831,11132918,1025347073,1000000000,2809857156096,(1619857010459/309644447736397824),⟨0,0,0,0,7926174,26527364,0,1860119⟩⟩
private theorem uBIF : Valid uAJw ∧ Priced uAJw :=
  ub9 uAJw (by decide +kernel) (ub8 uAJw ⟨0,0,26527364,0,7926174⟩ ⟨0,0,26527364,0,7926174⟩ (by decide +kernel))
theorem uDSp:Covers 8 8 9 10 1 (10791/1024) (1359/128):=
  cover_leaf uAJw uBIF.1 uBIF.2
theorem uDSn:Covers 8 8 9 10 1 (5355/512) (1359/128):= (join uDSo uDSp)
def uAJx:Plan:=⟨(1359/128),(10955/1024),2,10,8,8,9,10,1,100773687,11217910,934817319,10000000000,35203827160320,(32998167607/4411021522894848),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIG : Valid uAJx ∧ Priced uAJx :=
  ub9 uAJx (by decide +kernel) (ub8 uAJx ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSr:Covers 8 8 9 10 1 (1359/128) (10955/1024):=
  cover_leaf uAJx uBIG.1 uBIG.2
def uAJy:Plan:=⟨(10955/1024),(5519/512),2,10,8,8,9,10,1,100603703,11302902,931242489,10000000000,35203827160320,(1052740354027/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIH : Valid uAJy ∧ Priced uAJy :=
  ub9 uAJy (by decide +kernel) (ub8 uAJy ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSs:Covers 8 8 9 10 1 (10955/1024) (5519/512):=
  cover_leaf uAJy uBIH.1 uBIH.2
theorem uDSq:Covers 8 8 9 10 1 (1359/128) (5519/512):= (join uDSr uDSs)
def uAJz:Plan:=⟨(5519/512),(1391/128),2,10,8,8,9,10,1,100419383,11395062,931242489,10000000000,35203827160320,(1051882344427/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBII : Valid uAJz ∧ Priced uAJz :=
  ub9 uAJz (by decide +kernel) (ub8 uAJz ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSu:Covers 8 8 9 10 1 (5519/512) (1391/128):=
  cover_leaf uAJz uBII.1 uBII.2
def uAJ0:Plan:=⟨(1391/128),(5609/512),2,10,8,8,9,10,1,100235063,11487222,931242489,10000000000,35203827160320,(1051024334827/140612907476975616),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIJ : Valid uAJ0 ∧ Priced uAJ0 :=
  ub9 uAJ0 (by decide +kernel) (ub8 uAJ0 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSv:Covers 8 8 9 10 1 (1391/128) (5609/512):=
  cover_leaf uAJ0 uBIJ.1 uBIJ.2
theorem uDSt:Covers 8 8 9 10 1 (5519/512) (5609/512):= (join uDSu uDSv)
def uAJ1:Plan:=⟨(5609/512),(5657/512),2,10,8,8,9,10,1,100038457,11585525,927694895,10000000000,35203827160320,(1050109133897/140077238719610880),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIK : Valid uAJ1 ∧ Priced uAJ1 :=
  ub9 uAJ1 (by decide +kernel) (ub8 uAJ1 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSx:Covers 8 8 9 10 1 (5609/512) (5657/512):=
  cover_leaf uAJ1 uBIK.1 uBIK.2
def uAJ2:Plan:=⟨(5657/512),(5705/512),2,10,8,8,9,10,1,99841849,11683829,927694895,10000000000,35203827160320,(1049193923657/140077238719610880),⟨0,0,0,0,0,18218450,0,1821845⟩⟩
private theorem uBIL : Valid uAJ2 ∧ Priced uAJ2 :=
  ub9 uAJ2 (by decide +kernel) (ub8 uAJ2 ⟨0,0,18218450,0,0⟩ ⟨0,0,18218450,0,0⟩ (by decide +kernel))
theorem uDSy:Covers 8 8 9 10 1 (5657/512) (5705/512):=
  cover_leaf uAJ2 uBIL.1 uBIL.2
theorem uDSw:Covers 8 8 9 10 1 (5609/512) (5705/512):= (join uDSx uDSy)
def uAJ3:Plan:=⟨(5705/512),(11525/1024),1,8,8,8,9,10,1,79342764,11801589,1084721336,1000000000,2251333335040,(1381097013121/436766499693133824),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIM : Valid uAJ3 ∧ Priced uAJ3 :=
  ub9 uAJ3 (by decide +kernel) (ub8 uAJ3 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS0:Covers 8 8 9 10 1 (5705/512) (11525/1024):=
  cover_leaf uAJ3 uBIM.1 uBIM.2
def uAJ4:Plan:=⟨(11525/1024),(1455/128),1,8,8,8,9,10,1,79225004,11919349,1079911038,1000000000,2251333335040,(153354800569/48314401987493888),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIN : Valid uAJ4 ∧ Priced uAJ4 :=
  ub9 uAJ4 (by decide +kernel) (ub8 uAJ4 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS1:Covers 8 8 9 10 1 (11525/1024) (1455/128):=
  cover_leaf uAJ4 uBIN.1 uBIN.2
theorem uDSz:Covers 8 8 9 10 1 (5705/512) (1455/128):= (join uDS0 uDS1)
def uAJ5:Plan:=⟨(1455/128),(11793/1024),1,8,8,8,9,10,1,79068332,12076021,1079911038,1000000000,2251333335040,(153221194169/48314401987493888),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIO : Valid uAJ5 ∧ Priced uAJ5 :=
  ub9 uAJ5 (by decide +kernel) (ub8 uAJ5 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS3:Covers 8 8 9 10 1 (1455/128) (11793/1024):=
  cover_leaf uAJ5 uBIO.1 uBIO.2
def uAJ6:Plan:=⟨(11793/1024),(5973/512),1,8,8,8,9,10,1,78911660,12232693,1075143216,1000000000,2251333335040,(153087587769/48101093242044416),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIP : Valid uAJ6 ∧ Priced uAJ6 :=
  ub9 uAJ6 (by decide +kernel) (ub8 uAJ6 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS4:Covers 8 8 9 10 1 (11793/1024) (5973/512):=
  cover_leaf uAJ6 uBIP.1 uBIP.2
theorem uDS2:Covers 8 8 9 10 1 (1455/128) (5973/512):= (join uDS3 uDS4)
def uAJ7:Plan:=⟨(5973/512),(12147/1024),1,8,8,8,9,10,1,78705836,12438517,1065732765,1000000000,2251333335040,(458736196907/143040230373457920),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIQ : Valid uAJ7 ∧ Priced uAJ7 :=
  ub9 uAJ7 (by decide +kernel) (ub8 uAJ7 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS6:Covers 8 8 9 10 1 (5973/512) (12147/1024):=
  cover_leaf uAJ7 uBIQ.1 uBIQ.2
def uAJ8:Plan:=⟨(12147/1024),(3087/256),1,8,8,8,9,10,1,78500013,12644340,1061089046,1000000000,2251333335040,(2056242400969/640876324319133696),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIR : Valid uAJ8 ∧ Priced uAJ8 :=
  ub9 uAJ8 (by decide +kernel) (ub8 uAJ8 ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDS7:Covers 8 8 9 10 1 (12147/1024) (3087/256):=
  cover_leaf uAJ8 uBIR.1 uBIR.2
theorem uDS5:Covers 8 8 9 10 1 (5973/512) (3087/256):= (join uDS6 uDS7)
def uAJ9:Plan:=⟨(3087/256),(12609/1024),1,14,8,8,9,10,1,95956509,12911604,920680183,1000000000,3139333333504,(6494412489743/1112144421391958016),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBIS : Valid uAJ9 ∧ Priced uAJ9 :=
  ub9 uAJ9 (by decide +kernel) (ub8 uAJ9 ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDS9:Covers 8 8 9 10 1 (3087/256) (12609/1024):=
  cover_leaf uAJ9 uBIS.1 uBIS.2
def uAKA:Plan:=⟨(12609/1024),(6435/512),1,14,8,8,9,10,1,95689245,13178868,913770758,1000000000,3139333333504,(6485292105743/1103798115464380416),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBIT : Valid uAKA ∧ Priced uAKA :=
  ub9 uAKA (by decide +kernel) (ub8 uAKA ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDTA:Covers 8 8 9 10 1 (12609/1024) (6435/512):=
  cover_leaf uAKA uBIT.1 uBIT.2
theorem uDS8:Covers 8 8 9 10 1 (3087/256) (6435/512):= (join uDS9 uDTA)
def uAJi:Plan:=⟨(6435/512),(13209/1024),1,14,8,8,9,10,1,95342109,13526004,906964266,1000000000,3139333333504,(119561628079/20288447193284608),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH1 : Valid uAJi ∧ Priced uAJi :=
  ub9 uAJi (by decide +kernel) (ub8 uAJi ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSV:Covers 8 8 9 10 1 (6435/512) (13209/1024):=
  cover_leaf uAJi uBH1.1 uBH1.2
def uAJj:Plan:=⟨(13209/1024),(3387/256),1,14,8,8,9,10,1,94994974,13873139,900258424,1000000000,3139333333504,(358040948927/60415320141070336),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH2 : Valid uAJj ∧ Priced uAJj :=
  ub9 uAJj (by decide +kernel) (ub8 uAJj ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSW:Covers 8 8 9 10 1 (13209/1024) (3387/256):=
  cover_leaf uAJj uBH2.1 uBH2.2
theorem uDSU:Covers 8 8 9 10 1 (6435/512) (3387/256):= (join uDSV uDSW)
def uAJk:Plan:=⟨(3387/256),(13971/1024),1,14,8,8,9,10,1,94561822,14306291,893651017,1000000000,3139333333504,(357237451967/59971904563314688),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH3 : Valid uAJk ∧ Priced uAJk :=
  ub9 uAJk (by decide +kernel) (ub8 uAJk ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSY:Covers 8 8 9 10 1 (3387/256) (13971/1024):=
  cover_leaf uAJk uBH3.1 uBH3.2
def uAJl:Plan:=⟨(13971/1024),(7197/512),1,14,8,8,9,10,1,94128671,14739442,887139893,1000000000,3139333333504,(3199606057811/535814553854803968),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH4 : Valid uAJl ∧ Priced uAJl :=
  ub9 uAJl (by decide +kernel) (ub8 uAJl ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSZ:Covers 8 8 9 10 1 (13971/1024) (7197/512):=
  cover_leaf uAJl uBH4.1 uBH4.2
theorem uDSX:Covers 8 8 9 10 1 (3387/256) (7197/512):= (join uDSY uDSZ)
def uAJm:Plan:=⟨(7197/512),(7449/512),1,14,8,8,9,10,1,93612575,15255538,877549183,1000000000,3139333333504,(3191188919123/530021958977323008),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH5 : Valid uAJm ∧ Priced uAJm :=
  ub9 uAJm (by decide +kernel) (ub8 uAJm ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSb:Covers 8 8 9 10 1 (7197/512) (7449/512):=
  cover_leaf uAJm uBH5.1 uBH5.2
def uAJn:Plan:=⟨(7449/512),(7701/512),1,14,8,8,9,10,1,93096480,15771633,868163622,1000000000,3139333333504,(793663017217/131088317486727168),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH6 : Valid uAJn ∧ Priced uAJn :=
  ub9 uAJn (by decide +kernel) (ub8 uAJn ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSc:Covers 8 8 9 10 1 (7449/512) (7701/512):=
  cover_leaf uAJn uBH6.1 uBH6.2
theorem uDSa:Covers 8 8 9 10 1 (7197/512) (7701/512):= (join uDSb uDSc)
def uAJo:Plan:=⟨(7701/512),(7985/512),1,14,8,8,9,10,1,92514848,16353265,855957444,1000000000,3139333333504,(791343759617/129245246323163136),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH7 : Valid uAJo ∧ Priced uAJo :=
  ub9 uAJo (by decide +kernel) (ub8 uAJo ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSe:Covers 8 8 9 10 1 (7701/512) (7985/512):=
  cover_leaf uAJo uBH7.1 uBH7.2
def uAJp:Plan:=⟨(7985/512),(8269/512),1,14,8,8,9,10,1,91933217,16934896,847025706,1000000000,3139333333504,(1049405203139/170528798725373952),⟨0,0,0,0,0,83912037,0,8391204⟩⟩
private theorem uBH8 : Valid uAJp ∧ Priced uAJp :=
  ub9 uAJp (by decide +kernel) (ub8 uAJp ⟨0,0,83912037,0,0⟩ ⟨0,0,83912037,0,0⟩ (by decide +kernel))
theorem uDSf:Covers 8 8 9 10 1 (7985/512) (8269/512):=
  cover_leaf uAJp uBH8.1 uBH8.2
theorem uDSd:Covers 8 8 9 10 1 (7701/512) (8269/512):= (join uDSe uDSf)
def uAJq:Plan:=⟨(8269/512),(4291/256),1,10,8,8,9,10,1,79476353,17575920,906964266,1000000000,2609111110656,(4651656824695/1095576148437368832),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem uBH9 : Valid uAJq ∧ Priced uAJq :=
  ub9 uAJq (by decide +kernel) (ub8 uAJq ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem uDSh:Covers 8 8 9 10 1 (8269/512) (4291/256):=
  cover_leaf uAJq uBH9.1 uBH9.2
def uAJr:Plan:=⟨(4291/256),(8895/512),1,10,8,8,9,10,1,78835330,18216943,893651017,1000000000,2609111110656,(662413895935/154213468877094912),⟨0,0,0,0,0,49672068,0,4967207⟩⟩
private theorem uBIA : Valid uAJr ∧ Priced uAJr :=
  ub9 uAJr (by decide +kernel) (ub8 uAJr ⟨0,0,49672068,0,0⟩ ⟨0,0,49672068,0,0⟩ (by decide +kernel))
theorem uDSi:Covers 8 8 9 10 1 (4291/256) (8895/512):=
  cover_leaf uAJr uBIA.1 uBIA.2
theorem uDSg:Covers 8 8 9 10 1 (8269/512) (8895/512):= (join uDSh uDSi)
def uAJs:Plan:=⟨(8895/512),(74448821/4194300),1,8,8,8,9,10,1,72532147,18612206,924174229,1000000000,2251333335040,(119239073965/33829245079781376),⟨0,0,0,0,0,57870370,0,5787037⟩⟩
private theorem uBIB : Valid uAJs ∧ Priced uAJs :=
  ub9 uAJs (by decide +kernel) (ub8 uAJs ⟨0,0,57870370,0,0⟩ ⟨0,0,57870370,0,0⟩ (by decide +kernel))
theorem uDSj:Covers 8 8 9 10 1 (8895/512) (74448821/4194300):=
  cover_leaf uAJs uBIB.1 uBIB.2
theorem cover2:Covers 8 8 9 10 1 (10485748/1048575) (74448821/4194300):= (join (join (join (join uDSR uDSk) (join uDSn uDSq)) (join (join uDSt uDSw) (join uDSz uDS2))) (join (join (join uDS5 uDS8) (join uDSU uDSX)) (join (join uDSa uDSd) (join uDSg uDSj))))
def uALv:Plan:=⟨(9437173/1048575),(4879018963/536870400),2,10,6,6,8,9,0,104150839,9529334,956856253,1000000000,3444999999616,(8639508586435/1155843650702278656),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKE : Valid uALv ∧ Priced uALv :=
  ub9 uALv (by decide +kernel) (ub8 uALv ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVj:Covers 6 6 8 9 0 (9437173/1048575) (4879018963/536870400):=
  cover_leaf uALv uBKE.1 uBKE.2
def uALw:Plan:=⟨(4879018963/536870400),(2349/256),2,10,6,6,8,9,0,103966517,9621495,956856253,1000000000,3444999999616,(8632045204333/1155843650702278656),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKF : Valid uALw ∧ Priced uALw :=
  ub9 uALw (by decide +kernel) (ub8 uALw ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVk:Covers 6 6 8 9 0 (4879018963/536870400) (2349/256):=
  cover_leaf uALw uBKF.1 uBKF.2
theorem uDVi:Covers 6 6 8 9 0 (9437173/1048575) (2349/256):= (join uDVj uDVk)
def uALx:Plan:=⟨(2349/256),(2373/256),2,10,6,6,8,9,0,103769909,9719799,953111215,1000000000,3444999999616,(68283082421/9137458700615680),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKG : Valid uALx ∧ Priced uALx :=
  ub9 uALx (by decide +kernel) (ub8 uALx ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVm:Covers 6 6 8 9 0 (2349/256) (2373/256):=
  cover_leaf uALx uBKG.1 uBKG.2
def uALy:Plan:=⟨(2373/256),(2397/256),2,10,6,6,8,9,0,103573301,9818103,953111215,1000000000,3444999999616,(68221150901/9137458700615680),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKH : Valid uALy ∧ Priced uALy :=
  ub9 uALy (by decide +kernel) (ub8 uALy ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVn:Covers 6 6 8 9 0 (2373/256) (2397/256):=
  cover_leaf uALy uBKH.1 uBKH.2
theorem uDVl:Covers 6 6 8 9 0 (2349/256) (2397/256):= (join uDVm uDVn)
def uALz:Plan:=⟨(2397/256),(19/2),2,10,6,6,8,9,0,103286581,9961463,949395379,1000000000,3444999999616,(476915838707/63712845371539456),⟨0,0,0,0,0,0,26041667,2893519⟩⟩
private theorem uBKI : Valid uALz ∧ Priced uALz :=
  ub9 uALz (by decide +kernel) (ub8 uALz ⟨0,0,0,26041667,0⟩ ⟨0,0,0,26041667,0⟩ (by decide +kernel))
theorem uDVo:Covers 6 6 8 9 0 (2397/256) (19/2):=
  cover_leaf uALz uBKI.1 uBKI.2
theorem cover3:Covers 6 6 8 9 0 (9437173/1048575) (19/2):= (join uDVi (join uDVl uDVo))
def uAOk:Plan:=⟨(10485748/1048575),(10837021601/1073740800),2,10,8,4,8,10,0,102043449,10583029,942049954,1000000000,3524571430400,(2838575305247/379319413465153536),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM3 : Valid uAOk ∧ Priced uAOk :=
  ub9 uAOk (by decide +kernel) (ub8 uAOk ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZl:Covers 8 4 8 10 0 (10485748/1048575) (10837021601/1073740800):=
  cover_leaf uAOk uBM3.1 uBM3.2
def uAOl:Plan:=⟨(10837021601/1073740800),(5215/512),2,10,8,4,8,10,0,101848887,10680310,942049954,1000000000,3524571430400,(709013956157/94829853366288384),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM4 : Valid uAOl ∧ Priced uAOl :=
  ub9 uAOl (by decide +kernel) (ub8 uAOl ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZm:Covers 8 4 8 10 0 (10837021601/1073740800) (5215/512):=
  cover_leaf uAOl uBM4.1 uBM4.2
theorem uDZk:Covers 8 4 8 10 0 (10485748/1048575) (5215/512):= (join uDZl uDZm)
def uAOm:Plan:=⟨(5215/512),(5263/512),2,10,8,4,8,10,0,101652279,10778614,938419701,1000000000,3524571430400,(33128803255/4428019693780992),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM5 : Valid uAOm ∧ Priced uAOm :=
  ub9 uAOm (by decide +kernel) (ub8 uAOm ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZo:Covers 8 4 8 10 0 (5215/512) (5263/512):=
  cover_leaf uAOm uBM5.1 uBM5.2
def uAOn:Plan:=⟨(5263/512),(5311/512),2,10,8,4,8,10,0,101455671,10876918,938419701,1000000000,3524571430400,(33099570103/4428019693780992),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM6 : Valid uAOn ∧ Priced uAOn :=
  ub9 uAOn (by decide +kernel) (ub8 uAOn ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZp:Covers 8 4 8 10 0 (5263/512) (5311/512):=
  cover_leaf uAOn uBM6.1 uBM6.2
theorem uDZn:Covers 8 4 8 10 0 (5215/512) (5311/512):= (join uDZo uDZp)
def uAOo:Plan:=⟨(5311/512),(21/2),2,10,8,4,8,10,0,101189431,11010038,934817319,1000000000,3524571430400,(33059983543/4411021522894848),⟨300843254,42534722,43154762,0,2553105,0,3173144,62004⟩⟩
private theorem uBM7 : Valid uAOo ∧ Priced uAOo :=
  ub9 uAOo (by decide +kernel) (ub8 uAOo ⟨0,0,0,3173144,2553104⟩ ⟨43154762,0,0,2553105,2553105⟩ (by decide +kernel))
theorem uDZq:Covers 8 4 8 10 0 (5311/512) (21/2):=
  cover_leaf uAOo uBM7.1 uBM7.2
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):= (join uDZk (join uDZn uDZq))
end ProximityPrize.SubmissionBinaryLower.uje
end
section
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
def uAKH:Plan:=⟨(403/50),(81/10),2,10,6,2,6,8,0,106222591,8493458,972135407,1000000000,3475000000000,(8767013015503/1174300250723057664),⟨195312501,0,43402778,0,0,0,43402778,5425348⟩⟩
private theorem uBIa : Valid uAKH ∧ Priced uAKH :=
  ub9 uAKH (by decide +kernel) (ub8 uAKH ⟨0,0,0,43402778,0⟩ ⟨43402778,0,0,6,0⟩ (by decide +kernel))
theorem uDTH:Covers 6 2 6 8 0 (403/50) (81/10):=
  cover_leaf uAKH uBIa.1 uBIa.2
theorem uBim:Covers 6 2 6 8 0 (403/50) (81/10):= uDTH
def uAKI:Plan:=⟨(81/10),(41771/5120),2,8,6,2,7,8,0,94284281,8554693,1065732765,1000000000,2827000000000,(2239415404957/429120691120373760),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBIb : Valid uAKI ∧ Priced uAKI :=
  ub9 uAKI (by decide +kernel) (ub8 uAKI ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDTJ:Covers 6 2 7 8 0 (81/10) (41771/5120):=
  cover_leaf uAKI uBIb.1 uBIb.2
def uAKJ:Plan:=⟨(41771/5120),(4207/512),2,8,6,2,7,8,0,94161811,8615928,1065732765,1000000000,2827000000000,(839281428397/160920259170140160),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBIc : Valid uAKJ ∧ Priced uAKJ :=
  ub9 uAKJ (by decide +kernel) (ub8 uAKJ ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDTK:Covers 6 2 7 8 0 (41771/5120) (4207/512):=
  cover_leaf uAKJ uBIc.1 uBIc.2
theorem uDTI:Covers 6 2 7 8 0 (81/10) (4207/512):= (join uDTJ uDTK)
def uAKe:Plan:=⟨(4207/512),(4237/512),2,8,6,2,7,8,0,94038931,8677368,1065732765,1000000000,2827000000000,(838780408237/160920259170140160),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBIx : Valid uAKe ∧ Priced uAKe :=
  ub9 uAKe (by decide +kernel) (ub8 uAKe ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDTq:Covers 6 2 7 8 0 (4207/512) (4237/512):=
  cover_leaf uAKe uBIx.1 uBIx.2
def uAKf:Plan:=⟨(4237/512),(4267/512),2,8,6,2,7,8,0,93916051,8738808,1065732765,1000000000,2827000000000,(838279388077/160920259170140160),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBIy : Valid uAKf ∧ Priced uAKf :=
  ub9 uAKf (by decide +kernel) (ub8 uAKf ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDTr:Covers 6 2 7 8 0 (4237/512) (4267/512):=
  cover_leaf uAKf uBIy.1 uBIy.2
theorem uDTp:Covers 6 2 7 8 0 (4207/512) (4267/512):= (join uDTq uDTr)
def uAK0:Plan:=⟨(4267/512),(4297/512),2,8,6,2,7,8,0,93793171,8800248,1061089046,1000000000,2827000000000,(837778367917/160219081079783424),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJJ : Valid uAK0 ∧ Priced uAK0 :=
  ub9 uAK0 (by decide +kernel) (ub8 uAK0 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUN:Covers 6 2 7 8 0 (4267/512) (4297/512):=
  cover_leaf uAK0 uBJJ.1 uBJJ.2
def uAK1:Plan:=⟨(4297/512),(4327/512),2,8,6,2,7,8,0,93670291,8861688,1061089046,1000000000,2827000000000,(837277347757/160219081079783424),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJK : Valid uAK1 ∧ Priced uAK1 :=
  ub9 uAK1 (by decide +kernel) (ub8 uAK1 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUO:Covers 6 2 7 8 0 (4297/512) (4327/512):=
  cover_leaf uAK1 uBJK.1 uBJK.2
theorem uDUM:Covers 6 2 7 8 0 (4267/512) (4327/512):= (join uDUN uDUO)
def uAK3:Plan:=⟨(4327/512),(1089/128),2,8,6,2,7,8,0,93551507,8921080,1061089046,1000000000,2827000000000,(92977003141/17802120119975936),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJM : Valid uAK3 ∧ Priced uAK3 :=
  ub9 uAK3 (by decide +kernel) (ub8 uAK3 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUR:Covers 6 2 7 8 0 (4327/512) (1089/128):=
  cover_leaf uAK3 uBJM.1 uBJM.2
def uAK4:Plan:=⟨(1089/128),(4385/512),2,8,6,2,7,8,0,93432723,8980472,1061089046,1000000000,2827000000000,(836308708781/160219081079783424),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJN : Valid uAK4 ∧ Priced uAK4 :=
  ub9 uAK4 (by decide +kernel) (ub8 uAK4 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUS:Covers 6 2 7 8 0 (1089/128) (4385/512):=
  cover_leaf uAK4 uBJN.1 uBJN.2
theorem uDUQ:Covers 6 2 7 8 0 (4327/512) (4385/512):= (join uDUR uDUS)
def uAK5:Plan:=⟨(4385/512),(8827/1024),2,8,6,2,7,8,0,93315987,9038840,1061089046,1000000000,2827000000000,(208445773235/40054770269945856),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJO : Valid uAK5 ∧ Priced uAK5 :=
  ub9 uAK5 (by decide +kernel) (ub8 uAK5 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUU:Covers 6 2 7 8 0 (4385/512) (8827/1024):=
  cover_leaf uAK5 uBJO.1 uBJO.2
def uAK6:Plan:=⟨(8827/1024),(2221/256),2,8,6,2,7,8,0,93199251,9097208,1056485619,1000000000,2827000000000,(208329402035/39880996719427584),⟨117187501,0,26041667,0,34288195,34288195,0,3255209⟩⟩
private theorem uBJP : Valid uAK6 ∧ Priced uAK6 :=
  ub9 uAK6 (by decide +kernel) (ub8 uAK6 ⟨0,0,34288195,0,8246523⟩ ⟨26041667,0,34288195,0,34288190⟩ (by decide +kernel))
theorem uDUV:Covers 6 2 7 8 0 (8827/1024) (2221/256):=
  cover_leaf uAK6 uBJP.1 uBJP.2
theorem uDUT:Covers 6 2 7 8 0 (4385/512) (2221/256):= (join uDUU uDUV)
def uAK7:Plan:=⟨(2221/256),(4471/512),2,10,6,2,7,8,0,104896307,9156600,964435318,1000000000,3521977777536,(28216242697/3782463813844992),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJQ : Valid uAK7 ∧ Priced uAK7 :=
  ub9 uAK7 (by decide +kernel) (ub8 uAK7 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUX:Covers 6 2 7 8 0 (2221/256) (4471/512):=
  cover_leaf uAK7 uBJQ.1 uBJQ.2
def uAK8:Plan:=⟨(4471/512),(1125/128),2,10,6,2,7,8,0,104777523,9215992,960630837,1000000000,3521977777536,(8664883648279/1160403195499905024),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJR : Valid uAK8 ∧ Priced uAK8 :=
  ub9 uAK8 (by decide +kernel) (ub8 uAK8 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUY:Covers 6 2 7 8 0 (4471/512) (1125/128):=
  cover_leaf uAK8 uBJR.1 uBJR.2
theorem uDUW:Covers 6 2 7 8 0 (2221/256) (1125/128):= (join uDUX uDUY)
def uAK9:Plan:=⟨(1125/128),(1133/128),2,10,6,2,7,8,0,104646451,9281528,960630837,1000000000,3521977777536,(8659576411927/1160403195499905024),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJS : Valid uAK9 ∧ Priced uAK9 :=
  ub9 uAK9 (by decide +kernel) (ub8 uAK9 ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUa:Covers 6 2 7 8 0 (1125/128) (1133/128):=
  cover_leaf uAK9 uBJS.1 uBJS.2
def uALA:Plan:=⟨(1133/128),(1141/128),2,10,6,2,7,8,0,104515379,9347064,960630837,1000000000,3521977777536,(8654269175575/1160403195499905024),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJT : Valid uALA ∧ Priced uALA :=
  ub9 uALA (by decide +kernel) (ub8 uALA ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUb:Covers 6 2 7 8 0 (1133/128) (1141/128):=
  cover_leaf uALA uBJT.1 uBJT.2
theorem uDUZ:Covers 6 2 7 8 0 (1125/128) (1141/128):= (join uDUa uDUb)
def uALB:Plan:=⟨(1141/128),(2299/256),2,10,6,2,7,8,0,104376115,9416696,960630837,1000000000,3521977777536,(8648630236951/1160403195499905024),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJU : Valid uALB ∧ Priced uALB :=
  ub9 uALB (by decide +kernel) (ub8 uALB ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUd:Covers 6 2 7 8 0 (1141/128) (2299/256):=
  cover_leaf uALB uBJU.1 uBJU.2
def uALC:Plan:=⟨(2299/256),(579/64),2,10,6,2,7,8,0,104236853,9486327,956856253,1000000000,3521977777536,(8642991379309/1155843650702278656),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJV : Valid uALC ∧ Priced uALC :=
  ub9 uALC (by decide +kernel) (ub8 uALC ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUe:Covers 6 2 7 8 0 (2299/256) (579/64):=
  cover_leaf uALC uBJV.1 uBJV.2
theorem uDUc:Covers 6 2 7 8 0 (1141/128) (579/64):= (join uDUd uDUe)
def uALD:Plan:=⟨(579/64),(1167/128),2,10,6,2,7,8,0,104089397,9560055,956856253,1000000000,3521977777536,(8637020738413/1155843650702278656),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJW : Valid uALD ∧ Priced uALD :=
  ub9 uALD (by decide +kernel) (ub8 uALD ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUg:Covers 6 2 7 8 0 (579/64) (1167/128):=
  cover_leaf uALD uBJW.1 uBJW.2
def uALE:Plan:=⟨(1167/128),(147/16),2,10,6,2,7,8,0,103941941,9633783,956856253,1000000000,3521977777536,(8631050097517/1155843650702278656),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJX : Valid uALE ∧ Priced uALE :=
  ub9 uALE (by decide +kernel) (ub8 uALE ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUh:Covers 6 2 7 8 0 (1167/128) (147/16):=
  cover_leaf uALE uBJX.1 uBJX.2
theorem uDUf:Covers 6 2 7 8 0 (579/64) (147/16):= (join uDUg uDUh)
def uALF:Plan:=⟨(147/16),(9485/1024),2,10,6,2,7,8,0,103784245,9712631,953111215,1000000000,3521977777536,(68287598261/9137458700615680),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJY : Valid uALF ∧ Priced uALF :=
  ub9 uALF (by decide +kernel) (ub8 uALF ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUj:Covers 6 2 7 8 0 (147/16) (9485/1024):=
  cover_leaf uALF uBJY.1 uBJY.2
def uALG:Plan:=⟨(9485/1024),(4781/512),2,10,6,2,7,8,0,103626549,9791479,953111215,1000000000,3521977777536,(68237924021/9137458700615680),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBJZ : Valid uALG ∧ Priced uALG :=
  ub9 uALG (by decide +kernel) (ub8 uALG ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDUk:Covers 6 2 7 8 0 (9485/1024) (4781/512):=
  cover_leaf uALG uBJZ.1 uBJZ.2
theorem uDUi:Covers 6 2 7 8 0 (147/16) (4781/512):= (join uDUj uDUk)
def uAKK:Plan:=⟨(4781/512),(9643/1024),2,10,6,2,7,8,0,103460661,9874423,953111215,1000000000,3521977777536,(68185669301/9137458700615680),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBId : Valid uAKK ∧ Priced uAKK :=
  ub9 uAKK (by decide +kernel) (ub8 uAKK ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTM:Covers 6 2 7 8 0 (4781/512) (9643/1024):=
  cover_leaf uAKK uBId.1 uBId.2
def uAKL:Plan:=⟨(9643/1024),(2431/256),2,10,6,2,7,8,0,103294773,9957367,953111215,1000000000,3521977777536,(68133414581/9137458700615680),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBIe : Valid uAKL ∧ Priced uAKL :=
  ub9 uAKL (by decide +kernel) (ub8 uAKL ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTN:Covers 6 2 7 8 0 (9643/1024) (2431/256):=
  cover_leaf uAKL uBIe.1 uBIe.2
theorem uDTL:Covers 6 2 7 8 0 (4781/512) (2431/256):= (join uDTM uDTN)
def uAKM:Plan:=⟨(2431/256),(613/64),2,10,6,2,7,8,0,103122741,10043383,949395379,1000000000,3521977777536,(476554571507/63712845371539456),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBIf : Valid uAKM ∧ Priced uAKM :=
  ub9 uAKM (by decide +kernel) (ub8 uAKM ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTP:Covers 6 2 7 8 0 (2431/256) (613/64):=
  cover_leaf uAKM uBIf.1 uBIf.2
def uAKN:Plan:=⟨(613/64),(2473/256),2,10,6,2,7,8,0,102950709,10129399,949395379,1000000000,3521977777536,(28010308291/3747814433619968),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBIg : Valid uAKN ∧ Priced uAKN :=
  ub9 uAKN (by decide +kernel) (ub8 uAKN ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTQ:Covers 6 2 7 8 0 (613/64) (2473/256):=
  cover_leaf uAKN uBIg.1 uBIg.2
theorem uDTO:Covers 6 2 7 8 0 (2431/256) (2473/256):= (join uDTP uDTQ)
def uAKO:Plan:=⟨(2473/256),(9979/1024),2,10,6,2,7,8,0,102772533,10218487,949395379,1000000000,3521977777536,(475782362867/63712845371539456),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBIh : Valid uAKO ∧ Priced uAKO :=
  ub9 uAKO (by decide +kernel) (ub8 uAKO ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTS:Covers 6 2 7 8 0 (2473/256) (9979/1024):=
  cover_leaf uAKO uBIh.1 uBIh.2
def uAKP:Plan:=⟨(9979/1024),(5033/512),2,10,6,2,7,8,0,102594357,10307575,945708404,1000000000,3521977777536,(2845709288393/380792500006158336),⟨293981482,40123457,42746914,0,2623457,2623457,0,327933⟩⟩
private theorem uBIi : Valid uAKP ∧ Priced uAKP :=
  ub9 uAKP (by decide +kernel) (ub8 uAKP ⟨0,0,2623457,0,0⟩ ⟨42746914,0,2623457,0,2623450⟩ (by decide +kernel))
theorem uDTT:Covers 6 2 7 8 0 (9979/1024) (5033/512):=
  cover_leaf uAKP uBIi.1 uBIi.2
theorem uDTR:Covers 6 2 7 8 0 (2473/256) (5033/512):= (join uDTS uDTT)
def uAKQ:Plan:=⟨(5033/512),(2539/256),2,10,6,2,7,8,0,102410037,10399735,945708404,1000000000,3521977777536,(2843322436553/380792500006158336),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIj : Valid uAKQ ∧ Priced uAKQ :=
  ub9 uAKQ (by decide +kernel) (ub8 uAKQ ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTV:Covers 6 2 7 8 0 (5033/512) (2539/256):=
  cover_leaf uAKQ uBIj.1 uBIj.2
def uAKR:Plan:=⟨(2539/256),(5123/512),2,10,6,2,7,8,0,102225719,10491894,942049954,1000000000,3521977777536,(710233902653/94829853366288384),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIk : Valid uAKR ∧ Priced uAKR :=
  ub9 uAKR (by decide +kernel) (ub8 uAKR ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTW:Covers 6 2 7 8 0 (2539/256) (5123/512):=
  cover_leaf uAKR uBIk.1 uBIk.2
theorem uDTU:Covers 6 2 7 8 0 (5033/512) (5123/512):= (join uDTV uDTW)
def uAKS:Plan:=⟨(5123/512),(10337/1024),2,10,6,2,7,8,0,102039351,10585078,942049954,1000000000,3521977777536,(709630559549/94829853366288384),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIl : Valid uAKS ∧ Priced uAKS :=
  ub9 uAKS (by decide +kernel) (ub8 uAKS ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTY:Covers 6 2 7 8 0 (5123/512) (10337/1024):=
  cover_leaf uAKS uBIl.1 uBIl.2
def uAKT:Plan:=⟨(10337/1024),(2607/256),2,10,6,2,7,8,0,101852983,10678262,942049954,1000000000,3521977777536,(709027216445/94829853366288384),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIm : Valid uAKT ∧ Priced uAKT :=
  ub9 uAKT (by decide +kernel) (ub8 uAKT ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTZ:Covers 6 2 7 8 0 (10337/1024) (2607/256):=
  cover_leaf uAKT uBIm.1 uBIm.2
theorem uDTX:Covers 6 2 7 8 0 (5123/512) (2607/256):= (join uDTY uDTZ)
def uAKU:Plan:=⟨(2607/256),(1315/128),2,10,6,2,7,8,0,101664567,10772470,938419701,1000000000,3521977777536,(33130630327/4428019693780992),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIn : Valid uAKU ∧ Priced uAKU :=
  ub9 uAKU (by decide +kernel) (ub8 uAKU ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTb:Covers 6 2 7 8 0 (2607/256) (1315/128):=
  cover_leaf uAKU uBIn.1 uBIn.2
def uAKV:Plan:=⟨(1315/128),(2653/256),2,10,6,2,7,8,0,101476151,10866678,938419701,1000000000,3521977777536,(33102615223/4428019693780992),⟨292013889,40779321,42091050,0,1311729,2623457,0,327933⟩⟩
private theorem uBIo : Valid uAKV ∧ Priced uAKV :=
  ub9 uAKV (by decide +kernel) (ub8 uAKV ⟨0,0,2623457,0,0⟩ ⟨42091050,0,2623457,0,1311722⟩ (by decide +kernel))
theorem uDTc:Covers 6 2 7 8 0 (1315/128) (2653/256):=
  cover_leaf uAKV uBIo.1 uBIo.2
theorem uDTa:Covers 6 2 7 8 0 (2607/256) (2653/256):= (join uDTb uDTc)
def uAKW:Plan:=⟨(2653/256),(10705/1024),2,10,6,2,7,8,0,101285687,10961910,938419701,1000000000,3521977777792,(33074295607/4428019693780992),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIp : Valid uAKW ∧ Priced uAKW :=
  ub9 uAKW (by decide +kernel) (ub8 uAKW ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTe:Covers 6 2 7 8 0 (2653/256) (10705/1024):=
  cover_leaf uAKW uBIp.1 uBIp.2
def uAKX:Plan:=⟨(10705/1024),(5399/512),2,10,6,2,7,8,0,101095223,11057142,934817319,1000000000,3521977777792,(33045975991/4411021522894848),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIq : Valid uAKX ∧ Priced uAKX :=
  ub9 uAKX (by decide +kernel) (ub8 uAKX ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTf:Covers 6 2 7 8 0 (10705/1024) (5399/512):=
  cover_leaf uAKX uBIq.1 uBIq.2
theorem uDTd:Covers 6 2 7 8 0 (2653/256) (5399/512):= (join uDTe uDTf)
def uAKY:Plan:=⟨(5399/512),(5445/512),2,10,6,2,7,8,0,100906807,11151350,934817319,1000000000,3521977777792,(33017960887/4411021522894848),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIr : Valid uAKY ∧ Priced uAKY :=
  ub9 uAKY (by decide +kernel) (ub8 uAKY ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTh:Covers 6 2 7 8 0 (5399/512) (5445/512):=
  cover_leaf uAKY uBIr.1 uBIr.2
def uAKZ:Plan:=⟨(5445/512),(5491/512),2,10,6,2,7,8,0,100718391,11245558,934817319,1000000000,3521977777792,(32989945783/4411021522894848),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIs : Valid uAKZ ∧ Priced uAKZ :=
  ub9 uAKZ (by decide +kernel) (ub8 uAKZ ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTi:Covers 6 2 7 8 0 (5445/512) (5491/512):=
  cover_leaf uAKZ uBIs.1 uBIs.2
theorem uDTg:Covers 6 2 7 8 0 (5399/512) (5491/512):= (join uDTh uDTi)
def uAKa:Plan:=⟨(5491/512),(11073/1024),2,10,6,2,7,8,0,100532023,11338742,931242489,1000000000,3521977777792,(1052406683627/140612907476975616),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIt : Valid uAKa ∧ Priced uAKa :=
  ub9 uAKa (by decide +kernel) (ub8 uAKa ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTk:Covers 6 2 7 8 0 (5491/512) (11073/1024):=
  cover_leaf uAKa uBIt.1 uBIt.2
def uAKb:Plan:=⟨(11073/1024),(2791/256),2,10,6,2,7,8,0,100345655,11431926,931242489,1000000000,3521977777792,(1051539140587/140612907476975616),⟨285455247,40779321,40779321,0,0,2623457,0,327933⟩⟩
private theorem uBIu : Valid uAKb ∧ Priced uAKb :=
  ub9 uAKb (by decide +kernel) (ub8 uAKb ⟨0,0,2623457,0,0⟩ ⟨40779321,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTl:Covers 6 2 7 8 0 (11073/1024) (2791/256):=
  cover_leaf uAKb uBIu.1 uBIu.2
theorem uDTj:Covers 6 2 7 8 0 (5491/512) (2791/256):= (join uDTk uDTl)
def uAKc:Plan:=⟨(2791/256),(11255/1024),2,10,6,2,7,8,0,100159287,11525110,931242489,1000000000,3521977777536,(186985513/25024543064064),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBIv : Valid uAKc ∧ Priced uAKc :=
  ub9 uAKc (by decide +kernel) (ub8 uAKc ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTn:Covers 6 2 7 8 0 (2791/256) (11255/1024):=
  cover_leaf uAKc uBIv.1 uBIv.2
def uAKd:Plan:=⟨(11255/1024),(5673/512),2,10,6,2,7,8,0,99972921,11618293,927694895,1000000000,3521977777536,(349934687939/46692412906536960),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBIw : Valid uAKd ∧ Priced uAKd :=
  ub9 uAKd (by decide +kernel) (ub8 uAKd ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTo:Covers 6 2 7 8 0 (11255/1024) (5673/512):=
  cover_leaf uAKd uBIw.1 uBIw.2
theorem uDTm:Covers 6 2 7 8 0 (2791/256) (5673/512):= (join uDTn uDTo)
def uAKg:Plan:=⟨(5673/512),(5721/512),2,10,6,2,7,8,0,99776313,11716597,927694895,1000000000,3521977777536,(116543205953/15564137635512320),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBIz : Valid uAKg ∧ Priced uAKg :=
  ub9 uAKg (by decide +kernel) (ub8 uAKg ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTt:Covers 6 2 7 8 0 (5673/512) (5721/512):=
  cover_leaf uAKg uBIz.1 uBIz.2
def uAKh:Plan:=⟨(5721/512),(5769/512),2,10,6,2,7,8,0,99579705,11814901,924174229,1000000000,3521977777536,(116181113575/15505070661566464),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI0 : Valid uAKh ∧ Priced uAKh :=
  ub9 uAKh (by decide +kernel) (ub8 uAKh ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTu:Covers 6 2 7 8 0 (5721/512) (5769/512):=
  cover_leaf uAKh uBI0.1 uBI0.2
theorem uDTs:Covers 6 2 7 8 0 (5673/512) (5769/512):= (join uDTt uDTu)
def uAKi:Plan:=⟨(5769/512),(1455/128),2,10,6,2,7,8,0,99370809,11919349,924174229,1000000000,3521977777536,(348225888437/46515211984699392),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI1 : Valid uAKi ∧ Priced uAKi :=
  ub9 uAKi (by decide +kernel) (ub8 uAKi ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTw:Covers 6 2 7 8 0 (5769/512) (1455/128):=
  cover_leaf uAKi uBI1.1 uBI1.2
def uAKj:Plan:=⟨(1455/128),(5871/512),2,10,6,2,7,8,0,99161913,12023797,924174229,1000000000,3521977777536,(347908436149/46515211984699392),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI2 : Valid uAKj ∧ Priced uAKj :=
  ub9 uAKj (by decide +kernel) (ub8 uAKj ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTx:Covers 6 2 7 8 0 (1455/128) (5871/512):=
  cover_leaf uAKj uBI2.1 uBI2.2
theorem uDTv:Covers 6 2 7 8 0 (5769/512) (5871/512):= (join uDTw uDTx)
def uAKk:Plan:=⟨(5871/512),(1481/128),2,10,6,2,7,8,0,98944825,12132341,920680183,1000000000,3521977777536,(1042735604255/139018052673994752),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI3 : Valid uAKk ∧ Priced uAKk :=
  ub9 uAKk (by decide +kernel) (ub8 uAKk ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDTz:Covers 6 2 7 8 0 (5871/512) (1481/128):=
  cover_leaf uAKk uBI3.1 uBI3.2
def uAKl:Plan:=⟨(1481/128),(5977/512),2,10,6,2,7,8,0,98727737,12240885,920680183,1000000000,3521977777536,(1041745900063/139018052673994752),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI4 : Valid uAKl ∧ Priced uAKl :=
  ub9 uAKl (by decide +kernel) (ub8 uAKl ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT0:Covers 6 2 7 8 0 (1481/128) (5977/512):=
  cover_leaf uAKl uBI4.1 uBI4.2
theorem uDTy:Covers 6 2 7 8 0 (5871/512) (5977/512):= (join uDTz uDT0)
def uAKm:Plan:=⟨(5977/512),(377/32),2,10,6,2,7,8,0,98502457,12353525,917212458,1000000000,3521977777536,(2076858283741/276988887463624704),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI5 : Valid uAKm ∧ Priced uAKm :=
  ub9 uAKm (by decide +kernel) (ub8 uAKm ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT2:Covers 6 2 7 8 0 (5977/512) (377/32):=
  cover_leaf uAKm uBI5.1 uBI5.2
def uAKn:Plan:=⟨(377/32),(6087/512),2,10,6,2,7,8,0,98277177,12466165,917212458,1000000000,3521977777536,(2074849602781/276988887463624704),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI6 : Valid uAKn ∧ Priced uAKn :=
  ub9 uAKn (by decide +kernel) (ub8 uAKn ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT3:Covers 6 2 7 8 0 (377/32) (6087/512):=
  cover_leaf uAKn uBI6.1 uBI6.2
theorem uDT1:Covers 6 2 7 8 0 (5977/512) (6087/512):= (join uDT2 uDT3)
def uAKo:Plan:=⟨(6087/512),(12287/1024),2,10,6,2,7,8,0,98045753,12581877,917212458,1000000000,3521977777536,(2072786139613/276988887463624704),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI7 : Valid uAKo ∧ Priced uAKo :=
  ub9 uAKo (by decide +kernel) (ub8 uAKo ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT5:Covers 6 2 7 8 0 (6087/512) (12287/1024):=
  cover_leaf uAKo uBI7.1 uBI7.2
def uAKp:Plan:=⟨(12287/1024),(775/64),2,10,6,2,7,8,0,97814331,12697588,913770758,1000000000,3521977777536,(8282890777111/1103798115464380416),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI8 : Valid uAKp ∧ Priced uAKp :=
  ub9 uAKp (by decide +kernel) (ub8 uAKp ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT6:Covers 6 2 7 8 0 (12287/1024) (775/64):=
  cover_leaf uAKp uBI8.1 uBI8.2
theorem uDT4:Covers 6 2 7 8 0 (6087/512) (775/64):= (join uDT5 uDT6)
def uAKq:Plan:=⟨(775/64),(6257/512),2,10,6,2,7,8,0,97580859,12814324,913770758,1000000000,3521977777536,(8274563881495/1103798115464380416),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBI9 : Valid uAKq ∧ Priced uAKq :=
  ub9 uAKq (by decide +kernel) (ub8 uAKq ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT8:Covers 6 2 7 8 0 (775/64) (6257/512):=
  cover_leaf uAKq uBI9.1 uBI9.2
def uAKr:Plan:=⟨(6257/512),(3157/256),2,10,6,2,7,8,0,97347387,12931060,910354789,1000000000,3521977777536,(687366499571/91639313590124544),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJA : Valid uAKr ∧ Priced uAKr :=
  ub9 uAKr (by decide +kernel) (ub8 uAKr ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDT9:Covers 6 2 7 8 0 (6257/512) (3157/256):=
  cover_leaf uAKr uBJA.1 uBJA.2
theorem uDT7:Covers 6 2 7 8 0 (775/64) (3157/256):= (join uDT8 uDT9)
def uAKs:Plan:=⟨(3157/256),(6371/512),2,10,6,2,7,8,0,97113915,13047796,910354789,1000000000,3521977777536,(686687212787/91639313590124544),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJB : Valid uAKs ∧ Priced uAKs :=
  ub9 uAKs (by decide +kernel) (ub8 uAKs ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUB:Covers 6 2 7 8 0 (3157/256) (6371/512):=
  cover_leaf uAKs uBJB.1 uBJB.2
def uAKt:Plan:=⟨(6371/512),(1607/128),2,10,6,2,7,8,0,96880443,13164532,906964266,1000000000,3521977777536,(686007926003/91298012369780736),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJC : Valid uAKt ∧ Priced uAKt :=
  ub9 uAKt (by decide +kernel) (ub8 uAKt ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUC:Covers 6 2 7 8 0 (6371/512) (1607/128):=
  cover_leaf uAKt uBJC.1 uBJC.2
theorem uDUA:Covers 6 2 7 8 0 (3157/256) (1607/128):= (join uDUB uDUC)
def uAKu:Plan:=⟨(1607/128),(1621/128),2,10,6,2,7,8,0,96651067,13279220,906964266,1000000000,3521977777536,(228446852177/30432670789926912),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJD : Valid uAKu ∧ Priced uAKu :=
  ub9 uAKu (by decide +kernel) (ub8 uAKu ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUE:Covers 6 2 7 8 0 (1607/128) (1621/128):=
  cover_leaf uAKu uBJD.1 uBJD.2
def uAKv:Plan:=⟨(1621/128),(1635/128),2,10,6,2,7,8,0,96421691,13393908,903598904,1000000000,3521977777536,(63554624917/8461325017546752),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJE : Valid uAKv ∧ Priced uAKv :=
  ub9 uAKv (by decide +kernel) (ub8 uAKv ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUF:Covers 6 2 7 8 0 (1621/128) (1635/128):=
  cover_leaf uAKv uBJE.1 uBJE.2
theorem uDUD:Covers 6 2 7 8 0 (1607/128) (1635/128):= (join uDUE uDUF)
def uAKw:Plan:=⟨(1635/128),(13191/1024),2,10,6,2,7,8,0,96194363,13507572,903598904,1000000000,3521977777536,(2730263015431/363836975754510336),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJF : Valid uAKw ∧ Priced uAKw :=
  ub9 uAKw (by decide +kernel) (ub8 uAKw ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUH:Covers 6 2 7 8 0 (1635/128) (13191/1024):=
  cover_leaf uAKw uBJF.1 uBJF.2
def uAKx:Plan:=⟨(13191/1024),(6651/512),2,10,6,2,7,8,0,95967035,13621236,903598904,1000000000,3521977777536,(2727677159431/363836975754510336),⟨0,0,0,0,0,2623457,0,327933⟩⟩
private theorem uBJG : Valid uAKx ∧ Priced uAKx :=
  ub9 uAKx (by decide +kernel) (ub8 uAKx ⟨0,0,2623457,0,0⟩ ⟨0,0,2623457,0,0⟩ (by decide +kernel))
theorem uDUI:Covers 6 2 7 8 0 (13191/1024) (6651/512):=
  cover_leaf uAKx uBJG.1 uBJG.2
theorem uDUG:Covers 6 2 7 8 0 (1635/128) (6651/512):= (join uDUH uDUI)
def uAKy:Plan:=⟨(6651/512),(13429/1024),1,8,6,2,7,8,0,77393070,13751283,1034054910,1000000000,2317749996544,(2038310844569/624548252913500160),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem uBJH : Valid uAKy ∧ Priced uAKy :=
  ub9 uAKy (by decide +kernel) (ub8 uAKy ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem uDUK:Covers 6 2 7 8 0 (6651/512) (13429/1024):=
  cover_leaf uAKy uBJH.1 uBJH.2
def uAKz:Plan:=⟨(13429/1024),(3389/256),1,8,6,2,7,8,0,77263022,13881331,1029682581,1000000000,2317749996544,(2036893939097/621907454623481856),⟨68359375,7595487,7595487,0,0,77256945,0,9657119⟩⟩
private theorem uBJI : Valid uAKz ∧ Priced uAKz :=
  ub9 uAKz (by decide +kernel) (ub8 uAKz ⟨0,0,77256945,0,0⟩ ⟨7595487,0,77256945,0,0⟩ (by decide +kernel))
theorem uDUL:Covers 6 2 7 8 0 (13429/1024) (3389/256):=
  cover_leaf uAKz uBJI.1 uBJI.2
theorem uDUJ:Covers 6 2 7 8 0 (6651/512) (3389/256):= (join uDUK uDUL)
def uAK2:Plan:=⟨(3389/256),(1979/100),0,6,6,2,7,8,0,70895039,20751300,880722962,1000000000,1807199997696,(271108444379/118208634957070336),⟨101562501,11284723,11284723,0,0,156944445,0,19618056⟩⟩
private theorem uBJL : Valid uAK2 ∧ Priced uAK2 :=
  ub9 uAK2 (by decide +kernel) (ub8 uAK2 ⟨0,0,156944445,0,0⟩ ⟨11284723,0,156944445,0,0⟩ (by decide +kernel))
theorem uDUP:Covers 6 2 7 8 0 (3389/256) (1979/100):=
  cover_leaf uAK2 uBJL.1 uBJL.2
theorem uBin:Covers 6 2 7 8 0 (81/10) (1979/100):= (join (join (join (join uDTI (join uDTp uDUM)) (join (join uDUQ uDUT) (join uDUW uDUZ))) (join (join (join uDUc uDUf) (join uDUi uDTL)) (join (join uDTO uDTR) (join uDTU uDTX)))) (join (join (join (join uDTa uDTd) (join uDTg uDTj)) (join (join uDTm uDTs) (join uDTv uDTy))) (join (join (join uDT1 uDT4) (join uDT7 uDUA)) (join (join uDUD uDUG) (join uDUJ uDUP)))))
end ProximityPrize.SubmissionBinaryLower.uje
end
