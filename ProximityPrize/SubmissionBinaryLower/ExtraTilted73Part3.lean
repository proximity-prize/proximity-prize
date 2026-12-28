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
def zjF:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95702431,13750258,900090311,15084748800,53188824268800,(2724667288931/0x50796eaa8000000),⟨117849600,13094400,13094400,0,56601600,6430936273,0,0⟩⟩
private theorem a9:Valid zjF/\yes zjF:=
 ub9 zjF (by decide +kernel) (ub8 zjF ⟨0,0,56601600,0,56601600⟩ ⟨13094400,0,56601600,0,56601600⟩ (by decide +kernel))
theorem zjP:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
 cover_leaf zjF a9.1 a9.2
def zjG:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95464861,13869043,900090311,35712,125920512,(2721964930181/0x50796eaa8000000),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem ab:Valid zjG/\yes zjG:=
 ub9 zjG (by decide +kernel) (ub8 zjG ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem zjQ:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
 cover_leaf zjG ab.1 ab.2
theorem zjR:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):=(join zjP zjQ)
def zjH:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95235485,13983731,896775058,35712,125920512,(4070513764853/0x784454088000000),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem ai:Valid zjH/\yes zjH:=
 ub9 zjH (by decide +kernel) (ub8 zjH ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem zjS:Covers 10 10 12 13 1 (1693/128) (1707/128):=
 cover_leaf zjH ai.1 ai.2
def zjI:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,95006109,14098419,896775058,35712,125920512,(4066684332533/0x784454088000000),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem aj:Valid zjI/\yes zjI:=
 ub9 zjI (by decide +kernel) (ub8 zjI ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem zjT:Covers 10 10 12 13 1 (1707/128) (1721/128):=
 cover_leaf zjI aj.1 aj.2
theorem zjU:Covers 10 10 12 13 1 (1693/128) (1721/128):=(join zjS zjT)
def zjB:Plan:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94793117,14204915,893484137,678528,2391168384,(4063128431093/0x77d357ec4000000),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem a7:Valid zjB/\yes zjB:=
 ub9 zjB (by decide +kernel) (ub8 zjB ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem zjD:Covers 10 10 12 13 1 (1721/128) (867/64):=
 cover_leaf zjB a7.1 a7.2
def zjC:Plan:=⟨(867/64),(1747/128),2,10,10,10,12,13,1,94580125,14311411,893484137,678528,2391168384,(4059572529653/0x77d357ec4000000),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem a8:Valid zjC/\yes zjC:=
 ub9 zjC (by decide +kernel) (ub8 zjC ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem zjE:Covers 10 10 12 13 1 (867/64) (1747/128):=
 cover_leaf zjC a8.1 a8.2
theorem zjV:Covers 10 10 12 13 1 (1721/128) (1747/128):=(join zjD zjE)
def zjJ:Plan:=⟨(1747/128),(1771/128),2,10,10,10,12,13,1,94186909,14508019,890217282,678528,2391168384,(8089371540625/0xeec65ea90000000),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem ak:Valid zjJ/\yes zjJ:=
 ub9 zjJ (by decide +kernel) (ub8 zjJ ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem zjW:Covers 10 10 12 13 1 (1747/128) (1771/128):=
 cover_leaf zjJ ak.1 ak.2
def zjK:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82412078,14634995,968089240,26496,70805376,(118972072039/0x67dd5d78000000),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem al:Valid zjK/\yes zjK:=
 ub9 zjK (by decide +kernel) (ub8 zjK ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem zjX:Covers 10 10 12 13 1 (1771/128) (3573/256):=
 cover_leaf zjK al.1 al.2
def zjL:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82285103,14761970,964255220,26496,70805376,(7430802475/0x67740f8400000),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem am:Valid zjL/\yes zjL:=
 ub9 zjL (by decide +kernel) (ub8 zjL ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem zjY:Covers 10 10 12 13 1 (3573/256) (901/64):=
 cover_leaf zjL am.1 am.2
theorem zjZ:Covers 10 10 12 13 1 (1771/128) (901/64):=(join zjX zjY)
def zjM:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70891199,16908271,983735140,13248,24514560,(271100640219/0x1d514db20000000),⟨0,0,0,0,0,0,1469,113⟩⟩
private theorem ao:Valid zjM/\yes zjM:=
 ub9 zjM (by decide +kernel) (ub8 zjM ⟨0,0,0,1469,0⟩ ⟨0,0,0,1469,0⟩ (by decide +kernel))
theorem zk0:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
 cover_leaf zjM ao.1 ao.2
theorem K92:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):=(join (join zjR (join zjU zjV)) (join zjW (join zjZ zk0)))
def zjN:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93633135,14784906,886974229,10000000000,35260000002560,(1345218043901/0x27a69d4fc000000),⟨0,0,0,0,4119760847,0,38773148,0⟩⟩
private theorem ap:Valid zjN/\yes zjN:=
 ub9 zjN (by decide +kernel) (ub8 zjN ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem K95:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
 cover_leaf zjN ap.1 ap.2
def zjO:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82201785,11639181,1065533751,10000000000,25470000001728,(43698967541/0x23b98caef00000),⟨0,0,0,0,726102941,3673913022,0,0⟩⟩
private theorem aq:Valid zjO/\yes zjO:=
 ub9 zjO (by decide +kernel) (ub8 zjO ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem K96:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
 cover_leaf zjO aq.1 aq.2
