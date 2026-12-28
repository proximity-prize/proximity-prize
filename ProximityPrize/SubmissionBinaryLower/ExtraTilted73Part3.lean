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
def uAOp:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95708991,13750258,900258424,15084748800,53188824268800,(908247302977/120830640282140672),⟨117849600,13094400,13094400,0,56601600,6430936273,0,0⟩⟩
private theorem uBM8 : Valid uAOp /\ Priced uAOp :=
  ub9 uAOp (by decide +kernel) (ub8 uAOp ⟨0,0,56601600,0,56601600⟩ ⟨13094400,0,56601600,0,56601600⟩ (by decide +kernel))
theorem uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  cover_leaf uAOp uBM8.1 uBM8.2
def uAOq:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95471421,13869043,900258424,35712,125920512,(907346516727/120830640282140672),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBM9 : Valid uAOq /\ Priced uAOq :=
  ub9 uAOq (by decide +kernel) (ub8 uAOq ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  cover_leaf uAOq uBM9.1 uBM9.2
theorem uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):= (join uDZs uDZt)
def uAOr:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95242045,13983731,896942552,35712,125920512,(4070623284053/541735161641828352),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBNA : Valid uAOr /\ Priced uAOr :=
  ub9 uAOr (by decide +kernel) (ub8 uAOr ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  cover_leaf uAOr uBNA.1 uBNA.2
def uAOs:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,95012669,14098419,896942552,35712,125920512,(4066793851733/541735161641828352),⟨279,31,31,0,134,134,0,0⟩⟩
private theorem uBNB : Valid uAOs /\ Priced uAOs :=
  ub9 uAOs (by decide +kernel) (ub8 uAOs ⟨0,0,134,0,134⟩ ⟨31,0,134,0,134⟩ (by decide +kernel))
theorem uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  cover_leaf uAOs uBNB.1 uBNB.2
theorem uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):= (join uDZv uDZw)
def uAOt:Plan:=⟨(1721/128),(1747/128),2,10,10,10,12,13,1,94586685,14311411,893651017,678528,2391168384,(4059682048853/539747141069832192),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem uBNC : Valid uAOt /\ Priced uAOt :=
  ub9 uAOt (by decide +kernel) (ub8 uAOt ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem uDZx:Covers 10 10 12 13 1 (1721/128) (1747/128):=
  cover_leaf uAOt uBNC.1 uBNC.2
def uAOu:Plan:=⟨(1747/128),(1771/128),2,10,10,10,12,13,1,94193469,14508019,890383552,678528,2391168384,(2696528505995/358515772194029568),⟨0,0,0,0,1764,1764,403,31⟩⟩
private theorem uBND : Valid uAOu /\ Priced uAOu :=
  ub9 uAOu (by decide +kernel) (ub8 uAOu ⟨0,0,1764,403,1764⟩ ⟨0,0,1764,403,1764⟩ (by decide +kernel))
theorem uDZy:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  cover_leaf uAOu uBND.1 uBND.2
def uAOv:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82417278,14634995,968270054,26496,70805376,(594876584195/146203882580606976),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem uBNE : Valid uAOv /\ Priced uAOv :=
  ub9 uAOv (by decide +kernel) (ub8 uAOv ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  cover_leaf uAOv uBNE.1 uBNE.2
def uAOw:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82290303,14761970,964435318,26496,70805376,(37155026375/9101553552064512),⟨0,0,0,0,0,0,1339,103⟩⟩
private theorem uBNF : Valid uAOw /\ Priced uAOw :=
  ub9 uAOw (by decide +kernel) (ub8 uAOw ⟨0,0,0,1339,0⟩ ⟨0,0,0,1339,0⟩ (by decide +kernel))
theorem uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  cover_leaf uAOw uBNF.1 uBNF.2
theorem uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):= (join uDZ0 uDZ1)
def uAOx:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70895039,16908271,983918876,13248,24514560,(271108444379/132059356073033728),⟨0,0,0,0,0,0,1469,113⟩⟩
private theorem uBNG : Valid uAOx /\ Priced uAOx :=
  ub9 uAOx (by decide +kernel) (ub8 uAOx ⟨0,0,0,1469,0⟩ ⟨0,0,0,1469,0⟩ (by decide +kernel))
theorem uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf uAOx uBNG.1 uBNG.2
theorem uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):= (join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
def uAOy:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93639695,14784906,887139893,10000000000,35260000002560,(4035761120383/535814553854803968),⟨0,0,0,0,4120113839,0,38773148,0⟩⟩
private theorem uBNH : Valid uAOy /\ Priced uAOy :=
  ub9 uAOy (by decide +kernel) (ub8 uAOy ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  cover_leaf uAOy uBNH.1 uBNH.2
def uAOz:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82207385,11639181,1065732765,10000000000,25470000001728,(43700059541/10057516198133760),⟨0,0,0,0,726102941,3674214357,0,0⟩⟩
private theorem uBNI : Valid uAOz /\ Priced uAOz :=
  ub9 uAOz (by decide +kernel) (ub8 uAOz ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
  cover_leaf uAOz uBNI.1 uBNI.2
