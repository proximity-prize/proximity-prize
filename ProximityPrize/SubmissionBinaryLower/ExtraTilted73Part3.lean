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
def uAOp:Plan:=⟨(13631473/1048575),(3520066019/268435200),2,10,10,10,12,13,1,95702431,13750258,900090311,10000000000,35260000007744,(2724667288931/362424229611700224),⟨78125000,8680556,8680556,0,37522401,4278477592,0,0⟩⟩
private theorem uBM8 : Valid uAOp ∧ Priced uAOp :=
  ub9 uAOp (by decide +kernel) (ub8 uAOp ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZs:Covers 10 10 12 13 1 (13631473/1048575) (3520066019/268435200):=
  cover_leaf uAOp uBM8.1 uBM8.2
def uAOq:Plan:=⟨(3520066019/268435200),(1693/128),2,10,10,10,12,13,1,95464861,13869043,900090311,10000000000,35260000007744,(2721964930181/362424229611700224),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBM9 : Valid uAOq ∧ Priced uAOq :=
  ub9 uAOq (by decide +kernel) (ub8 uAOq ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZt:Covers 10 10 12 13 1 (3520066019/268435200) (1693/128):=
  cover_leaf uAOq uBM9.1 uBM9.2
theorem uDZr:Covers 10 10 12 13 1 (13631473/1048575) (1693/128):= (join uDZs uDZt)
def uAOr:Plan:=⟨(1693/128),(1707/128),2,10,10,10,12,13,1,95235485,13983731,896775058,10000000000,35260000007744,(4070513764853/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNA : Valid uAOr ∧ Priced uAOr :=
  ub9 uAOr (by decide +kernel) (ub8 uAOr ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZv:Covers 10 10 12 13 1 (1693/128) (1707/128):=
  cover_leaf uAOr uBNA.1 uBNA.2
def uAOs:Plan:=⟨(1707/128),(1721/128),2,10,10,10,12,13,1,95006109,14098419,896775058,10000000000,35260000007744,(4066684332533/541633998653227008),⟨78125000,8680556,8680556,0,37522401,37522401,0,0⟩⟩
private theorem uBNB : Valid uAOs ∧ Priced uAOs :=
  ub9 uAOs (by decide +kernel) (ub8 uAOs ⟨0,0,37522401,0,37522401⟩ ⟨8680556,0,37522401,0,37522401⟩ (by decide +kernel))
theorem uDZw:Covers 10 10 12 13 1 (1707/128) (1721/128):=
  cover_leaf uAOs uBNB.1 uBNB.2
theorem uDZu:Covers 10 10 12 13 1 (1693/128) (1721/128):= (join uDZv uDZw)
def uAOta:Plan:=⟨(1721/128),(867/64),2,10,10,10,12,13,1,94793117,14204915,893484137,10000000000,35240526489152,(4063128431093/539646348924813312),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem uAOta_ok68 : Valid uAOta ∧ Priced uAOta :=
  ub9 uAOta (by decide +kernel) (ub8 uAOta ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem uAOta_cover:Covers 10 10 12 13 1 (1721/128) (867/64):=
  cover_leaf uAOta uAOta_ok68.1 uAOta_ok68.2
def uAOtb:Plan:=⟨(867/64),(1747/128),2,10,10,10,12,13,1,94580125,14311411,893484137,10000000000,35240526489152,(4059572529653/539646348924813312),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem uAOtb_ok68 : Valid uAOtb ∧ Priced uAOtb :=
  ub9 uAOtb (by decide +kernel) (ub8 uAOtb ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem uAOtb_cover:Covers 10 10 12 13 1 (867/64) (1747/128):=
  cover_leaf uAOtb uAOtb_ok68.1 uAOtb_ok68.2
theorem uDZx:Covers 10 10 12 13 1 (1721/128) (1747/128):=join uAOta_cover uAOtb_cover
def uAOu:Plan:=⟨(1747/128),(1771/128),2,10,10,10,12,13,1,94186909,14508019,890217282,10000000000,35240526489152,(8089371540625/1075346469147377664),⟨0,0,0,0,25997453,25997453,5939327,456871⟩⟩
private theorem uBND : Valid uAOu ∧ Priced uAOu :=
  ub9 uAOu (by decide +kernel) (ub8 uAOu ⟨0,0,25997449,5939327,25997453⟩ ⟨0,0,25997449,5939327,25997453⟩ (by decide +kernel))
theorem uDZy:Covers 10 10 12 13 1 (1747/128) (1771/128):=
  cover_leaf uAOu uBND.1 uBND.2
def uAOv:Plan:=⟨(1771/128),(3573/256),1,10,10,10,12,13,1,82412078,14634995,968089240,10000000000,26723043496960,(118972072039/29235316116160512),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNE : Valid uAOv ∧ Priced uAOv :=
  ub9 uAOv (by decide +kernel) (ub8 uAOv ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ0:Covers 10 10 12 13 1 (1771/128) (3573/256):=
  cover_leaf uAOv uBNE.1 uBNE.2
def uAOw:Plan:=⟨(3573/256),(901/64),1,10,10,10,12,13,1,82285103,14761970,964255220,10000000000,26723043496960,(7430802475/1819970786820096),⟨0,0,0,0,0,0,505359300,38873792⟩⟩
private theorem uBNF : Valid uAOw ∧ Priced uAOw :=
  ub9 uAOw (by decide +kernel) (ub8 uAOw ⟨0,0,0,505359296,0⟩ ⟨0,0,0,505359296,0⟩ (by decide +kernel))
theorem uDZ1:Covers 10 10 12 13 1 (3573/256) (901/64):=
  cover_leaf uAOw uBNF.1 uBNF.2
theorem uDZz:Covers 10 10 12 13 1 (1771/128) (901/64):= (join uDZ0 uDZ1)
def uAOx:Plan:=⟨(901/64),(45088721/2796200),0,6,10,10,12,13,1,70891199,16908271,983735140,10000000000,18504347820544,(271100640219/132034695444561920),⟨0,0,0,0,0,0,1108846618,85295894⟩⟩
private theorem uBNG : Valid uAOx ∧ Priced uAOx :=
  ub9 uAOx (by decide +kernel) (ub8 uAOx ⟨0,0,0,1108846618,0⟩ ⟨0,0,0,1108846618,0⟩ (by decide +kernel))
theorem uDZ2:Covers 10 10 12 13 1 (901/64) (45088721/2796200):=
  cover_leaf uAOx uBNG.1 uBNG.2
theorem uBi0:Covers 10 10 12 13 1 (13631473/1048575) (45088721/2796200):= (join (join uDZr (join uDZu uDZx)) (join uDZy (join uDZz uDZ2)))
def uAOy:Plan:=⟨(14680048/1048575),(29569811/2097150),2,10,12,10,12,14,1,93633135,14784906,886974229,10000000000,35260000002560,(1345218043901/178571498716397568),⟨0,0,0,0,38773148,0,38773148,0⟩⟩
private theorem uBNH : Valid uAOy ∧ Priced uAOy :=
  ub9 uAOy (by decide +kernel) (ub8 uAOy ⟨0,0,0,38773148,38773148⟩ ⟨0,0,0,38773148,38773148⟩ (by decide +kernel))
theorem uBi1:Covers 12 10 12 14 1 (14680048/1048575) (29569811/2097150):=
  cover_leaf uAOy uBNH.1 uBNH.2
def uAOz:Plan:=⟨(11534323/1048575),(23278361/2097150),2,7,8,8,10,11,1,82201785,11639181,1065533751,10000000000,25470000001728,(43698967541/10055638066397184),⟨0,0,0,0,726102941,3673913022,0,0⟩⟩
private theorem uBNI : Valid uAOz ∧ Priced uAOz :=
  ub9 uAOz (by decide +kernel) (ub8 uAOz ⟨0,0,726102941,0,726102941⟩ ⟨0,0,726102941,0,726102941⟩ (by decide +kernel))
theorem uBi2:Covers 8 8 10 11 1 (11534323/1048575) (23278361/2097150):=
  cover_leaf uAOz uBNI.1 uBNI.2
