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
def uAOD:Plan:=⟨(71/10),(465/64),2,8,4,4,6,7,0,96156561,7618553,1084721336,12672,34731648,(6815197598707/1310299499079401472),⟨0,0,0,0,0,0,553,79⟩⟩
private theorem uBMW : Valid uAOD /\ Priced uAOD :=
  ub9 uAOD (by decide +kernel) (ub8 uAOD ⟨0,0,0,553,0⟩ ⟨0,0,0,553,0⟩ (by decide +kernel))
theorem uDY5:Covers 4 4 6 7 0 (71/10) (465/64):=
  cover_leaf uAOD uBMW.1 uBMW.2
def uAOE:Plan:=⟨(465/64),(1979/100),0,6,4,4,6,7,0,70895039,20751300,880722962,12672,18170496,(271108444379/118208634957070336),⟨0,0,0,0,0,0,1855,265⟩⟩
private theorem uBMX : Valid uAOE /\ Priced uAOE :=
  ub9 uAOE (by decide +kernel) (ub8 uAOE ⟨0,0,0,1855,0⟩ ⟨0,0,0,1855,0⟩ (by decide +kernel))
theorem uDY6:Covers 4 4 6 7 0 (465/64) (1979/100):=
  cover_leaf uAOE uBMX.1 uBMX.2
theorem uBix:Covers 4 4 6 7 0 (71/10) (1979/100):= (join uDY5 uDY6)
