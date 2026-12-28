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
def uANS:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98775491,12213728,920508256,10000000000,35245588234560,(1041963610549/138992092566257664),⟨22467320,0,5616830,0,26304714,31921544,0,510621⟩⟩
private theorem uBLl : Valid uANS ∧ Priced uANS :=
  ub9 uANS (by decide +kernel) (ub8 uANS ⟨0,0,31921544,0,26304713⟩ ⟨5616830,0,26304715,0,26304714⟩ (by decide +kernel))
theorem uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  cover_leaf uANS uBLl.1 uBLl.2
def uANT:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98549145,12326901,917041179,10000000000,35242352940480,(2077274571457/276937162937597952),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLm : Valid uANT ∧ Priced uANT :=
  ub9 uANT (by decide +kernel) (ub8 uANT ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  cover_leaf uANT uBLm.1 uBLm.2
theorem uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):= (join uDXz uDX0)
def uANU:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98233757,12484595,917041179,10000000000,35242352940480,(4148924907557/553874325875195904),⟨0,0,0,0,26304714,26304714,5616830,510621⟩⟩
private theorem uBLn : Valid uANU ∧ Priced uANU :=
  ub9 uANU (by decide +kernel) (ub8 uANU ⟨0,0,26304714,5616830,26304713⟩ ⟨0,0,26304714,5616830,26304713⟩ (by decide +kernel))
theorem uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf uANU uBLn.1 uBLn.2
theorem uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):= (join uDXy uDX1)
