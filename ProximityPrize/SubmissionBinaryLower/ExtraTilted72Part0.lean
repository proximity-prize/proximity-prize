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
def uANS:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98782051,12213728,920680183,1000000000,3524558815680,(1041993517589/139018052673994752),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLl : Valid uANS /\ Priced uANS :=
  ub9 uANS (by decide +kernel) (ub8 uANS ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDXz:Covers 8 6 10 11 0 (577/50) (298187/25600):=
  cover_leaf uANS uBLl.1 uBLl.2
def uANT:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98555705,12326901,917212458,1000000000,3524558815680,(2077333062877/276988887463624704),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLm : Valid uANT /\ Priced uANT :=
  ub9 uANT (by decide +kernel) (ub8 uANT ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDX0:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
  cover_leaf uANT uBLm.1 uBLm.2
theorem uDXy:Covers 8 6 10 11 0 (577/50) (6019/512):= (join uDXz uDX0)
def uANU:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98240317,12484595,917212458,1000000000,3524558815680,(4149041890397/553977774927249408),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem uBLn : Valid uANU /\ Priced uANU :=
  ub9 uANU (by decide +kernel) (ub8 uANU ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem uDX1:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
  cover_leaf uANU uBLn.1 uBLn.2
theorem uBiu:Covers 8 6 10 11 0 (577/50) (26633801/2236960):= (join uDXy uDX1)
