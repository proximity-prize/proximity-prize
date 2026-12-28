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
def zeM:Plan:=⟨(577/50),(298187/25600),2,10,8,6,10,11,0,98775491,12213728,920508256,1000000000,3524558815680,(0xf299def1b5/0x1edcc9260000000),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem a7:Valid zeM/\yes zeM:=
 ub9 zeM (by decide +kernel) (ub8 zeM ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem zeP:Covers 8 6 10 11 0 (577/50) (298187/25600):=
 cover_leaf zeM a7.1 a7.2
def zeN:Plan:=⟨(298187/25600),(6019/512),2,10,8,6,10,11,0,98549145,12326901,917041179,1000000000,3524558815680,(2077274571457/0x3d7e0e1e6000000),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem a8:Valid zeN/\yes zeN:=
 ub9 zeN (by decide +kernel) (ub8 zeN ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem zeQ:Covers 8 6 10 11 0 (298187/25600) (6019/512):=
 cover_leaf zeN a8.1 a8.2
theorem zeR:Covers 8 6 10 11 0 (577/50) (6019/512):=(join zeP zeQ)
def zeO:Plan:=⟨(6019/512),(26633801/2236960),2,10,8,6,10,11,0,98233757,12484595,917041179,1000000000,3524558815680,(4148924907557/0x7afc1c3cc000000),⟨2246733,0,561684,0,3192155,3192155,0,51063⟩⟩
private theorem a9:Valid zeO/\yes zeO:=
 ub9 zeO (by decide +kernel) (ub8 zeO ⟨0,0,3192155,0,2630462⟩ ⟨561684,0,3192155,0,3192146⟩ (by decide +kernel))
theorem zeS:Covers 8 6 10 11 0 (6019/512) (26633801/2236960):=
 cover_leaf zeO a9.1 a9.2
theorem KdD:Covers 8 6 10 11 0 (577/50) (26633801/2236960):=(join zeR zeS)
