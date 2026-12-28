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
def uANV:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96500663,13354422,906964266,1000000000,3524099995392,(684902956093/91298012369780736),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLo : Valid uANV /\ Priced uANV :=
  ub9 uANV (by decide +kernel) (ub8 uANV ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX3:Covers 10 10 11 12 1 (631/50) (81509/6400):=
  cover_leaf uANV uBLo.1 uBLo.2
def uANW:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96257851,13475828,903598904,1000000000,3524099995392,(2730985191431/363836975754510336),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLp : Valid uANW /\ Priced uANW :=
  ub9 uANW (by decide +kernel) (ub8 uANW ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX4:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
  cover_leaf uANW uBLp.1 uBLp.2
theorem uDX2:Covers 10 10 11 12 1 (631/50) (1645/128):= (join uDX3 uDX4)
def uANX:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,96018235,13595636,903598904,1000000000,3524099995392,(2728259559431/363836975754510336),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLq : Valid uANX /\ Priced uANX :=
  ub9 uANX (by decide +kernel) (ub8 uANX ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX6:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
  cover_leaf uANX uBLq.1 uBLq.2
def uANY:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95778621,13715443,900258424,1000000000,3524099995392,(908511316727/120830640282140672),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLr : Valid uANY /\ Priced uANY :=
  ub9 uANY (by decide +kernel) (ub8 uANY ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX7:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
  cover_leaf uANY uBLr.1 uBLr.2
theorem uDX5:Covers 10 10 11 12 1 (1645/128) (6697/512):= (join uDX6 uDX7)
def uANZ:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95549245,13830131,900258424,1000000000,3524099995392,(2722924798181/362491920846422016),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLs : Valid uANZ /\ Priced uANZ :=
  ub9 uANZ (by decide +kernel) (ub8 uANZ ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDX9:Covers 10 10 11 12 1 (6697/512) (6753/512):=
  cover_leaf uANZ uBLs.1 uBLs.2
def uANa:Plan:=⟨(6753/512),(6809/512),2,10,10,10,11,12,1,95319869,13944819,896942552,1000000000,3524099995392,(4071922555733/541735161641828352),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem uBLt : Valid uANa /\ Priced uANa :=
  ub9 uANa (by decide +kernel) (ub8 uANa ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem uDYA:Covers 10 10 11 12 1 (6753/512) (6809/512):=
  cover_leaf uANa uBLt.1 uBLt.2
theorem uDX8:Covers 10 10 11 12 1 (6697/512) (6809/512):= (join uDX9 uDYA)
def uANb:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70895039,14352369,1070417308,1000000000,1823636362752,(271108444379/143668979091636224),⟨262073864,29119319,29119319,0,0,107007576,0,8917298⟩⟩
private theorem uBLu : Valid uANb /\ Priced uANb :=
  ub9 uANb (by decide +kernel) (ub8 uANb ⟨0,0,107007576,0,0⟩ ⟨29119319,0,107007576,0,0⟩ (by decide +kernel))
theorem uDYB:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
  cover_leaf uANb uBLu.1 uBLu.2
theorem uBiv:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join uDX2 uDX5) (join uDX8 uDYB))
