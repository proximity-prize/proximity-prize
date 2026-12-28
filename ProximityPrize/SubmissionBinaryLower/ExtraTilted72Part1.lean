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
def zeT:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96494103,13354422,906794900,1000000000,3524099995392,(684883869773/91280963429990400),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem a7:Valid zeT/\yes zeT:=
 ub9 zeT (by decide +kernel) (ub8 zeT ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg0:Covers 10 10 11 12 1 (631/50) (81509/6400):=
 cover_leaf zeT a7.1 a7.2
def zeU:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96251291,13475828,903430166,1000000000,3524099995392,(2730910571431/0x50c5e0210000000),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem a8:Valid zeU/\yes zeU:=
 ub9 zeU (by decide +kernel) (ub8 zeU ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg2:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
 cover_leaf zeU a8.1 a8.2
theorem zg3:Covers 10 10 11 12 1 (631/50) (1645/128):=(join zg0 zg2)
def zeV:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,96011675,13595636,903430166,1000000000,3524099995392,(2728184939431/0x50c5e0210000000),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem a9:Valid zeV/\yes zeV:=
 ub9 zeV (by decide +kernel) (ub8 zeV ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg4:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
 cover_leaf zeV a9.1 a9.2
def zeW:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95772061,13715443,900090311,1000000000,3524099995392,(2725459330181/0x50796eaa8000000),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem ab:Valid zeW/\yes zeW:=
 ub9 zeW (by decide +kernel) (ub8 zeW ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg5:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
 cover_leaf zeW ab.1 ab.2
theorem zg6:Covers 10 10 11 12 1 (1645/128) (6697/512):=(join zg4 zg5)
def zeX:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95542685,13830131,900090311,1000000000,3524099995392,(2722850178181/0x50796eaa8000000),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem ai:Valid zeX/\yes zeX:=
 ub9 zeX (by decide +kernel) (ub8 zeX ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg7:Covers 10 10 11 12 1 (6697/512) (6753/512):=
 cover_leaf zeX ai.1 ai.2
def zeY:Plan:=⟨(6753/512),(6809/512),2,10,10,10,11,12,1,95313309,13944819,896775058,1000000000,3524099995392,(4071813036533/0x784454088000000),⟨0,0,0,0,2620443,3141277,0,43403⟩⟩
private theorem aj:Valid zeY/\yes zeY:=
 ub9 zeY (by decide +kernel) (ub8 zeY ⟨0,0,3141277,0,2620441⟩ ⟨0,0,3141277,0,2620441⟩ (by decide +kernel))
theorem zg8:Covers 10 10 11 12 1 (6753/512) (6809/512):=
 cover_leaf zeY aj.1 aj.2
theorem zg9:Covers 10 10 11 12 1 (6697/512) (6809/512):=(join zg7 zg8)
def zeZ:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70891199,14352369,1070217419,1000000000,1823636362752,(271100640219/0x1fe51c658000000),⟨262073864,29119319,29119319,0,0,107007576,0,8917298⟩⟩
private theorem ak:Valid zeZ/\yes zeZ:=
 ub9 zeZ (by decide +kernel) (ub8 zeZ ⟨0,0,107007576,0,0⟩ ⟨29119319,0,107007576,0,0⟩ (by decide +kernel))
theorem zga:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
 cover_leaf zeZ ak.1 ak.2
theorem KdE:Covers 10 10 11 12 1 (631/50) (229637897/16777200):=(join (join zg3 zg6) (join zg9 zga))
