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
def uANV:Plan:=⟨(631/50),(81509/6400),2,10,10,10,11,12,1,96494103,13354422,906794900,10000000000,35240999995392,(684883869773/91280963429990400),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLo : Valid uANV ∧ Priced uANV :=
  ub9 uANV (by decide +kernel) (ub8 uANV ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX3:Covers 10 10 11 12 1 (631/50) (81509/6400):=
  cover_leaf uANV uBLo.1 uBLo.2
def uANW:Plan:=⟨(81509/6400),(1645/128),2,10,10,10,11,12,1,96251291,13475828,903430166,10000000000,35240999995392,(2730910571431/363769032861548544),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLp : Valid uANW ∧ Priced uANW :=
  ub9 uANW (by decide +kernel) (ub8 uANW ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX4:Covers 10 10 11 12 1 (81509/6400) (1645/128):=
  cover_leaf uANW uBLp.1 uBLp.2
theorem uDX2:Covers 10 10 11 12 1 (631/50) (1645/128):= (join uDX3 uDX4)
def uANX:Plan:=⟨(1645/128),(13277/1024),2,10,10,10,11,12,1,96011675,13595636,903430166,10000000000,35240999995392,(2728184939431/363769032861548544),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLq : Valid uANX ∧ Priced uANX :=
  ub9 uANX (by decide +kernel) (ub8 uANX ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX6:Covers 10 10 11 12 1 (1645/128) (13277/1024):=
  cover_leaf uANX uBLq.1 uBLq.2
def uANY:Plan:=⟨(13277/1024),(6697/512),2,10,10,10,11,12,1,95772061,13715443,900090311,10000000000,35240999995392,(2725459330181/362424229611700224),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLr : Valid uANY ∧ Priced uANY :=
  ub9 uANY (by decide +kernel) (ub8 uANY ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX7:Covers 10 10 11 12 1 (13277/1024) (6697/512):=
  cover_leaf uANY uBLr.1 uBLr.2
theorem uDX5:Covers 10 10 11 12 1 (1645/128) (6697/512):= (join uDX6 uDX7)
def uANZ:Plan:=⟨(6697/512),(6753/512),2,10,10,10,11,12,1,95542685,13830131,900090311,10000000000,35240999995392,(2722850178181/362424229611700224),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLs : Valid uANZ ∧ Priced uANZ :=
  ub9 uANZ (by decide +kernel) (ub8 uANZ ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDX9:Covers 10 10 11 12 1 (6697/512) (6753/512):=
  cover_leaf uANZ uBLs.1 uBLs.2
def uANa:Plan:=⟨(6753/512),(6809/512),2,10,10,10,11,12,1,95313309,13944819,896775058,10000000000,35240999995392,(4071813036533/541633998653227008),⟨0,0,0,0,26204427,31412760,0,434028⟩⟩
private theorem uBLt : Valid uANa ∧ Priced uANa :=
  ub9 uANa (by decide +kernel) (ub8 uANa ⟨0,0,31412760,0,26204424⟩ ⟨0,0,31412760,0,26204424⟩ (by decide +kernel))
theorem uDYA:Covers 10 10 11 12 1 (6753/512) (6809/512):=
  cover_leaf uANa uBLt.1 uBLt.2
theorem uDX8:Covers 10 10 11 12 1 (6697/512) (6809/512):= (join uDX9 uDYA)
def uANb:Plan:=⟨(6809/512),(229637897/16777200),0,6,10,10,11,12,1,70891199,14352369,1070217419,10000000000,18236363633920,(271100640219/143642150444204032),⟨2620738636,291193182,291193182,0,0,1070075758,0,89172980⟩⟩
private theorem uBLu : Valid uANb ∧ Priced uANb :=
  ub9 uANb (by decide +kernel) (ub8 uANb ⟨0,0,1070075758,0,0⟩ ⟨291193182,0,1070075758,0,0⟩ (by decide +kernel))
theorem uDYB:Covers 10 10 11 12 1 (6809/512) (229637897/16777200):=
  cover_leaf uANb uBLu.1 uBLu.2
theorem uBiv:Covers 10 10 11 12 1 (631/50) (229637897/16777200):= (join (join uDX2 uDX5) (join uDX8 uDYB))
