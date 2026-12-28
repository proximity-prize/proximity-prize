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
def uAOF:Plan:=⟨(21/2),(1367/128),2,10,8,4,8,10,0,100812599,11198454,934817319,274176,966352896,(33003953335/4411021522894848),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMY : Valid uAOF /\ Priced uAOF :=
  ub9 uAOF (by decide +kernel) (ub8 uAOF ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDY7:Covers 8 4 8 10 0 (21/2) (1367/128):=
  cover_leaf uAOF uBMY.1 uBMY.2
def uAOM:Plan:=⟨(1367/128),(2757/256),2,10,8,4,8,10,0,100624183,11292662,931242489,274176,966352896,(1052835688427/140612907476975616),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMf : Valid uAOM /\ Priced uAOM :=
  ub9 uAOM (by decide +kernel) (ub8 uAOM ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZH:Covers 8 4 8 10 0 (1367/128) (2757/256):=
  cover_leaf uAOM uBMf.1 uBMf.2
def uAON:Plan:=⟨(2757/256),(695/64),2,10,8,4,8,10,0,100435767,11386870,931242489,274176,966352896,(350652870649/46870969158991872),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMg : Valid uAON /\ Priced uAON :=
  ub9 uAON (by decide +kernel) (ub8 uAON ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZI:Covers 8 4 8 10 0 (2757/256) (695/64):=
  cover_leaf uAON uBMg.1 uBMg.2
theorem uDZG:Covers 8 4 8 10 0 (1367/128) (695/64):= (join uDZH uDZI)
def uAOO:Plan:=⟨(695/64),(353/32),2,10,8,4,8,10,0,100075321,11567093,927694895,274176,966352896,(1050280735817/140077238719610880),⟨82484,11662,11832,0,700,0,870,17⟩⟩
private theorem uBMh : Valid uAOO /\ Priced uAOO :=
  ub9 uAOO (by decide +kernel) (ub8 uAOO ⟨0,0,0,870,700⟩ ⟨11832,0,0,700,700⟩ (by decide +kernel))
theorem uDZJ:Covers 8 4 8 10 0 (695/64) (353/32):=
  cover_leaf uAOO uBMh.1 uBMh.2
def uAOP:Plan:=⟨(353/32),(89/8),2,10,8,4,8,10,0,99878713,11665397,927694895,274176,966352896,(28361230421/3785871316746240),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem uBMi : Valid uAOP /\ Priced uAOP :=
  ub9 uAOP (by decide +kernel) (ub8 uAOP ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem uDZL:Covers 8 4 8 10 0 (353/32) (89/8):=
  cover_leaf uAOP uBMi.1 uBMi.2
def uAOQ:Plan:=⟨(89/8),(359/32),2,10,8,4,8,10,0,99682105,11763701,927694895,274176,966352896,(1048450315337/140077238719610880),⟨850,0,170,0,700,0,870,17⟩⟩
private theorem uBMj : Valid uAOQ /\ Priced uAOQ :=
  ub9 uAOQ (by decide +kernel) (ub8 uAOQ ⟨0,0,0,870,700⟩ ⟨170,0,0,700,700⟩ (by decide +kernel))
theorem uDZM:Covers 8 4 8 10 0 (89/8) (359/32):=
  cover_leaf uAOQ uBMj.1 uBMj.2
theorem uDZK:Covers 8 4 8 10 0 (353/32) (359/32):= (join uDZL uDZM)
def uAOR:Plan:=⟨(359/32),(1461/128),2,10,8,4,8,10,0,99272505,11968501,924174229,274176,966254976,(348076499125/46515211984699392),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMk : Valid uAOR /\ Priced uAOR :=
  ub9 uAOR (by decide +kernel) (ub8 uAOR ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZN:Covers 8 4 8 10 0 (359/32) (1461/128):=
  cover_leaf uAOR uBMk.1 uBMk.2
def uAOS:Plan:=⟨(1461/128),(1487/128),2,10,8,4,8,10,0,98846521,12181493,920680183,274176,966254976,(1042287436319/139018052673994752),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMl : Valid uAOS /\ Priced uAOS :=
  ub9 uAOS (by decide +kernel) (ub8 uAOS ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZO:Covers 8 4 8 10 0 (1461/128) (1487/128):=
  cover_leaf uAOS uBMl.1 uBMl.2
def uAOT:Plan:=⟨(1487/128),(757/64),2,10,8,4,8,10,0,98404153,12402677,917212458,274176,966254976,(2075981768413/276988887463624704),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMm : Valid uAOT /\ Priced uAOT :=
  ub9 uAOT (by decide +kernel) (ub8 uAOT ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZP:Covers 8 4 8 10 0 (1487/128) (757/64):=
  cover_leaf uAOT uBMm.1 uBMm.2
def uAOU:Plan:=⟨(757/64),(191/16),2,10,8,4,8,10,0,98174777,12517365,917212458,274176,966254976,(2073936565981/276988887463624704),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMn : Valid uAOU /\ Priced uAOU :=
  ub9 uAOU (by decide +kernel) (ub8 uAOU ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZR:Covers 8 4 8 10 0 (757/64) (191/16):=
  cover_leaf uAOU uBMn.1 uBMn.2
def uAOV:Plan:=⟨(191/16),(771/64),2,10,8,4,8,10,0,97945403,12632052,913770758,274176,966254976,(8287565525527/1103798115464380416),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMo : Valid uAOV /\ Priced uAOV :=
  ub9 uAOV (by decide +kernel) (ub8 uAOV ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZS:Covers 8 4 8 10 0 (191/16) (771/64):=
  cover_leaf uAOV uBMo.1 uBMo.2
theorem uDZQ:Covers 8 4 8 10 0 (757/64) (771/64):= (join uDZR uDZS)
def uAOW:Plan:=⟨(771/64),(785/64),2,10,8,4,8,10,0,97486651,12861428,910354789,274176,966254976,(229257229393/30546437863374848),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMp : Valid uAOW /\ Priced uAOW :=
  ub9 uAOW (by decide +kernel) (ub8 uAOW ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZT:Covers 8 4 8 10 0 (771/64) (785/64):=
  cover_leaf uAOW uBMp.1 uBMp.2
def uAOX:Plan:=⟨(785/64),(799/64),2,10,8,4,8,10,0,97027899,13090804,910354789,274176,966254976,(686436949235/91639313590124544),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMq : Valid uAOX /\ Priced uAOX :=
  ub9 uAOX (by decide +kernel) (ub8 uAOX ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZU:Covers 8 4 8 10 0 (785/64) (799/64):=
  cover_leaf uAOX uBMq.1 uBMq.2
def uAOG:Plan:=⟨(799/64),(813/64),2,10,8,4,8,10,0,96569147,13320180,906964266,274176,966254976,(685102210291/91298012369780736),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMZ : Valid uAOG /\ Priced uAOG :=
  ub9 uAOG (by decide +kernel) (ub8 uAOG ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDY8:Covers 8 4 8 10 0 (799/64) (813/64):=
  cover_leaf uAOG uBMZ.1 uBMZ.2
def uAOH:Plan:=⟨(813/64),(205/16),2,10,8,4,8,10,0,96339771,13434868,903598904,274176,966254976,(910639010477/121278991918170112),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMa : Valid uAOH /\ Priced uAOH :=
  ub9 uAOH (by decide +kernel) (ub8 uAOH ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZA:Covers 8 4 8 10 0 (813/64) (205/16):=
  cover_leaf uAOH uBMa.1 uBMa.2
def uAOI:Plan:=⟨(205/16),(827/64),2,10,8,4,8,10,0,96110395,13549556,903598904,274176,966254976,(2729307879431/363836975754510336),⟨0,0,0,0,700,170,700,17⟩⟩
private theorem uBMb : Valid uAOI /\ Priced uAOI :=
  ub9 uAOI (by decide +kernel) (ub8 uAOI ⟨0,0,170,700,700⟩ ⟨0,0,170,700,700⟩ (by decide +kernel))
theorem uDZB:Covers 8 4 8 10 0 (205/16) (827/64):=
  cover_leaf uAOI uBMb.1 uBMb.2
theorem uDY9:Covers 8 4 8 10 0 (813/64) (827/64):= (join uDZA uDZB)
def uAOJ:Plan:=⟨(827/64),(417/32),1,8,8,4,8,10,0,77480110,13664243,1034054910,64512,149625216,(2039259167129/624548252913500160),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem uBMc : Valid uAOJ /\ Priced uAOJ :=
  ub9 uAOJ (by decide +kernel) (ub8 uAOJ ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem uDZD:Covers 8 4 8 10 0 (827/64) (417/32):=
  cover_leaf uAOJ uBMc.1 uBMc.2
def uAOK:Plan:=⟨(417/32),(841/64),1,8,8,4,8,10,0,77365422,13778931,1034054910,64512,149625216,(2038009612697/624548252913500160),⟨4410,490,490,0,0,4450,0,445⟩⟩
private theorem uBMd : Valid uAOK /\ Priced uAOK :=
  ub9 uAOK (by decide +kernel) (ub8 uAOK ⟨0,0,4450,0,0⟩ ⟨490,0,4450,0,0⟩ (by decide +kernel))
theorem uDZE:Covers 8 4 8 10 0 (417/32) (841/64):=
  cover_leaf uAOK uBMd.1 uBMd.2
theorem uDZC:Covers 8 4 8 10 0 (827/64) (841/64):= (join uDZD uDZE)
def uAOL:Plan:=⟨(841/64),(1979/100),0,6,8,4,8,10,0,70895039,20751300,880722962,8064,14599296,(271108444379/118208634957070336),⟨819,91,91,0,0,1130,0,113⟩⟩
private theorem uBMe : Valid uAOL /\ Priced uAOL :=
  ub9 uAOL (by decide +kernel) (ub8 uAOL ⟨0,0,1130,0,0⟩ ⟨91,0,1130,0,0⟩ (by decide +kernel))
theorem uDZF:Covers 8 4 8 10 0 (841/64) (1979/100):=
  cover_leaf uAOL uBMe.1 uBMe.2
theorem uBiy:Covers 8 4 8 10 0 (21/2) (1979/100):= (join (join (join uDY7 (join uDZG uDZJ)) (join (join uDZK uDZN) (join uDZO uDZP))) (join (join uDZQ (join uDZT uDZU)) (join (join uDY8 uDY9) (join uDZC uDZF))))
