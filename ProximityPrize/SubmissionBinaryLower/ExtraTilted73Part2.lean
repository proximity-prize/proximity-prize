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
def uAOY:Plan:=⟨(1203/100),(1569/128),2,10,10,6,9,12,0,97503035,12853236,910354789,18432,64991232,(687819357427/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMr : Valid uAOY /\ Priced uAOY :=
  ub9 uAOY (by decide +kernel) (ub8 uAOY ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZV:Covers 10 6 9 12 0 (1203/100) (1569/128):=
  cover_leaf uAOY uBMr.1 uBMr.2
def uAOZ:Plan:=⟨(1569/128),(99/8),2,10,10,6,9,12,0,97257275,12976116,910354789,18432,64991232,(687104318707/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMs : Valid uAOZ /\ Priced uAOZ :=
  ub9 uAOZ (by decide +kernel) (ub8 uAOZ ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZX:Covers 10 6 9 12 0 (1569/128) (99/8):=
  cover_leaf uAOZ uBMs.1 uBMs.2
def uAOa:Plan:=⟨(99/8),(1599/128),2,10,10,6,9,12,0,97011515,13098996,910354789,18432,64991232,(686389279987/91639313590124544),⟨144,16,16,0,67,0,67,0⟩⟩
private theorem uBMt : Valid uAOa /\ Priced uAOa :=
  ub9 uAOa (by decide +kernel) (ub8 uAOa ⟨0,0,0,67,67⟩ ⟨16,0,0,67,67⟩ (by decide +kernel))
theorem uDZY:Covers 10 6 9 12 0 (99/8) (1599/128):=
  cover_leaf uAOa uBMt.1 uBMt.2
theorem uDZW:Covers 10 6 9 12 0 (1569/128) (1599/128):= (join uDZX uDZY)
def uAOb:Plan:=⟨(1599/128),(407/32),2,10,10,6,9,12,0,96536379,13336564,906964266,82944,292322304,(685006871795/91298012369780736),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMu : Valid uAOb /\ Priced uAOb :=
  ub9 uAOb (by decide +kernel) (ub8 uAOb ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZZ:Covers 10 6 9 12 0 (1599/128) (407/32):=
  cover_leaf uAOb uBMu.1 uBMu.2
def uAOc:Plan:=⟨(407/32),(1657/128),2,10,10,6,9,12,0,96061243,13574132,903598904,82944,292322304,(2728748775431/363836975754510336),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMv : Valid uAOc /\ Priced uAOc :=
  ub9 uAOc (by decide +kernel) (ub8 uAOc ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZa:Covers 10 6 9 12 0 (407/32) (1657/128):=
  cover_leaf uAOc uBMv.1 uBMv.2
def uAOd:Plan:=⟨(1657/128),(1685/128),2,10,10,6,9,12,0,95602493,13803507,900258424,82944,292322304,(2723530494181/362491920846422016),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMw : Valid uAOd /\ Priced uAOd :=
  ub9 uAOd (by decide +kernel) (ub8 uAOd ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZb:Covers 10 6 9 12 0 (1657/128) (1685/128):=
  cover_leaf uAOd uBMw.1 uBMw.2
def uAOe:Plan:=⟨(1685/128),(107/8),2,10,10,6,9,12,0,95160125,14024691,896942552,82944,292322304,(4069255629653/541735161641828352),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMx : Valid uAOe /\ Priced uAOe :=
  ub9 uAOe (by decide +kernel) (ub8 uAOe ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZc:Covers 10 6 9 12 0 (1685/128) (107/8):=
  cover_leaf uAOe uBMx.1 uBMx.2
def uAOf:Plan:=⟨(107/8),(1725/128),2,10,10,6,9,12,0,94947133,14131187,896942552,82944,292322304,(4065699728213/541735161641828352),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMy : Valid uAOf /\ Priced uAOf :=
  ub9 uAOf (by decide +kernel) (ub8 uAOf ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZe:Covers 10 6 9 12 0 (107/8) (1725/128):=
  cover_leaf uAOf uBMy.1 uBMy.2
def uAOg:Plan:=⟨(1725/128),(869/64),2,10,10,6,9,12,0,94734141,14237683,893651017,82944,292322304,(4062143826773/539747141069832192),⟨0,0,0,0,225,48,225,4⟩⟩
private theorem uBMz : Valid uAOg /\ Priced uAOg :=
  ub9 uAOg (by decide +kernel) (ub8 uAOg ⟨0,0,48,225,225⟩ ⟨0,0,48,225,225⟩ (by decide +kernel))
theorem uDZf:Covers 10 6 9 12 0 (1725/128) (869/64):=
  cover_leaf uAOg uBMz.1 uBMz.2
theorem uDZd:Covers 10 6 9 12 0 (107/8) (869/64):= (join uDZe uDZf)
def uAOh:Plan:=⟨(869/64),(3505/256),1,10,10,6,9,12,0,82695806,14356467,972135407,20736,55289088,(595745591555/146787531340382208),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem uBM0 : Valid uAOh /\ Priced uAOh :=
  ub9 uAOh (by decide +kernel) (ub8 uAOh ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem uDZh:Covers 10 6 9 12 0 (869/64) (3505/256):=
  cover_leaf uAOh uBM0.1 uBM0.2
def uAOi:Plan:=⟨(3505/256),(1767/128),1,10,10,6,9,12,0,82577022,14475251,972135407,20736,55289088,(595374985475/146787531340382208),⟨5670,630,630,0,0,1236,0,103⟩⟩
private theorem uBM1 : Valid uAOi /\ Priced uAOi :=
  ub9 uAOi (by decide +kernel) (ub8 uAOi ⟨0,0,1236,0,0⟩ ⟨630,0,1236,0,0⟩ (by decide +kernel))
theorem uDZi:Covers 10 6 9 12 0 (3505/256) (1767/128):=
  cover_leaf uAOi uBM1.1 uBM1.2
theorem uDZg:Covers 10 6 9 12 0 (869/64) (1767/128):= (join uDZh uDZi)
def uAOj:Plan:=⟨(1767/128),(1979/100),0,6,10,6,9,12,0,70895039,20751300,880722962,10368,19049472,(271108444379/118208634957070336),⟨0,0,0,0,0,1356,0,113⟩⟩
private theorem uBM2 : Valid uAOj /\ Priced uAOj :=
  ub9 uAOj (by decide +kernel) (ub8 uAOj ⟨0,0,1356,0,0⟩ ⟨0,0,1356,0,0⟩ (by decide +kernel))
theorem uDZj:Covers 10 6 9 12 0 (1767/128) (1979/100):=
  cover_leaf uAOj uBM2.1 uBM2.2
theorem uBiz:Covers 10 6 9 12 0 (1203/100) (1979/100):= (join (join (join uDZV uDZW) (join uDZZ uDZa)) (join (join uDZb uDZc) (join uDZd (join uDZg uDZj))))
