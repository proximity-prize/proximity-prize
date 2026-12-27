import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option linter.all false
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
open B6401Params
open B6401ContactKerD B6407IntSmallCerts
open B6410WeightedQuadratic (A mult mult_le)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402DimensionBudget B6402Moments B6402LocalMoments B6402SeedCoordinates B6402MixedDegree
open B6402FilteredJets (localWeight)
open B6407WeightedQuadratic (Model)
open B6410WeightedQuadratic (A mult mult_le)
open B6407HybridP64 (BadOn6407)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
def slice40_0canr0:Plan:=⟨(13631473/1048575),(1760557297/134217600),2,10,10,6,12,13,0,95713919,13754354,900594651,1000000000,3526000000000,(2724797964931/362627303718518784),⟨7812500,868056,868056,0,3752241,426280805,0,0⟩⟩
private theorem slice40_0canr0_ok68 : Valid slice40_0canr0 ∧ Priced slice40_0canr0 :=
  tested68_sound slice40_0canr0 (by decide +kernel) (fastPoints68 slice40_0canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_0canr0_cover:Covers 10 6 12 13 0 (13631473/1048575) (1760557297/134217600):=
  cover_leaf slice40_0canr0 slice40_0canr0_ok68.1 slice40_0canr0_ok68.2
def slice40_0canr1:Plan:=⟨(1760557297/134217600),(847/64),2,10,10,6,12,13,0,95468157,13877235,900594651,1000000000,3526000000000,(907334140727/120875767906172928),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_0canr1_ok68 : Valid slice40_0canr1 ∧ Priced slice40_0canr1 :=
  tested68_sound slice40_0canr1 (by decide +kernel) (fastPoints68 slice40_0canr1 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_0canr1_cover:Covers 10 6 12 13 0 (1760557297/134217600) (847/64):=
  cover_leaf slice40_0canr1 slice40_0canr1_ok68.1 slice40_0canr1_ok68.2
theorem slice40_0can_cover:Covers 10 6 12 13 0 (13631473/1048575) (847/64):=
  (join slice40_0canr0_cover slice40_0canr1_cover)
def slice40_1canr0:Plan:=⟨(847/64),(861/64),2,10,10,6,12,13,0,95009405,14106611,897277541,1000000000,3526000000000,(4066739359253/541937488223010816),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_1canr0_ok68 : Valid slice40_1canr0 ∧ Priced slice40_1canr0 :=
  tested68_sound slice40_1canr0 (by decide +kernel) (fastPoints68 slice40_1canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_1canr0_cover:Covers 10 6 12 13 0 (847/64) (861/64):=
  cover_leaf slice40_1canr0 slice40_1canr0_ok68.1 slice40_1canr0_ok68.2
theorem slice40_1can_cover:Covers 10 6 12 13 0 (847/64) (861/64):=
  slice40_1canr0_cover
def slice40_2canr0:Plan:=⟨(861/64),(437/32),2,10,10,6,12,13,0,94583421,14319603,893984777,1000000000,3526000000000,(51387690587/6834793991897088),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_2canr0_ok68 : Valid slice40_2canr0 ∧ Priced slice40_2canr0 :=
  tested68_sound slice40_2canr0 (by decide +kernel) (fastPoints68 slice40_2canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_2canr0_cover:Covers 10 6 12 13 0 (861/64) (437/32):=
  cover_leaf slice40_2canr0 slice40_2canr0_ok68.1 slice40_2canr0_ok68.2
theorem slice40_2can_cover:Covers 10 6 12 13 0 (861/64) (437/32):=
  slice40_2canr0_cover
def slice40_3canr0:Plan:=⟨(437/32),(443/32),2,10,10,6,12,13,0,94190205,14516211,890716091,1000000000,3526000000000,(898831005689/119549890027061248),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice40_3canr0_ok68 : Valid slice40_3canr0 ∧ Priced slice40_3canr0 :=
  tested68_sound slice40_3canr0 (by decide +kernel) (fastPoints68 slice40_3canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice40_3canr0_cover:Covers 10 6 12 13 0 (437/32) (443/32):=
  cover_leaf slice40_3canr0 slice40_3canr0_ok68.1 slice40_3canr0_ok68.2
theorem slice40_3can_cover:Covers 10 6 12 13 0 (437/32) (443/32):=
  slice40_3canr0_cover
def slice40_4canr0:Plan:=⟨(443/32),(449/32),2,12,10,6,12,13,0,105614111,14712818,821621696,1000000000,4278000000000,(2572996530967/248121443953410048),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_4canr0_ok68 : Valid slice40_4canr0 ∧ Priced slice40_4canr0 :=
  tested68_sound slice40_4canr0 (by decide +kernel) (fastPoints68 slice40_4canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_4canr0_cover:Covers 10 6 12 13 0 (443/32) (449/32):=
  cover_leaf slice40_4canr0 slice40_4canr0_ok68.1 slice40_4canr0_ok68.2
theorem slice40_4can_cover:Covers 10 6 12 13 0 (443/32) (449/32):=
  slice40_4canr0_cover
def slice40_5canr0:Plan:=⟨(449/32),(455/32),2,12,10,6,12,13,0,105220895,14909426,818859939,1000000000,4278000000000,(2568931660567/247287421266296832),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_5canr0_ok68 : Valid slice40_5canr0 ∧ Priced slice40_5canr0 :=
  tested68_sound slice40_5canr0 (by decide +kernel) (fastPoints68 slice40_5canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_5canr0_cover:Covers 10 6 12 13 0 (449/32) (455/32):=
  cover_leaf slice40_5canr0 slice40_5canr0_ok68.1 slice40_5canr0_ok68.2
theorem slice40_5can_cover:Covers 10 6 12 13 0 (449/32) (455/32):=
  slice40_5canr0_cover
def slice40_6canr0:Plan:=⟨(455/32),(229/16),2,12,10,6,12,13,0,105024287,15007730,818859939,1000000000,4278000000000,(2566899225367/247287421266296832),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_6canr0_ok68 : Valid slice40_6canr0 ∧ Priced slice40_6canr0 :=
  tested68_sound slice40_6canr0 (by decide +kernel) (fastPoints68 slice40_6canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_6canr0_cover:Covers 10 6 12 13 0 (455/32) (229/16):=
  cover_leaf slice40_6canr0 slice40_6canr0_ok68.1 slice40_6canr0_ok68.2
def slice40_6canr1:Plan:=⟨(229/16),(461/32),2,12,10,6,12,13,0,104827679,15106034,816116687,1000000000,4278000000000,(1137624076963/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_6canr1_ok68 : Valid slice40_6canr1 ∧ Priced slice40_6canr1 :=
  tested68_sound slice40_6canr1 (by decide +kernel) (fastPoints68 slice40_6canr1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_6canr1_cover:Covers 10 6 12 13 0 (229/16) (461/32):=
  cover_leaf slice40_6canr1 slice40_6canr1_ok68.1 slice40_6canr1_ok68.2
theorem slice40_6can_cover:Covers 10 6 12 13 0 (455/32) (461/32):=
  (join slice40_6canr0_cover slice40_6canr1_cover)
def slice40_7canr0:Plan:=⟨(461/32),(933/64),2,12,10,6,12,13,0,104467231,15286258,816116687,1000000000,4278000000000,(1136002421411/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_7canr0_ok68 : Valid slice40_7canr0 ∧ Priced slice40_7canr0 :=
  tested68_sound slice40_7canr0 (by decide +kernel) (fastPoints68 slice40_7canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_7canr0_cover:Covers 10 6 12 13 0 (461/32) (933/64):=
  cover_leaf slice40_7canr0 slice40_7canr0_ok68.1 slice40_7canr0_ok68.2
theorem slice40_7can_cover:Covers 10 6 12 13 0 (461/32) (933/64):=
  slice40_7canr0_cover
def slice40_8canr0:Plan:=⟨(933/64),(59/4),2,12,10,6,12,13,0,104106783,15466482,813391754,1000000000,4278000000000,(1134380765859/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_8canr0_ok68 : Valid slice40_8canr0 ∧ Priced slice40_8canr0 :=
  tested68_sound slice40_8canr0 (by decide +kernel) (fastPoints68 slice40_8canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_8canr0_cover:Covers 10 6 12 13 0 (933/64) (59/4):=
  cover_leaf slice40_8canr0 slice40_8canr0_ok68.1 slice40_8canr0_ok68.2
theorem slice40_8can_cover:Covers 10 6 12 13 0 (933/64) (59/4):=
  slice40_8canr0_cover
def slice40_9canr0:Plan:=⟨(59/4),(477/32),2,12,10,6,12,13,0,103779103,15630322,810684957,1000000000,4278000000000,(5087867736349/489637318735429632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_9canr0_ok68 : Valid slice40_9canr0 ∧ Priced slice40_9canr0 :=
  tested68_sound slice40_9canr0 (by decide +kernel) (fastPoints68 slice40_9canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_9canr0_cover:Covers 10 6 12 13 0 (59/4) (477/32):=
  cover_leaf slice40_9canr0 slice40_9canr0_ok68.1 slice40_9canr0_ok68.2
theorem slice40_9can_cover:Covers 10 6 12 13 0 (59/4) (477/32):=
  slice40_9canr0_cover
def slice40_10canr0:Plan:=⟨(477/32),(241/16),2,12,10,6,12,13,0,103451425,15794161,810684957,1000000000,4278000000000,(5081364966439/489637318735429632),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_10canr0_ok68 : Valid slice40_10canr0 ∧ Priced slice40_10canr0 :=
  tested68_sound slice40_10canr0 (by decide +kernel) (fastPoints68 slice40_10canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_10canr0_cover:Covers 10 6 12 13 0 (477/32) (241/16):=
  cover_leaf slice40_10canr0 slice40_10canr0_ok68.1 slice40_10canr0_ok68.2
theorem slice40_10can_cover:Covers 10 6 12 13 0 (477/32) (241/16):=
  slice40_10canr0_cover
def slice40_11canr0:Plan:=⟨(241/16),(973/64),2,12,10,6,12,13,0,103156513,15941617,807996115,1000000000,4278000000000,(5075512437799/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_11canr0_ok68 : Valid slice40_11canr0 ∧ Priced slice40_11canr0 :=
  tested68_sound slice40_11canr0 (by decide +kernel) (fastPoints68 slice40_11canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_11canr0_cover:Covers 10 6 12 13 0 (241/16) (973/64):=
  cover_leaf slice40_11canr0 slice40_11canr0_ok68.1 slice40_11canr0_ok68.2
theorem slice40_11can_cover:Covers 10 6 12 13 0 (241/16) (973/64):=
  slice40_11canr0_cover
def slice40_12canr0:Plan:=⟨(973/64),(1955/128),2,12,10,6,12,13,0,103009057,16015345,807996115,1000000000,4278000000000,(5072586173479/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_12canr0_ok68 : Valid slice40_12canr0 ∧ Priced slice40_12canr0 :=
  tested68_sound slice40_12canr0 (by decide +kernel) (fastPoints68 slice40_12canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_12canr0_cover:Covers 10 6 12 13 0 (973/64) (1955/128):=
  cover_leaf slice40_12canr0 slice40_12canr0_ok68.1 slice40_12canr0_ok68.2
def slice40_12canr1:Plan:=⟨(1955/128),(491/32),2,12,10,6,12,13,0,102861601,16089073,807996115,1000000000,4278000000000,(5069659909159/488013312546570240),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_12canr1_ok68 : Valid slice40_12canr1 ∧ Priced slice40_12canr1 :=
  tested68_sound slice40_12canr1 (by decide +kernel) (fastPoints68 slice40_12canr1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_12canr1_cover:Covers 10 6 12 13 0 (1955/128) (491/32):=
  cover_leaf slice40_12canr1 slice40_12canr1_ok68.1 slice40_12canr1_ok68.2
theorem slice40_12can_cover:Covers 10 6 12 13 0 (973/64) (491/32):=
  (join slice40_12canr0_cover slice40_12canr1_cover)
def slice40_13canr0:Plan:=⟨(491/32),(495/32),2,12,10,6,12,13,0,102599457,16220145,805325051,1000000000,4278000000000,(10109028170321/972800087820337152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_13canr0_ok68 : Valid slice40_13canr0 ∧ Priced slice40_13canr0 :=
  tested68_sound slice40_13canr0 (by decide +kernel) (fastPoints68 slice40_13canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_13canr0_cover:Covers 10 6 12 13 0 (491/32) (495/32):=
  cover_leaf slice40_13canr0 slice40_13canr0_ok68.1 slice40_13canr0_ok68.2
theorem slice40_13can_cover:Covers 10 6 12 13 0 (491/32) (495/32):=
  slice40_13canr0_cover
def slice40_14canr0:Plan:=⟨(495/32),(997/64),2,12,10,6,12,13,0,102370081,16334833,805325051,1000000000,4278000000000,(10100117256785/972800087820337152),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_14canr0_ok68 : Valid slice40_14canr0 ∧ Priced slice40_14canr0 :=
  tested68_sound slice40_14canr0 (by decide +kernel) (fastPoints68 slice40_14canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_14canr0_cover:Covers 10 6 12 13 0 (495/32) (997/64):=
  cover_leaf slice40_14canr0 slice40_14canr0_ok68.1 slice40_14canr0_ok68.2
theorem slice40_14can_cover:Covers 10 6 12 13 0 (495/32) (997/64):=
  slice40_14canr0_cover
def slice40_15canr0:Plan:=⟨(997/64),(251/16),2,12,10,6,12,13,0,102140705,16449521,802671589,1000000000,4278000000000,(10091206343249/969594813051568128),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice40_15canr0_ok68 : Valid slice40_15canr0 ∧ Priced slice40_15canr0 :=
  tested68_sound slice40_15canr0 (by decide +kernel) (fastPoints68 slice40_15canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice40_15canr0_cover:Covers 10 6 12 13 0 (997/64) (251/16):=
  cover_leaf slice40_15canr0 slice40_15canr0_ok68.1 slice40_15canr0_ok68.2
theorem slice40_15can_cover:Covers 10 6 12 13 0 (997/64) (251/16):=
  slice40_15canr0_cover
def slice40_16canr0:Plan:=⟨(251/16),(63/4),1,10,10,6,12,13,0,80547616,16515057,928041370,1000000000,2797947365632,(293043015619/70064777346416640),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_16canr0_ok68 : Valid slice40_16canr0 ∧ Priced slice40_16canr0 :=
  tested68_sound slice40_16canr0 (by decide +kernel) (fastPoints68 slice40_16canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_16canr0_cover:Covers 10 6 12 13 0 (251/16) (63/4):=
  cover_leaf slice40_16canr0 slice40_16canr0_ok68.1 slice40_16canr0_ok68.2
def slice40_16canr1:Plan:=⟨(63/4),(253/16),1,10,10,6,12,13,0,80482080,16580593,924519388,1000000000,2797947365632,(97648682305/23266292202995712),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_16canr1_ok68 : Valid slice40_16canr1 ∧ Priced slice40_16canr1 :=
  tested68_sound slice40_16canr1 (by decide +kernel) (fastPoints68 slice40_16canr1 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_16canr1_cover:Covers 10 6 12 13 0 (63/4) (253/16):=
  cover_leaf slice40_16canr1 slice40_16canr1_ok68.1 slice40_16canr1_ok68.2
theorem slice40_16can_cover:Covers 10 6 12 13 0 (251/16) (253/16):=
  (join slice40_16canr0_cover slice40_16canr1_cover)
def slice40_17canr0:Plan:=⟨(253/16),(1021/64),1,10,10,6,12,13,0,80334624,16728049,924519388,1000000000,2797947365632,(97575955777/23266292202995712),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_17canr0_ok68 : Valid slice40_17canr0 ∧ Priced slice40_17canr0 :=
  tested68_sound slice40_17canr0 (by decide +kernel) (fastPoints68 slice40_17canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_17canr0_cover:Covers 10 6 12 13 0 (253/16) (1021/64):=
  cover_leaf slice40_17canr0 slice40_17canr0_ok68.1 slice40_17canr0_ok68.2
theorem slice40_17can_cover:Covers 10 6 12 13 0 (253/16) (1021/64):=
  slice40_17canr0_cover
def slice40_18canr0:Plan:=⟨(1021/64),(1031/64),1,10,10,6,12,13,0,80170785,16891888,921024038,1000000000,2797947365632,(48747574493/11589164420038656),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_18canr0_ok68 : Valid slice40_18canr0 ∧ Priced slice40_18canr0 :=
  tested68_sound slice40_18canr0 (by decide +kernel) (fastPoints68 slice40_18canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_18canr0_cover:Covers 10 6 12 13 0 (1021/64) (1031/64):=
  cover_leaf slice40_18canr0 slice40_18canr0_ok68.1 slice40_18canr0_ok68.2
theorem slice40_18can_cover:Covers 10 6 12 13 0 (1021/64) (1031/64):=
  slice40_18canr0_cover
def slice40_19canr0:Plan:=⟨(1031/64),(521/32),1,10,10,6,12,13,0,79990561,17072112,917555018,1000000000,2797947365632,(146109391511/34636542139957248),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_19canr0_ok68 : Valid slice40_19canr0 ∧ Priced slice40_19canr0 :=
  tested68_sound slice40_19canr0 (by decide +kernel) (fastPoints68 slice40_19canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_19canr0_cover:Covers 10 6 12 13 0 (1031/64) (521/32):=
  cover_leaf slice40_19canr0 slice40_19canr0_ok68.1 slice40_19canr0_ok68.2
theorem slice40_19can_cover:Covers 10 6 12 13 0 (1031/64) (521/32):=
  slice40_19canr0_cover
def slice40_20canr0:Plan:=⟨(521/32),(2097/128),1,10,10,6,12,13,0,79884065,17178608,914112031,1000000000,2797947365632,(146030604439/34506573732642816),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_20canr0_ok68 : Valid slice40_20canr0 ∧ Priced slice40_20canr0 :=
  tested68_sound slice40_20canr0 (by decide +kernel) (fastPoints68 slice40_20canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_20canr0_cover:Covers 10 6 12 13 0 (521/32) (2097/128):=
  cover_leaf slice40_20canr0 slice40_20canr0_ok68.1 slice40_20canr0_ok68.2
def slice40_20canr1:Plan:=⟨(2097/128),(1055/64),1,10,10,6,12,13,0,79777569,17285104,910694787,1000000000,2797947365632,(48650605789/11459192363679744),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_20canr1_ok68 : Valid slice40_20canr1 ∧ Priced slice40_20canr1 :=
  tested68_sound slice40_20canr1 (by decide +kernel) (fastPoints68 slice40_20canr1 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_20canr1_cover:Covers 10 6 12 13 0 (2097/128) (1055/64):=
  cover_leaf slice40_20canr1 slice40_20canr1_ok68.1 slice40_20canr1_ok68.2
theorem slice40_20can_cover:Covers 10 6 12 13 0 (521/32) (1055/64):=
  (join slice40_20canr0_cover slice40_20canr1_cover)
def slice40_21canr0:Plan:=⟨(1055/64),(1069/64),1,10,10,6,12,13,0,79548193,17514480,907302997,1000000000,2797947365632,(4653310940695/1095985321784377344),⟨262586806,23871528,23871528,0,0,0,44841923,3449379⟩⟩
private theorem slice40_21canr0_ok68 : Valid slice40_21canr0 ∧ Priced slice40_21canr0 :=
  tested68_sound slice40_21canr0 (by decide +kernel) (fastPoints68 slice40_21canr0 ⟨0,0,0,44841923,0⟩ ⟨23871528,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_21canr0_cover:Covers 10 6 12 13 0 (1055/64) (1069/64):=
  cover_leaf slice40_21canr0 slice40_21canr0_ok68.1 slice40_21canr0_ok68.2
theorem slice40_21can_cover:Covers 10 6 12 13 0 (1055/64) (1069/64):=
  slice40_21canr0_cover
def slice40_22canr0:Plan:=⟨(1069/64),(2155/128),1,10,10,6,12,13,0,79408929,17653744,903936378,1000000000,2797947365632,(4650104387095/1091918582205382656),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_22canr0_ok68 : Valid slice40_22canr0 ∧ Priced slice40_22canr0 :=
  tested68_sound slice40_22canr0 (by decide +kernel) (fastPoints68 slice40_22canr0 ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_22canr0_cover:Covers 10 6 12 13 0 (1069/64) (2155/128):=
  cover_leaf slice40_22canr0 slice40_22canr0_ok68.1 slice40_22canr0_ok68.2
def slice40_22canr1:Plan:=⟨(2155/128),(543/32),1,10,10,6,12,13,0,79269665,17793008,903936378,1000000000,2797947365632,(4646897833495/1091918582205382656),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_22canr1_ok68 : Valid slice40_22canr1 ∧ Priced slice40_22canr1 :=
  tested68_sound slice40_22canr1 (by decide +kernel) (fastPoints68 slice40_22canr1 ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_22canr1_cover:Covers 10 6 12 13 0 (2155/128) (543/32):=
  cover_leaf slice40_22canr1 slice40_22canr1_ok68.1 slice40_22canr1_ok68.2
theorem slice40_22can_cover:Covers 10 6 12 13 0 (1069/64) (543/32):=
  (join slice40_22canr0_cover slice40_22canr1_cover)
def slice40_23canr0:Plan:=⟨(543/32),(17),1,10,10,6,12,13,0,79236898,17825775,900594651,1000000000,2797947365632,(4646143374745/1087881911155556352),⟨0,0,0,0,0,0,44841923,3449379⟩⟩
private theorem slice40_23canr0_ok68 : Valid slice40_23canr0 ∧ Priced slice40_23canr0 :=
  tested68_sound slice40_23canr0 (by decide +kernel) (fastPoints68 slice40_23canr0 ⟨0,0,0,44841923,0⟩ ⟨0,0,0,44841923,0⟩ (by decide +kernel))
theorem slice40_23canr0_cover:Covers 10 6 12 13 0 (543/32) (17):=
  cover_leaf slice40_23canr0 slice40_23canr0_ok68.1 slice40_23canr0_ok68.2
def slice40_23canr1:Plan:=⟨(17),(80740271/4194300),0,6,10,6,12,13,0,70902719,20185068,893984777,1000000000,2036421049600,(271124052699/119988605635526656),⟨0,0,0,0,0,0,126507676,9731360⟩⟩
private theorem slice40_23canr1_ok68 : Valid slice40_23canr1 ∧ Priced slice40_23canr1 :=
  tested68_sound slice40_23canr1 (by decide +kernel) (fastPoints68 slice40_23canr1 ⟨0,0,0,126507676,0⟩ ⟨0,0,0,126507676,0⟩ (by decide +kernel))
theorem slice40_23canr1_cover:Covers 10 6 12 13 0 (17) (80740271/4194300):=
  cover_leaf slice40_23canr1 slice40_23canr1_ok68.1 slice40_23canr1_ok68.2
theorem slice40_23can_cover:Covers 10 6 12 13 0 (543/32) (80740271/4194300):=
  (join slice40_23canr0_cover slice40_23canr1_cover)
theorem coverX40_cover:Covers 10 6 12 13 0 (13631473/1048575) (80740271/4194300):= (join (join (join (join slice40_0can_cover (join slice40_1can_cover slice40_2can_cover)) (join slice40_3can_cover (join slice40_4can_cover slice40_5can_cover))) (join (join slice40_6can_cover (join slice40_7can_cover slice40_8can_cover)) (join slice40_9can_cover (join slice40_10can_cover slice40_11can_cover)))) (join (join (join slice40_12can_cover (join slice40_13can_cover slice40_14can_cover)) (join slice40_15can_cover (join slice40_16can_cover slice40_17can_cover))) (join (join slice40_18can_cover (join slice40_19can_cover slice40_20can_cover)) (join slice40_21can_cover (join slice40_22can_cover slice40_23can_cover)))))
def slice41_0canr0:Plan:=⟨(661/50),(215/16),2,10,10,8,12,13,0,95042173,14090227,897277541,1000000000,3526000000000,(4067286421013/541937488223010816),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_0canr0_ok68 : Valid slice41_0canr0 ∧ Priced slice41_0canr0 :=
  tested68_sound slice41_0canr0 (by decide +kernel) (fastPoints68 slice41_0canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_0canr0_cover:Covers 10 8 12 13 0 (661/50) (215/16):=
  cover_leaf slice41_0canr0 slice41_0canr0_ok68.1 slice41_0canr0_ok68.2
theorem slice41_0can_cover:Covers 10 8 12 13 0 (661/50) (215/16):=
  slice41_0canr0_cover
def slice41_1canr0:Plan:=⟨(215/16),(873/64),2,10,10,8,12,13,0,94616189,14303219,893984777,1000000000,3526000000000,(4060174618133/539948725359869952),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_1canr0_ok68 : Valid slice41_1canr0 ∧ Priced slice41_1canr0 :=
  tested68_sound slice41_1canr0 (by decide +kernel) (fastPoints68 slice41_1canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_1canr0_cover:Covers 10 8 12 13 0 (215/16) (873/64):=
  cover_leaf slice41_1canr0 slice41_1canr0_ok68.1 slice41_1canr0_ok68.2
theorem slice41_1can_cover:Covers 10 8 12 13 0 (215/16) (873/64):=
  slice41_1canr0_cover
def slice41_2canr0:Plan:=⟨(873/64),(885/64),2,10,10,8,12,13,0,94222973,14499827,890716091,1000000000,3526000000000,(8090547894209/1075949010243551232),⟨7812500,868056,868056,0,3752241,3752241,0,0⟩⟩
private theorem slice41_2canr0_ok68 : Valid slice41_2canr0 ∧ Priced slice41_2canr0 :=
  tested68_sound slice41_2canr0 (by decide +kernel) (fastPoints68 slice41_2canr0 ⟨0,0,3752241,0,3752241⟩ ⟨868056,0,3752241,0,3752241⟩ (by decide +kernel))
theorem slice41_2canr0_cover:Covers 10 8 12 13 0 (873/64) (885/64):=
  cover_leaf slice41_2canr0 slice41_2canr0_ok68.1 slice41_2canr0_ok68.2
theorem slice41_2can_cover:Covers 10 8 12 13 0 (873/64) (885/64):=
  slice41_2canr0_cover
def slice41_3canr0:Plan:=⟨(885/64),(897/64),2,12,10,8,12,13,0,105646879,14696434,821621696,1000000000,4278000000000,(50457554317/4865126352027648),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_3canr0_ok68 : Valid slice41_3canr0 ∧ Priced slice41_3canr0 :=
  tested68_sound slice41_3canr0 (by decide +kernel) (fastPoints68 slice41_3canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_3canr0_cover:Covers 10 8 12 13 0 (885/64) (897/64):=
  cover_leaf slice41_3canr0 slice41_3canr0_ok68.1 slice41_3canr0_ok68.2
theorem slice41_3can_cover:Covers 10 8 12 13 0 (885/64) (897/64):=
  slice41_3canr0_cover
def slice41_4canr0:Plan:=⟨(897/64),(909/64),2,12,10,8,12,13,0,105253663,14893042,818859939,1000000000,4278000000000,(285474488863/27476380140699648),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_4canr0_ok68 : Valid slice41_4canr0 ∧ Priced slice41_4canr0 :=
  tested68_sound slice41_4canr0 (by decide +kernel) (fastPoints68 slice41_4canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_4canr0_cover:Covers 10 8 12 13 0 (897/64) (909/64):=
  cover_leaf slice41_4canr0 slice41_4canr0_ok68.1 slice41_4canr0_ok68.2
theorem slice41_4can_cover:Covers 10 8 12 13 0 (897/64) (909/64):=
  slice41_4canr0_cover
def slice41_5canr0:Plan:=⟨(909/64),(915/64),2,12,10,8,12,13,0,105057055,14991346,818859939,1000000000,4278000000000,(855745988189/82429140422098944),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_5canr0_ok68 : Valid slice41_5canr0 ∧ Priced slice41_5canr0 :=
  tested68_sound slice41_5canr0 (by decide +kernel) (fastPoints68 slice41_5canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_5canr0_cover:Covers 10 8 12 13 0 (909/64) (915/64):=
  cover_leaf slice41_5canr0 slice41_5canr0_ok68.1 slice41_5canr0_ok68.2
def slice41_5canr1:Plan:=⟨(915/64),(921/64),2,12,10,8,12,13,0,104860447,15089650,816116687,1000000000,4278000000000,(855068509789/82152995634020352),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_5canr1_ok68 : Valid slice41_5canr1 ∧ Priced slice41_5canr1 :=
  tested68_sound slice41_5canr1 (by decide +kernel) (fastPoints68 slice41_5canr1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_5canr1_cover:Covers 10 8 12 13 0 (915/64) (921/64):=
  cover_leaf slice41_5canr1 slice41_5canr1_ok68.1 slice41_5canr1_ok68.2
theorem slice41_5can_cover:Covers 10 8 12 13 0 (909/64) (921/64):=
  (join slice41_5canr0_cover slice41_5canr1_cover)
def slice41_6canr0:Plan:=⟨(921/64),(233/16),2,12,10,8,12,13,0,104499999,15269874,816116687,1000000000,4278000000000,(1136149844643/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_6canr0_ok68 : Valid slice41_6canr0 ∧ Priced slice41_6canr0 :=
  tested68_sound slice41_6canr0 (by decide +kernel) (fastPoints68 slice41_6canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_6canr0_cover:Covers 10 8 12 13 0 (921/64) (233/16):=
  cover_leaf slice41_6canr0 slice41_6canr0_ok68.1 slice41_6canr0_ok68.2
theorem slice41_6can_cover:Covers 10 8 12 13 0 (921/64) (233/16):=
  slice41_6canr0_cover
def slice41_7canr0:Plan:=⟨(233/16),(943/64),2,12,10,8,12,13,0,104139551,15450098,813391754,1000000000,4278000000000,(1134528189091/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice41_7canr0_ok68 : Valid slice41_7canr0 ∧ Priced slice41_7canr0 :=
  tested68_sound slice41_7canr0 (by decide +kernel) (fastPoints68 slice41_7canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice41_7canr0_cover:Covers 10 8 12 13 0 (233/16) (943/64):=
  cover_leaf slice41_7canr0 slice41_7canr0_ok68.1 slice41_7canr0_ok68.2
theorem slice41_7can_cover:Covers 10 8 12 13 0 (233/16) (943/64):=
  slice41_7canr0_cover
def slice41_8canr0:Plan:=⟨(943/64),(1899/128),1,10,10,8,12,13,0,81506079,15556594,946061606,1000000000,2705571427584,(524887783505/126978239305351168),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_8canr0_ok68 : Valid slice41_8canr0 ∧ Priced slice41_8canr0 :=
  tested68_sound slice41_8canr0 (by decide +kernel) (fastPoints68 slice41_8canr0 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_8canr0_cover:Covers 10 8 12 13 0 (943/64) (1899/128):=
  cover_leaf slice41_8canr0 slice41_8canr0_ok68.1 slice41_8canr0_ok68.2
def slice41_8canr1:Plan:=⟨(1899/128),(239/16),1,10,10,8,12,13,0,81399583,15663090,946061606,1000000000,2705571427584,(4721402890969/1142804153748160512),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_8canr1_ok68 : Valid slice41_8canr1 ∧ Priced slice41_8canr1 :=
  tested68_sound slice41_8canr1 (by decide +kernel) (fastPoints68 slice41_8canr1 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_8canr1_cover:Covers 10 8 12 13 0 (1899/128) (239/16):=
  cover_leaf slice41_8canr1 slice41_8canr1_ok68.1 slice41_8canr1_ok68.2
theorem slice41_8can_cover:Covers 10 8 12 13 0 (943/64) (239/16):=
  (join slice41_8canr0_cover slice41_8canr1_cover)
def slice41_9canr0:Plan:=⟨(239/16),(971/64),1,10,10,8,12,13,0,81153824,15908849,938770181,1000000000,2705571427584,(1178858136551/283499101817929728),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_9canr0_ok68 : Valid slice41_9canr0 ∧ Priced slice41_9canr0 :=
  tested68_sound slice41_9canr0 (by decide +kernel) (fastPoints68 slice41_9canr0 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_9canr0_cover:Covers 10 8 12 13 0 (239/16) (971/64):=
  cover_leaf slice41_9canr0 slice41_9canr0_ok68.1 slice41_9canr0_ok68.2
theorem slice41_9can_cover:Covers 10 8 12 13 0 (239/16) (971/64):=
  slice41_9canr0_cover
def slice41_10canr0:Plan:=⟨(971/64),(989/64),1,10,10,8,12,13,0,80858912,16203761,935166453,1000000000,2705571427584,(1177067025383/282410812402827264),⟨0,0,0,0,0,0,55348876,4257606⟩⟩
private theorem slice41_10canr0_ok68 : Valid slice41_10canr0 ∧ Priced slice41_10canr0 :=
  tested68_sound slice41_10canr0 (by decide +kernel) (fastPoints68 slice41_10canr0 ⟨0,0,0,55348876,0⟩ ⟨0,0,0,55348876,0⟩ (by decide +kernel))
theorem slice41_10canr0_cover:Covers 10 8 12 13 0 (971/64) (989/64):=
  cover_leaf slice41_10canr0 slice41_10canr0_ok68.1 slice41_10canr0_ok68.2
theorem slice41_10can_cover:Covers 10 8 12 13 0 (971/64) (989/64):=
  slice41_10canr0_cover
def slice41_11canr0:Plan:=⟨(989/64),(45088721/2796200),0,6,10,8,12,13,0,70902719,16908271,984286349,1000000000,1923428570112,(271124052699/132108677464195072),⟨0,0,0,0,0,0,121445106,9341932⟩⟩
private theorem slice41_11canr0_ok68 : Valid slice41_11canr0 ∧ Priced slice41_11canr0 :=
  tested68_sound slice41_11canr0 (by decide +kernel) (fastPoints68 slice41_11canr0 ⟨0,0,0,121445106,0⟩ ⟨0,0,0,121445106,0⟩ (by decide +kernel))
theorem slice41_11canr0_cover:Covers 10 8 12 13 0 (989/64) (45088721/2796200):=
  cover_leaf slice41_11canr0 slice41_11canr0_ok68.1 slice41_11canr0_ok68.2
theorem slice41_11can_cover:Covers 10 8 12 13 0 (989/64) (45088721/2796200):=
  slice41_11canr0_cover
theorem coverX41_cover:Covers 10 8 12 13 0 (661/50) (45088721/2796200):= (join (join (join slice41_0can_cover (join slice41_1can_cover slice41_2can_cover)) (join slice41_3can_cover (join slice41_4can_cover slice41_5can_cover))) (join (join slice41_6can_cover (join slice41_7can_cover slice41_8can_cover)) (join slice41_9can_cover (join slice41_10can_cover slice41_11can_cover))))
def slice42_0canr0:Plan:=⟨(701/50),(141/10),2,10,12,12,13,14,0,93652811,14784908,887471221,1000000000,3526000000000,(2017987516253/268007334633013248),⟨0,0,0,0,3877315,3877315,0,0⟩⟩
private theorem slice42_0canr0_ok68 : Valid slice42_0canr0 ∧ Priced slice42_0canr0 :=
  tested68_sound slice42_0canr0 (by decide +kernel) (fastPoints68 slice42_0canr0 ⟨0,0,3877315,0,3877315⟩ ⟨0,0,3877315,0,3877315⟩ (by decide +kernel))
theorem slice42_0canr0_cover:Covers 12 12 13 14 0 (701/50) (141/10):=
  cover_leaf slice42_0canr0 slice42_0canr0_ok68.1 slice42_0canr0_ok68.2
theorem slice42_0can_cover:Covers 12 12 13 14 0 (701/50) (141/10):=
  slice42_0canr0_cover
theorem coverX42_cover:Covers 12 12 13 14 0 (701/50) (141/10):= slice42_0can_cover
def slice43_0canr0:Plan:=⟨(141/10),(457/32),2,12,12,12,13,14,0,105089823,14974962,818859939,1000000000,4278000000000,(2567576703767/247287421266296832),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_0canr0_ok68 : Valid slice43_0canr0 ∧ Priced slice43_0canr0 :=
  tested68_sound slice43_0canr0 (by decide +kernel) (fastPoints68 slice43_0canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_0canr0_cover:Covers 12 12 13 14 0 (141/10) (457/32):=
  cover_leaf slice43_0canr0 slice43_0canr0_ok68.1 slice43_0canr0_ok68.2
theorem slice43_0can_cover:Covers 12 12 13 14 0 (141/10) (457/32):=
  slice43_0canr0_cover
def slice43_1canr0:Plan:=⟨(457/32),(115/8),2,12,12,12,13,14,0,104893215,15073266,816116687,1000000000,4278000000000,(2565544268567/246458986902061056),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_1canr0_ok68 : Valid slice43_1canr0 ∧ Priced slice43_1canr0 :=
  tested68_sound slice43_1canr0 (by decide +kernel) (fastPoints68 slice43_1canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_1canr0_cover:Covers 12 12 13 14 0 (457/32) (115/8):=
  cover_leaf slice43_1canr0 slice43_1canr0_ok68.1 slice43_1canr0_ok68.2
def slice43_1canr1:Plan:=⟨(115/8),(463/32),2,12,12,12,13,14,0,104696607,15171570,816116687,1000000000,4278000000000,(1137034384035/109537327512027136),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_1canr1_ok68 : Valid slice43_1canr1 ∧ Priced slice43_1canr1 :=
  tested68_sound slice43_1canr1 (by decide +kernel) (fastPoints68 slice43_1canr1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_1canr1_cover:Covers 12 12 13 14 0 (115/8) (463/32):=
  cover_leaf slice43_1canr1 slice43_1canr1_ok68.1 slice43_1canr1_ok68.2
theorem slice43_1can_cover:Covers 12 12 13 14 0 (457/32) (463/32):=
  (join slice43_1canr0_cover slice43_1canr1_cover)
def slice43_2canr0:Plan:=⟨(463/32),(937/64),2,12,12,12,13,14,0,104336159,15351794,813391754,1000000000,4278000000000,(1135412728483/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_2canr0_ok68 : Valid slice43_2canr0 ∧ Priced slice43_2canr0 :=
  tested68_sound slice43_2canr0 (by decide +kernel) (fastPoints68 slice43_2canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_2canr0_cover:Covers 12 12 13 14 0 (463/32) (937/64):=
  cover_leaf slice43_2canr0 slice43_2canr0_ok68.1 slice43_2canr0_ok68.2
theorem slice43_2can_cover:Covers 12 12 13 14 0 (463/32) (937/64):=
  slice43_2canr0_cover
def slice43_3canr0:Plan:=⟨(937/64),(1885/128),2,12,12,12,13,14,0,104155935,15441906,813391754,1000000000,4278000000000,(1134601900707/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_3canr0_ok68 : Valid slice43_3canr0 ∧ Priced slice43_3canr0 :=
  tested68_sound slice43_3canr0 (by decide +kernel) (fastPoints68 slice43_3canr0 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_3canr0_cover:Covers 12 12 13 14 0 (937/64) (1885/128):=
  cover_leaf slice43_3canr0 slice43_3canr0_ok68.1 slice43_3canr0_ok68.2
def slice43_3canr1:Plan:=⟨(1885/128),(237/16),2,12,12,12,13,14,0,103975711,15532018,813391754,1000000000,4278000000000,(1133791072931/109171593195814912),⟨0,0,0,0,0,0,0,0⟩⟩
private theorem slice43_3canr1_ok68 : Valid slice43_3canr1 ∧ Priced slice43_3canr1 :=
  tested68_sound slice43_3canr1 (by decide +kernel) (fastPoints68 slice43_3canr1 ⟨0,0,0,0,0⟩ ⟨0,0,0,0,0⟩ (by decide +kernel))
theorem slice43_3canr1_cover:Covers 12 12 13 14 0 (1885/128) (237/16):=
  cover_leaf slice43_3canr1 slice43_3canr1_ok68.1 slice43_3canr1_ok68.2
theorem slice43_3can_cover:Covers 12 12 13 14 0 (937/64) (237/16):=
  (join slice43_3canr0_cover slice43_3canr1_cover)
def slice43_4canr0:Plan:=⟨(237/16),(959/64),1,10,12,12,13,14,0,81350431,15712242,942401790,1000000000,2772576918912,(4720208816857/1138383244052398080),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_4canr0_ok68 : Valid slice43_4canr0 ∧ Priced slice43_4canr0 :=
  tested68_sound slice43_4canr0 (by decide +kernel) (fastPoints68 slice43_4canr0 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_4canr0_cover:Covers 12 12 13 14 0 (237/16) (959/64):=
  cover_leaf slice43_4canr0 slice43_4canr0_ok68.1 slice43_4canr0_ok68.2
theorem slice43_4can_cover:Covers 12 12 13 14 0 (237/16) (959/64):=
  slice43_4canr0_cover
def slice43_5canr0:Plan:=⟨(959/64),(243/16),1,10,12,12,13,14,0,81137440,15925233,938770181,1000000000,2772576918912,(1178758630375/283499101817929728),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_5canr0_ok68 : Valid slice43_5canr0 ∧ Priced slice43_5canr0 :=
  tested68_sound slice43_5canr0 (by decide +kernel) (fastPoints68 slice43_5canr0 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_5canr0_cover:Covers 12 12 13 14 0 (959/64) (243/16):=
  cover_leaf slice43_5canr0 slice43_5canr0_ok68.1 slice43_5canr0_ok68.2
theorem slice43_5can_cover:Covers 12 12 13 14 0 (959/64) (243/16):=
  slice43_5canr0_cover
def slice43_6canr0:Plan:=⟨(243/16),(245/16),1,10,12,12,13,14,0,81006368,16056305,935166453,1000000000,2772576918912,(1177962580967/282410812402827264),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_6canr0_ok68 : Valid slice43_6canr0 ∧ Priced slice43_6canr0 :=
  tested68_sound slice43_6canr0 (by decide +kernel) (fastPoints68 slice43_6canr0 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_6canr0_cover:Covers 12 12 13 14 0 (243/16) (245/16):=
  cover_leaf slice43_6canr0 slice43_6canr0_ok68.1 slice43_6canr0_ok68.2
def slice43_6canr1:Plan:=⟨(245/16),(247/16),1,10,12,12,13,14,0,80875296,16187377,935166453,1000000000,2772576918912,(392388843853/94136937467609088),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_6canr1_ok68 : Valid slice43_6canr1 ∧ Priced slice43_6canr1 :=
  tested68_sound slice43_6canr1 (by decide +kernel) (fastPoints68 slice43_6canr1 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_6canr1_cover:Covers 12 12 13 14 0 (245/16) (247/16):=
  cover_leaf slice43_6canr1 slice43_6canr1_ok68.1 slice43_6canr1_ok68.2
theorem slice43_6can_cover:Covers 12 12 13 14 0 (243/16) (247/16):=
  (join slice43_6canr0_cover slice43_6canr1_cover)
def slice43_7canr0:Plan:=⟨(247/16),(1995/128),1,10,12,12,13,14,0,80719648,16343025,931590288,1000000000,2772576918912,(293297558467/70332711683751936),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_7canr0_ok68 : Valid slice43_7canr0 ∧ Priced slice43_7canr0 :=
  tested68_sound slice43_7canr0 (by decide +kernel) (fastPoints68 slice43_7canr0 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_7canr0_cover:Covers 12 12 13 14 0 (247/16) (1995/128):=
  cover_leaf slice43_7canr0 slice43_7canr0_ok68.1 slice43_7canr0_ok68.2
def slice43_7canr1:Plan:=⟨(1995/128),(1007/64),1,10,12,12,13,14,0,80564000,16498673,928041370,1000000000,2772576918912,(58613451559/14012955469283328),⟨262586806,23871528,23871528,0,0,35289798,0,2520700⟩⟩
private theorem slice43_7canr1_ok68 : Valid slice43_7canr1 ∧ Priced slice43_7canr1 :=
  tested68_sound slice43_7canr1 (by decide +kernel) (fastPoints68 slice43_7canr1 ⟨0,0,35289798,0,0⟩ ⟨23871528,0,35289798,0,0⟩ (by decide +kernel))
theorem slice43_7canr1_cover:Covers 12 12 13 14 0 (1995/128) (1007/64):=
  cover_leaf slice43_7canr1 slice43_7canr1_ok68.1 slice43_7canr1_ok68.2
theorem slice43_7can_cover:Covers 12 12 13 14 0 (247/16) (1007/64):=
  (join slice43_7canr0_cover slice43_7canr1_cover)
def slice43_8canr0:Plan:=⟨(1007/64),(47185871/2796200),0,6,12,12,13,14,0,70902719,17694702,960989612,1000000000,1964846152960,(271124052699/128981842354241536),⟨124131945,11284723,11284723,0,0,99559295,0,7111379⟩⟩
private theorem slice43_8canr0_ok68 : Valid slice43_8canr0 ∧ Priced slice43_8canr0 :=
  tested68_sound slice43_8canr0 (by decide +kernel) (fastPoints68 slice43_8canr0 ⟨0,0,99559295,0,0⟩ ⟨11284723,0,99559295,0,0⟩ (by decide +kernel))
theorem slice43_8canr0_cover:Covers 12 12 13 14 0 (1007/64) (47185871/2796200):=
  cover_leaf slice43_8canr0 slice43_8canr0_ok68.1 slice43_8canr0_ok68.2
theorem slice43_8can_cover:Covers 12 12 13 14 0 (1007/64) (47185871/2796200):=
  slice43_8canr0_cover
theorem coverX43_cover:Covers 12 12 13 14 0 (141/10) (47185871/2796200):= (join (join (join slice43_0can_cover slice43_1can_cover) (join slice43_2can_cover slice43_3can_cover)) (join (join slice43_4can_cover slice43_5can_cover) (join slice43_6can_cover (join slice43_7can_cover slice43_8can_cover))))
