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
def slice38_0canr0:Plan:=⟨(10485748/1048575),(678427961/67108800),2,6,8,4,7,10,0,78387513,10600437,1141034652,1000000000,2253000000000,(2442056702413/689161853523197952),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem slice38_0canr0_ok68 : Valid slice38_0canr0 ∧ Priced slice38_0canr0 :=
  tested68_sound slice38_0canr0 (by decide +kernel) (fastPoints68 slice38_0canr0 ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem slice38_0canr0_cover:Covers 8 4 7 10 0 (10485748/1048575) (678427961/67108800):=
  cover_leaf slice38_0canr0 slice38_0canr0_ok68.1 slice38_0canr0_ok68.2
def slice38_0canr1:Plan:=⟨(678427961/67108800),(327/32),2,10,8,4,7,10,0,101792375,10715126,942401790,1000000000,3523857142272,(708831005621/94865270337699840),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_0canr1_ok68 : Valid slice38_0canr1 ∧ Priced slice38_0canr1 :=
  tested68_sound slice38_0canr1 (by decide +kernel) (fastPoints68 slice38_0canr1 ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_0canr1_cover:Covers 8 4 7 10 0 (678427961/67108800) (327/32):=
  cover_leaf slice38_0canr1 slice38_0canr1_ok68.1 slice38_0canr1_ok68.2
theorem slice38_0can_cover:Covers 8 4 7 10 0 (10485748/1048575) (327/32):=
  (join slice38_0canr0_cover slice38_0canr1_cover)
def slice38_1canr0:Plan:=⟨(327/32),(333/32),2,10,8,4,7,10,0,101399159,10911734,938770181,1000000000,3523857142272,(33091167475/4429673465905152),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_1canr0_ok68 : Valid slice38_1canr0 ∧ Priced slice38_1canr0 :=
  tested68_sound slice38_1canr0 (by decide +kernel) (fastPoints68 slice38_1canr0 ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_1canr0_cover:Covers 8 4 7 10 0 (327/32) (333/32):=
  cover_leaf slice38_1canr0 slice38_1canr0_ok68.1 slice38_1canr0_ok68.2
theorem slice38_1can_cover:Covers 8 4 7 10 0 (327/32) (333/32):=
  slice38_1canr0_cover
def slice38_2canr0:Plan:=⟨(333/32),(339/32),2,10,8,4,7,10,0,101005943,11108342,935166453,1000000000,3523857142272,(33032701171/4412668943794176),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_2canr0_ok68 : Valid slice38_2canr0 ∧ Priced slice38_2canr0 :=
  tested68_sound slice38_2canr0 (by decide +kernel) (fastPoints68 slice38_2canr0 ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_2canr0_cover:Covers 8 4 7 10 0 (333/32) (339/32):=
  cover_leaf slice38_2canr0 slice38_2canr0_ok68.1 slice38_2canr0_ok68.2
theorem slice38_2can_cover:Covers 8 4 7 10 0 (333/32) (339/32):=
  slice38_2canr0_cover
def slice38_3canr0:Plan:=⟨(339/32),(171/16),2,10,8,4,7,10,0,100809335,11206646,935166453,1000000000,3520682537536,(33003468019/4412668943794176),⟨280864198,40123457,40123457,0,1,2342373,0,234238⟩⟩
private theorem slice38_3canr0_ok68 : Valid slice38_3canr0 ∧ Priced slice38_3canr0 :=
  tested68_sound slice38_3canr0 (by decide +kernel) (fastPoints68 slice38_3canr0 ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_3canr0_cover:Covers 8 4 7 10 0 (339/32) (171/16):=
  cover_leaf slice38_3canr0 slice38_3canr0_ok68.1 slice38_3canr0_ok68.2
def slice38_3canr1:Plan:=⟨(171/16),(345/32),2,10,8,4,7,10,0,100612727,11304950,931590288,1000000000,3520682537536,(1052782360747/140665423367503872),⟨280864198,40123457,40123457,0,1,2342373,0,234238⟩⟩
private theorem slice38_3canr1_ok68 : Valid slice38_3canr1 ∧ Priced slice38_3canr1 :=
  tested68_sound slice38_3canr1 (by decide +kernel) (fastPoints68 slice38_3canr1 ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_3canr1_cover:Covers 8 4 7 10 0 (171/16) (345/32):=
  cover_leaf slice38_3canr1 slice38_3canr1_ok68.1 slice38_3canr1_ok68.2
theorem slice38_3can_cover:Covers 8 4 7 10 0 (339/32) (345/32):=
  (join slice38_3canr0_cover slice38_3canr1_cover)
def slice38_4canr0:Plan:=⟨(345/32),(87/8),2,10,8,4,7,10,0,100416119,11403254,931590288,1000000000,3520682537536,(1051867150507/140665423367503872),⟨280864198,40123457,40123457,0,0,2342373,0,234238⟩⟩
private theorem slice38_4canr0_ok68 : Valid slice38_4canr0 ∧ Priced slice38_4canr0 :=
  tested68_sound slice38_4canr0 (by decide +kernel) (fastPoints68 slice38_4canr0 ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_4canr0_cover:Covers 8 4 7 10 0 (345/32) (87/8):=
  cover_leaf slice38_4canr0 slice38_4canr0_ok68.1 slice38_4canr0_ok68.2
def slice38_4canr1:Plan:=⟨(87/8),(351/32),2,10,8,4,7,10,0,100219511,11501558,931590288,1000000000,3520682537536,(1050951940267/140665423367503872),⟨280864198,40123457,40123457,0,0,2342373,0,234238⟩⟩
private theorem slice38_4canr1_ok68 : Valid slice38_4canr1 ∧ Priced slice38_4canr1 :=
  tested68_sound slice38_4canr1 (by decide +kernel) (fastPoints68 slice38_4canr1 ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_4canr1_cover:Covers 8 4 7 10 0 (87/8) (351/32):=
  cover_leaf slice38_4canr1 slice38_4canr1_ok68.1 slice38_4canr1_ok68.2
theorem slice38_4can_cover:Covers 8 4 7 10 0 (345/32) (351/32):=
  (join slice38_4canr0_cover slice38_4canr1_cover)
def slice38_5canr0:Plan:=⟨(351/32),(357/32),2,10,8,4,7,10,0,99826297,11698165,928041370,1000000000,3520682537280,(1049121529097/140129554692833280),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_5canr0_ok68 : Valid slice38_5canr0 ∧ Priced slice38_5canr0 :=
  tested68_sound slice38_5canr0 (by decide +kernel) (fastPoints68 slice38_5canr0 ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_5canr0_cover:Covers 8 4 7 10 0 (351/32) (357/32):=
  cover_leaf slice38_5canr0 slice38_5canr0_ok68.1 slice38_5canr0_ok68.2
theorem slice38_5can_cover:Covers 8 4 7 10 0 (351/32) (357/32):=
  slice38_5canr0_cover
def slice38_6canr0:Plan:=⟨(357/32),(1441/128),2,10,8,4,7,10,0,99613305,11804661,924519388,1000000000,3520682537280,(348594401525/46532584405991424),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_6canr0_ok68 : Valid slice38_6canr0 ∧ Priced slice38_6canr0 :=
  tested68_sound slice38_6canr0 (by decide +kernel) (fastPoints68 slice38_6canr0 ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_6canr0_cover:Covers 8 4 7 10 0 (357/32) (1441/128):=
  cover_leaf slice38_6canr0 slice38_6canr0_ok68.1 slice38_6canr0_ok68.2
def slice38_6canr1:Plan:=⟨(1441/128),(727/64),2,10,8,4,7,10,0,99400313,11911157,924519388,1000000000,3520682537280,(1044812174047/139597753217974272),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_6canr1_ok68 : Valid slice38_6canr1 ∧ Priced slice38_6canr1 :=
  tested68_sound slice38_6canr1 (by decide +kernel) (fastPoints68 slice38_6canr1 ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_6canr1_cover:Covers 8 4 7 10 0 (1441/128) (727/64):=
  cover_leaf slice38_6canr1 slice38_6canr1_ok68.1 slice38_6canr1_ok68.2
theorem slice38_6can_cover:Covers 8 4 7 10 0 (357/32) (727/64):=
  (join slice38_6canr0_cover slice38_6canr1_cover)
def slice38_7canr0:Plan:=⟨(727/64),(185/16),2,10,8,4,7,10,0,98974329,12124149,921024038,1000000000,3520682537280,(115874456999/15452219226718208),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_7canr0_ok68 : Valid slice38_7canr0 ∧ Priced slice38_7canr0 :=
  tested68_sound slice38_7canr0 (by decide +kernel) (fastPoints68 slice38_7canr0 ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_7canr0_cover:Covers 8 4 7 10 0 (727/64) (185/16):=
  cover_leaf slice38_7canr0 slice38_7canr0_ok68.1 slice38_7canr0_ok68.2
theorem slice38_7can_cover:Covers 8 4 7 10 0 (727/64) (185/16):=
  slice38_7canr0_cover
def slice38_8canr0:Plan:=⟨(185/16),(1979/100),0,6,8,4,7,10,0,70902719,20751300,881051893,1000000000,1701857140672,(271124052699/118252783328559104),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem slice38_8canr0_ok68 : Valid slice38_8canr0 ∧ Priced slice38_8canr0 :=
  tested68_sound slice38_8canr0 (by decide +kernel) (fastPoints68 slice38_8canr0 ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem slice38_8canr0_cover:Covers 8 4 7 10 0 (185/16) (1979/100):=
  cover_leaf slice38_8canr0 slice38_8canr0_ok68.1 slice38_8canr0_ok68.2
theorem slice38_8can_cover:Covers 8 4 7 10 0 (185/16) (1979/100):=
  slice38_8canr0_cover
theorem coverX38_cover:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join slice38_0can_cover slice38_1can_cover) (join slice38_2can_cover slice38_3can_cover)) (join (join slice38_4can_cover slice38_5can_cover) (join slice38_6can_cover (join slice38_7can_cover slice38_8can_cover))))
def slice39_0canr0:Plan:=⟨(527/50),(343/32),2,10,8,6,9,10,1,100743799,11239414,935166453,1000000000,3524124993472,(32993723635/4412668943794176),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_0canr0_ok68 : Valid slice39_0canr0 ∧ Priced slice39_0canr0 :=
  tested68_sound slice39_0canr0 (by decide +kernel) (fastPoints68 slice39_0canr0 ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_0canr0_cover:Covers 8 6 9 10 1 (527/50) (343/32):=
  cover_leaf slice39_0canr0 slice39_0canr0_ok68.1 slice39_0canr0_ok68.2
theorem slice39_0can_cover:Covers 8 6 9 10 1 (527/50) (343/32):=
  slice39_0canr0_cover
def slice39_1canr0:Plan:=⟨(343/32),(173/16),2,10,8,6,9,10,1,100547191,11337718,931590288,1000000000,3524124993472,(1052477290667/140665423367503872),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_1canr0_ok68 : Valid slice39_1canr0 ∧ Priced slice39_1canr0 :=
  tested68_sound slice39_1canr0 (by decide +kernel) (fastPoints68 slice39_1canr0 ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_1canr0_cover:Covers 8 6 9 10 1 (343/32) (173/16):=
  cover_leaf slice39_1canr0 slice39_1canr0_ok68.1 slice39_1canr0_ok68.2
def slice39_1canr1:Plan:=⟨(173/16),(349/32),2,10,8,6,9,10,1,100350583,11436022,931590288,1000000000,3524124993472,(1051562080427/140665423367503872),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_1canr1_ok68 : Valid slice39_1canr1 ∧ Priced slice39_1canr1 :=
  tested68_sound slice39_1canr1 (by decide +kernel) (fastPoints68 slice39_1canr1 ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_1canr1_cover:Covers 8 6 9 10 1 (173/16) (349/32):=
  cover_leaf slice39_1canr1 slice39_1canr1_ok68.1 slice39_1canr1_ok68.2
theorem slice39_1can_cover:Covers 8 6 9 10 1 (343/32) (349/32):=
  (join slice39_1canr0_cover slice39_1canr1_cover)
def slice39_2canr0:Plan:=⟨(349/32),(11),2,10,8,6,9,10,1,100153977,11534325,928041370,1000000000,3521694439680,(350215626499/46709851564277760),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_2canr0_ok68 : Valid slice39_2canr0 ∧ Priced slice39_2canr0 :=
  tested68_sound slice39_2canr0 (by decide +kernel) (fastPoints68 slice39_2canr0 ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_2canr0_cover:Covers 8 6 9 10 1 (349/32) (11):=
  cover_leaf slice39_2canr0 slice39_2canr0_ok68.1 slice39_2canr0_ok68.2
def slice39_2canr1:Plan:=⟨(11),(355/32),2,10,8,6,9,10,1,99957369,11632629,928041370,1000000000,3521694439680,(349910556419/46709851564277760),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_2canr1_ok68 : Valid slice39_2canr1 ∧ Priced slice39_2canr1 :=
  tested68_sound slice39_2canr1 (by decide +kernel) (fastPoints68 slice39_2canr1 ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_2canr1_cover:Covers 8 6 9 10 1 (11) (355/32):=
  cover_leaf slice39_2canr1 slice39_2canr1_ok68.1 slice39_2canr1_ok68.2
theorem slice39_2can_cover:Covers 8 6 9 10 1 (349/32) (355/32):=
  (join slice39_2canr0_cover slice39_2canr1_cover)
def slice39_3canr0:Plan:=⟨(355/32),(361/32),2,10,8,6,9,10,1,99564153,11829237,924519388,1000000000,3524124991488,(116173235623/15510861468663808),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_3canr0_ok68 : Valid slice39_3canr0 ∧ Priced slice39_3canr0 :=
  tested68_sound slice39_3canr0 (by decide +kernel) (fastPoints68 slice39_3canr0 ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_3canr0_cover:Covers 8 6 9 10 1 (355/32) (361/32):=
  cover_leaf slice39_3canr0 slice39_3canr0_ok68.1 slice39_3canr0_ok68.2
theorem slice39_3can_cover:Covers 8 6 9 10 1 (355/32) (361/32):=
  slice39_3canr0_cover
def slice39_4canr0:Plan:=⟨(361/32),(735/64),2,10,8,6,9,10,1,99138169,12042229,924519388,1000000000,3524124991488,(1043617059551/139597753217974272),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_4canr0_ok68 : Valid slice39_4canr0 ∧ Priced slice39_4canr0 :=
  tested68_sound slice39_4canr0 (by decide +kernel) (fastPoints68 slice39_4canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_4canr0_cover:Covers 8 6 9 10 1 (361/32) (735/64):=
  cover_leaf slice39_4canr0 slice39_4canr0_ok68.1 slice39_4canr0_ok68.2
theorem slice39_4can_cover:Covers 8 6 9 10 1 (361/32) (735/64):=
  slice39_4canr0_cover
def slice39_5canr0:Plan:=⟨(735/64),(187/16),2,10,8,6,9,10,1,98712185,12255221,921024038,1000000000,3524124991488,(1041674998495/139069973040463872),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_5canr0_ok68 : Valid slice39_5canr0 ∧ Priced slice39_5canr0 :=
  tested68_sound slice39_5canr0 (by decide +kernel) (fastPoints68 slice39_5canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_5canr0_cover:Covers 8 6 9 10 1 (735/64) (187/16):=
  cover_leaf slice39_5canr0 slice39_5canr0_ok68.1 slice39_5canr0_ok68.2
theorem slice39_5can_cover:Covers 8 6 9 10 1 (735/64) (187/16):=
  slice39_5canr0_cover
def slice39_6canr0:Plan:=⟨(187/16),(381/32),2,10,8,6,9,10,1,98253433,12484597,917555018,1000000000,3524124991488,(2074637892373/277092337119657984),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_6canr0_ok68 : Valid slice39_6canr0 ∧ Priced slice39_6canr0 :=
  tested68_sound slice39_6canr0 (by decide +kernel) (fastPoints68 slice39_6canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_6canr0_cover:Covers 8 6 9 10 1 (187/16) (381/32):=
  cover_leaf slice39_6canr0 slice39_6canr0_ok68.1 slice39_6canr0_ok68.2
theorem slice39_6can_cover:Covers 8 6 9 10 1 (187/16) (381/32):=
  slice39_6canr0_cover
def slice39_7canr0:Plan:=⟨(381/32),(97/8),2,10,8,6,9,10,1,97794683,12713972,914112031,1000000000,3524124991488,(8282190021367/1104210359444570112),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_7canr0_ok68 : Valid slice39_7canr0 ∧ Priced slice39_7canr0 :=
  tested68_sound slice39_7canr0 (by decide +kernel) (fastPoints68 slice39_7canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_7canr0_cover:Covers 8 6 9 10 1 (381/32) (97/8):=
  cover_leaf slice39_7canr0 slice39_7canr0_ok68.1 slice39_7canr0_ok68.2
theorem slice39_7can_cover:Covers 8 6 9 10 1 (381/32) (97/8):=
  slice39_7canr0_cover
def slice39_8canr0:Plan:=⟨(97/8),(395/32),2,10,8,6,9,10,1,97335931,12943348,910694787,1000000000,3524124991488,(229111056113/30557846303145984),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_8canr0_ok68 : Valid slice39_8canr0 ∧ Priced slice39_8canr0 :=
  tested68_sound slice39_8canr0 (by decide +kernel) (fastPoints68 slice39_8canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_8canr0_cover:Covers 8 6 9 10 1 (97/8) (395/32):=
  cover_leaf slice39_8canr0 slice39_8canr0_ok68.1 slice39_8canr0_ok68.2
theorem slice39_8can_cover:Covers 8 6 9 10 1 (97/8) (395/32):=
  slice39_8canr0_cover
def slice39_9canr0:Plan:=⟨(395/32),(201/16),2,10,8,6,9,10,1,96877179,13172724,907302997,1000000000,3524124991488,(685998429395/91332110148698112),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_9canr0_ok68 : Valid slice39_9canr0 ∧ Priced slice39_9canr0 :=
  tested68_sound slice39_9canr0 (by decide +kernel) (fastPoints68 slice39_9canr0 ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_9canr0_cover:Covers 8 6 9 10 1 (395/32) (201/16):=
  cover_leaf slice39_9canr0 slice39_9canr0_ok68.1 slice39_9canr0_ok68.2
theorem slice39_9can_cover:Covers 8 6 9 10 1 (395/32) (201/16):=
  slice39_9canr0_cover
def slice39_10canr0:Plan:=⟨(201/16),(819/64),1,8,8,6,9,10,1,77735629,13418484,1043301423,1000000000,2292999998848,(2047672891945/630132959764021248),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem slice39_10canr0_ok68 : Valid slice39_10canr0 ∧ Priced slice39_10canr0 :=
  tested68_sound slice39_10canr0 (by decide +kernel) (fastPoints68 slice39_10canr0 ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem slice39_10canr0_cover:Covers 8 6 9 10 1 (201/16) (819/64):=
  cover_leaf slice39_10canr0 slice39_10canr0_ok68.1 slice39_10canr0_ok68.2
theorem slice39_10can_cover:Covers 8 6 9 10 1 (201/16) (819/64):=
  slice39_10canr0_cover
def slice39_11canr0:Plan:=⟨(819/64),(74448821/4194300),0,6,8,6,9,10,1,70902719,18612206,935166453,1000000000,1765874998656,(90374684233/41838638874492928),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem slice39_11canr0_ok68 : Valid slice39_11canr0 ∧ Priced slice39_11canr0 :=
  tested68_sound slice39_11canr0 (by decide +kernel) (fastPoints68 slice39_11canr0 ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem slice39_11canr0_cover:Covers 8 6 9 10 1 (819/64) (74448821/4194300):=
  cover_leaf slice39_11canr0 slice39_11canr0_ok68.1 slice39_11canr0_ok68.2
theorem slice39_11can_cover:Covers 8 6 9 10 1 (819/64) (74448821/4194300):=
  slice39_11canr0_cover
theorem coverX39_cover:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join slice39_0can_cover (join slice39_1can_cover slice39_2can_cover)) (join slice39_3can_cover (join slice39_4can_cover slice39_5can_cover))) (join (join slice39_6can_cover (join slice39_7can_cover slice39_8can_cover)) (join slice39_9can_cover (join slice39_10can_cover slice39_11can_cover))))
