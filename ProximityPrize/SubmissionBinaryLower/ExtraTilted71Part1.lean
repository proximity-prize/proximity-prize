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
def slice38_0can:Plan:=⟨(10485748/1048575),(327/32),2,6,8,4,7,10,0,78163415,10715126,1141247648,1000000000,2253000000000,(2439544339735/689290498799566848),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem slice38_0can_ok68 : Valid slice38_0can ∧ Priced slice38_0can :=
  tested68_sound slice38_0can (by decide +kernel) (fastPoints68 slice38_0can ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem slice38_0can_cover:Covers 8 4 7 10 0 (10485748/1048575) (327/32):=
  cover_leaf slice38_0can slice38_0can_ok68.1 slice38_0can_ok68.2
def slice38_1can:Plan:=⟨(327/32),(333/32),2,10,8,4,7,10,0,101405719,10911734,938945420,1000000000,3523857142272,(6618428573/886100069449728),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_1can_ok68 : Valid slice38_1can ∧ Priced slice38_1can :=
  tested68_sound slice38_1can (by decide +kernel) (fastPoints68 slice38_1can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_1can_cover:Covers 8 4 7 10 0 (327/32) (333/32):=
  cover_leaf slice38_1can slice38_1can_ok68.1 slice38_1can_ok68.2
def slice38_2can:Plan:=⟨(333/32),(339/32),2,10,8,4,7,10,0,101012503,11108342,935341020,1000000000,3523857142272,(33033676561/4413492654243840),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_2can_ok68 : Valid slice38_2can ∧ Priced slice38_2can :=
  tested68_sound slice38_2can (by decide +kernel) (fastPoints68 slice38_2can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_2can_cover:Covers 8 4 7 10 0 (333/32) (339/32):=
  cover_leaf slice38_2can slice38_2can_ok68.1 slice38_2can_ok68.2
def slice38_3can:Plan:=⟨(339/32),(345/32),2,10,8,4,7,10,0,100619287,11304950,931764188,1000000000,3520682537536,(1052812897547/140691681388265472),⟨280864198,40123457,40123457,0,1,2342373,0,234238⟩⟩
private theorem slice38_3can_ok68 : Valid slice38_3can ∧ Priced slice38_3can :=
  tested68_sound slice38_3can (by decide +kernel) (fastPoints68 slice38_3can ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_3can_cover:Covers 8 4 7 10 0 (339/32) (345/32):=
  cover_leaf slice38_3can slice38_3can_ok68.1 slice38_3can_ok68.2
def slice38_4can:Plan:=⟨(345/32),(351/32),2,10,8,4,7,10,0,100226071,11501558,931764188,1000000000,3520682537536,(1050982477067/140691681388265472),⟨280864198,40123457,40123457,0,0,2342373,0,234238⟩⟩
private theorem slice38_4can_ok68 : Valid slice38_4can ∧ Priced slice38_4can :=
  tested68_sound slice38_4can (by decide +kernel) (fastPoints68 slice38_4can ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_4can_cover:Covers 8 4 7 10 0 (345/32) (351/32):=
  cover_leaf slice38_4can slice38_4can_ok68.1 slice38_4can_ok68.2
def slice38_5can:Plan:=⟨(351/32),(357/32),2,10,8,4,7,10,0,99832857,11698165,928214607,1000000000,3520682537280,(349717355299/46718570867982336),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_5can_ok68 : Valid slice38_5can ∧ Priced slice38_5can :=
  tested68_sound slice38_5can (by decide +kernel) (fastPoints68 slice38_5can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_5can_cover:Covers 8 4 7 10 0 (351/32) (357/32):=
  cover_leaf slice38_5can slice38_5can_ok68.1 slice38_5can_ok68.2
def slice38_6can:Plan:=⟨(357/32),(727/64),2,10,8,4,7,10,0,99406873,11911157,924691968,1000000000,3520682537280,(1044842081087/139623811925409792),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_6can_ok68 : Valid slice38_6can ∧ Priced slice38_6can :=
  tested68_sound slice38_6can (by decide +kernel) (fastPoints68 slice38_6can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_6can_cover:Covers 8 4 7 10 0 (357/32) (727/64):=
  cover_leaf slice38_6can slice38_6can_ok68.1 slice38_6can_ok68.2
def slice38_7can:Plan:=⟨(727/64),(185/16),2,10,8,4,7,10,0,98980889,12124149,921195965,1000000000,3520682537280,(1042900020031/139095933148200960),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_7can_ok68 : Valid slice38_7can ∧ Priced slice38_7can :=
  tested68_sound slice38_7can (by decide +kernel) (fastPoints68 slice38_7can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_7can_cover:Covers 8 4 7 10 0 (727/64) (185/16):=
  cover_leaf slice38_7can slice38_7can_ok68.1 slice38_7can_ok68.2
def slice38_8can:Plan:=⟨(185/16),(1979/100),0,6,8,4,7,10,0,70906559,20751300,881216359,1000000000,1701857140672,(271131856859/118274857581412352),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem slice38_8can_ok68 : Valid slice38_8can ∧ Priced slice38_8can :=
  tested68_sound slice38_8can (by decide +kernel) (fastPoints68 slice38_8can ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem slice38_8can_cover:Covers 8 4 7 10 0 (185/16) (1979/100):=
  cover_leaf slice38_8can slice38_8can_ok68.1 slice38_8can_ok68.2
theorem coverX38_cover:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join slice38_0can_cover slice38_1can_cover) (join slice38_2can_cover slice38_3can_cover)) (join (join slice38_4can_cover slice38_5can_cover) (join slice38_6can_cover (join slice38_7can_cover slice38_8can_cover))))
def slice39_0can:Plan:=⟨(527/50),(343/32),2,10,8,6,9,10,1,100750359,11239414,935341020,1000000000,3524124993472,(6598939805/882698530848768),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_0can_ok68 : Valid slice39_0can ∧ Priced slice39_0can :=
  tested68_sound slice39_0can (by decide +kernel) (fastPoints68 slice39_0can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_0can_cover:Covers 8 6 9 10 1 (527/50) (343/32):=
  cover_leaf slice39_0can slice39_0can_ok68.1 slice39_0can_ok68.2
def slice39_1can:Plan:=⟨(343/32),(349/32),2,10,8,6,9,10,1,100357143,11436022,931764188,1000000000,3524124993472,(350530872409/46897227129421824),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_1can_ok68 : Valid slice39_1can ∧ Priced slice39_1can :=
  tested68_sound slice39_1can (by decide +kernel) (fastPoints68 slice39_1can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_1can_cover:Covers 8 6 9 10 1 (343/32) (349/32):=
  cover_leaf slice39_1can slice39_1can_ok68.1 slice39_1can_ok68.2
def slice39_2can:Plan:=⟨(349/32),(355/32),2,10,8,6,9,10,1,99963929,11632629,928214607,1000000000,3521694439680,(1049762206057/140155712603947008),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_2can_ok68 : Valid slice39_2can ∧ Priced slice39_2can :=
  tested68_sound slice39_2can (by decide +kernel) (fastPoints68 slice39_2can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_2can_cover:Covers 8 6 9 10 1 (349/32) (355/32):=
  cover_leaf slice39_2can slice39_2can_ok68.1 slice39_2can_ok68.2
def slice39_3can:Plan:=⟨(355/32),(361/32),2,10,8,6,9,10,1,99570713,11829237,924691968,1000000000,3524124991488,(1045589027647/139623811925409792),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_3can_ok68 : Valid slice39_3can ∧ Priced slice39_3can :=
  tested68_sound slice39_3can (by decide +kernel) (fastPoints68 slice39_3can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_3can_cover:Covers 8 6 9 10 1 (355/32) (361/32):=
  cover_leaf slice39_3can slice39_3can_ok68.1 slice39_3can_ok68.2
def slice39_4can:Plan:=⟨(361/32),(735/64),2,10,8,6,9,10,1,99144729,12042229,924691968,1000000000,3524124991488,(347882322197/46541270641803264),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_4can_ok68 : Valid slice39_4can ∧ Priced slice39_4can :=
  tested68_sound slice39_4can (by decide +kernel) (fastPoints68 slice39_4can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_4can_cover:Covers 8 6 9 10 1 (361/32) (735/64):=
  cover_leaf slice39_4can slice39_4can_ok68.1 slice39_4can_ok68.2
def slice39_5can:Plan:=⟨(735/64),(187/16),2,10,8,6,9,10,1,98718745,12255221,921195965,1000000000,3524124991488,(208340981107/27819186629640192),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_5can_ok68 : Valid slice39_5can ∧ Priced slice39_5can :=
  tested68_sound slice39_5can (by decide +kernel) (fastPoints68 slice39_5can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_5can_cover:Covers 8 6 9 10 1 (735/64) (187/16):=
  cover_leaf slice39_5can slice39_5can_ok68.1 slice39_5can_ok68.2
def slice39_6can:Plan:=⟨(187/16),(381/32),2,10,8,6,9,10,1,98259993,12484597,917726297,1000000000,3524124991488,(2074696383793/277144061645684736),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_6can_ok68 : Valid slice39_6can ∧ Priced slice39_6can :=
  tested68_sound slice39_6can (by decide +kernel) (fastPoints68 slice39_6can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_6can_cover:Covers 8 6 9 10 1 (187/16) (381/32):=
  cover_leaf slice39_6can slice39_6can_ok68.1 slice39_6can_ok68.2
def slice39_7can:Plan:=⟨(381/32),(97/8),2,10,8,6,9,10,1,97801243,12713972,914282668,1000000000,3524124991488,(8282423987047/1104416482038644736),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_7can_ok68 : Valid slice39_7can ∧ Priced slice39_7can :=
  tested68_sound slice39_7can (by decide +kernel) (fastPoints68 slice39_7can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_7can_cover:Covers 8 6 9 10 1 (381/32) (97/8):=
  cover_leaf slice39_7can slice39_7can_ok68.1 slice39_7can_ok68.2
def slice39_8can:Plan:=⟨(97/8),(395/32),2,10,8,6,9,10,1,97342491,12943348,910864786,1000000000,3524124991488,(687352254659/91690651569094656),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_8can_ok68 : Valid slice39_8can ∧ Priced slice39_8can :=
  tested68_sound slice39_8can (by decide +kernel) (fastPoints68 slice39_8can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_8can_cover:Covers 8 6 9 10 1 (97/8) (395/32):=
  cover_leaf slice39_8can slice39_8can_ok68.1 slice39_8can_ok68.2
def slice39_9can:Plan:=⟨(395/32),(201/16),2,10,8,6,9,10,1,96883739,13172724,907472363,1000000000,3524124991488,(98002502245/13049879869784064),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_9can_ok68 : Valid slice39_9can ∧ Priced slice39_9can :=
  tested68_sound slice39_9can (by decide +kernel) (fastPoints68 slice39_9can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_9can_cover:Covers 8 6 9 10 1 (395/32) (201/16):=
  cover_leaf slice39_9can slice39_9can_ok68.1 slice39_9can_ok68.2
def slice39_10can:Plan:=⟨(201/16),(819/64),1,8,8,6,9,10,1,77740509,13418484,1043496176,1000000000,2292999998848,(2047727601625/630250586637336576),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem slice39_10can_ok68 : Valid slice39_10can ∧ Priced slice39_10can :=
  tested68_sound slice39_10can (by decide +kernel) (fastPoints68 slice39_10can ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem slice39_10can_cover:Covers 8 6 9 10 1 (201/16) (819/64):=
  cover_leaf slice39_10can slice39_10can_ok68.1 slice39_10can_ok68.2
def slice39_11can:Plan:=⟨(819/64),(74448821/4194300),0,6,8,6,9,10,1,70906559,18612206,935341020,1000000000,1765874998656,(271131856859/125539346609602560),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem slice39_11can_ok68 : Valid slice39_11can ∧ Priced slice39_11can :=
  tested68_sound slice39_11can (by decide +kernel) (fastPoints68 slice39_11can ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem slice39_11can_cover:Covers 8 6 9 10 1 (819/64) (74448821/4194300):=
  cover_leaf slice39_11can slice39_11can_ok68.1 slice39_11can_ok68.2
theorem coverX39_cover:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join slice39_0can_cover (join slice39_1can_cover slice39_2can_cover)) (join slice39_3can_cover (join slice39_4can_cover slice39_5can_cover))) (join (join slice39_6can_cover (join slice39_7can_cover slice39_8can_cover)) (join slice39_9can_cover (join slice39_10can_cover slice39_11can_cover))))
