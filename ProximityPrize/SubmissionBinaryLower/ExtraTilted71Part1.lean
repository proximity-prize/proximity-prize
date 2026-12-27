import ProximityPrize.SubmissionBinaryLower.TiltedCommon69
set_option Elab.async false
set_option linter.all false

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
def slice38_0can:Plan:=⟨(10485748/1048575),(5231/512),2,6,8,4,7,10,0,78162231,10713078,1141034652,1000000000,2253000000000,(2439531065911/689161853523197952),⟨60763889,8680556,8680556,0,342287699,0,342287699,0⟩⟩
private theorem slice38_0can_ok68 : Valid slice38_0can ∧ Priced slice38_0can :=
  tested68_sound slice38_0can (by decide +kernel) (fastPoints68 slice38_0can ⟨0,0,0,342287699,342287699⟩ ⟨8680556,0,0,342287699,342287699⟩ (by decide +kernel))
theorem slice38_0can_cover:Covers 8 4 7 10 0 (10485748/1048575) (5231/512):=
  cover_leaf slice38_0can slice38_0can_ok68.1 slice38_0can_ok68.2
def slice38_1can:Plan:=⟨(5231/512),(333/32),2,10,8,4,7,10,0,101399159,10911734,938770181,1000000000,3523857142272,(33091167475/4429673465905152),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_1can_ok68 : Valid slice38_1can ∧ Priced slice38_1can :=
  tested68_sound slice38_1can (by decide +kernel) (fastPoints68 slice38_1can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_1can_cover:Covers 8 4 7 10 0 (5231/512) (333/32):=
  cover_leaf slice38_1can slice38_1can_ok68.1 slice38_1can_ok68.2
def slice38_2can:Plan:=⟨(333/32),(5425/512),2,10,8,4,7,10,0,101001847,11110390,935166453,1000000000,3523857142272,(33032092147/4412668943794176),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_2can_ok68 : Valid slice38_2can ∧ Priced slice38_2can :=
  tested68_sound slice38_2can (by decide +kernel) (fastPoints68 slice38_2can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_2can_cover:Covers 8 4 7 10 0 (333/32) (5425/512):=
  cover_leaf slice38_2can slice38_2can_ok68.1 slice38_2can_ok68.2
def slice38_3can:Plan:=⟨(5425/512),(345/32),2,10,8,4,7,10,0,100612727,11304950,931590288,1000000000,3523857142272,(1052782360747/140665423367503872),⟨297743056,42534723,42534723,0,2553105,620040,2553105,62004⟩⟩
private theorem slice38_3can_ok68 : Valid slice38_3can ∧ Priced slice38_3can :=
  tested68_sound slice38_3can (by decide +kernel) (fastPoints68 slice38_3can ⟨0,0,620040,2553105,2553105⟩ ⟨42534723,0,620040,2553105,2553105⟩ (by decide +kernel))
theorem slice38_3can_cover:Covers 8 4 7 10 0 (5425/512) (345/32):=
  cover_leaf slice38_3can slice38_3can_ok68.1 slice38_3can_ok68.2
def slice38_4can:Plan:=⟨(345/32),(5615/512),2,10,8,4,7,10,0,100223607,11499510,931590288,1000000000,3520682537536,(350323669049/46888474455834624),⟨280864198,40123457,40123457,0,1,2342373,0,234238⟩⟩
private theorem slice38_4can_ok68 : Valid slice38_4can ∧ Priced slice38_4can :=
  tested68_sound slice38_4can (by decide +kernel) (fastPoints68 slice38_4can ⟨0,0,2342373,0,0⟩ ⟨40123457,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_4can_cover:Covers 8 4 7 10 0 (345/32) (5615/512):=
  cover_leaf slice38_4can slice38_4can_ok68.1 slice38_4can_ok68.2
def slice38_5can:Plan:=⟨(5615/512),(357/32),2,10,8,4,7,10,0,99826297,11698165,928041370,1000000000,3520682537280,(1049121529097/140129554692833280),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_5can_ok68 : Valid slice38_5can ∧ Priced slice38_5can :=
  tested68_sound slice38_5can (by decide +kernel) (fastPoints68 slice38_5can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_5can_cover:Covers 8 4 7 10 0 (5615/512) (357/32):=
  cover_leaf slice38_5can slice38_5can_ok68.1 slice38_5can_ok68.2
def slice38_6can:Plan:=⟨(357/32),(5815/512),2,10,8,4,7,10,0,99404409,11909109,924519388,1000000000,3520682537280,(348276949237/46532584405991424),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_6can_ok68 : Valid slice38_6can ∧ Priced slice38_6can :=
  tested68_sound slice38_6can (by decide +kernel) (fastPoints68 slice38_6can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_6can_cover:Covers 8 4 7 10 0 (357/32) (5815/512):=
  cover_leaf slice38_6can slice38_6can_ok68.1 slice38_6can_ok68.2
def slice38_7can:Plan:=⟨(5815/512),(5923/512),2,10,8,4,7,10,0,98962041,12130293,921024038,1000000000,3520682537280,(347604697333/46356657680154624),⟨0,0,0,0,0,2342373,0,234238⟩⟩
private theorem slice38_7can_ok68 : Valid slice38_7can ∧ Priced slice38_7can :=
  tested68_sound slice38_7can (by decide +kernel) (fastPoints68 slice38_7can ⟨0,0,2342373,0,0⟩ ⟨0,0,2342373,0,0⟩ (by decide +kernel))
theorem slice38_7can_cover:Covers 8 4 7 10 0 (5815/512) (5923/512):=
  cover_leaf slice38_7can slice38_7can_ok68.1 slice38_7can_ok68.2
def slice38_8can:Plan:=⟨(5923/512),(1979/100),0,6,8,4,7,10,0,70902719,20751300,881051893,1000000000,1701857140672,(271124052699/118252783328559104),⟨0,0,0,0,0,148189485,0,14818949⟩⟩
private theorem slice38_8can_ok68 : Valid slice38_8can ∧ Priced slice38_8can :=
  tested68_sound slice38_8can (by decide +kernel) (fastPoints68 slice38_8can ⟨0,0,148189485,0,0⟩ ⟨0,0,148189485,0,0⟩ (by decide +kernel))
theorem slice38_8can_cover:Covers 8 4 7 10 0 (5923/512) (1979/100):=
  cover_leaf slice38_8can slice38_8can_ok68.1 slice38_8can_ok68.2
theorem coverX38_cover:Covers 8 4 7 10 0 (10485748/1048575) (1979/100):= (join (join (join slice38_0can_cover slice38_1can_cover) (join slice38_2can_cover slice38_3can_cover)) (join (join slice38_4can_cover slice38_5can_cover) (join slice38_6can_cover (join slice38_7can_cover slice38_8can_cover))))
def slice39_0can:Plan:=⟨(527/50),(1373/128),2,10,8,6,9,10,1,100727415,11247606,935166453,1000000000,3524124993472,(32991287539/4412668943794176),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_0can_ok68 : Valid slice39_0can ∧ Priced slice39_0can :=
  tested68_sound slice39_0can (by decide +kernel) (fastPoints68 slice39_0can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_0can_cover:Covers 8 6 9 10 1 (527/50) (1373/128):=
  cover_leaf slice39_0can slice39_0can_ok68.1 slice39_0can_ok68.2
def slice39_1can:Plan:=⟨(1373/128),(2793/256),2,10,8,6,9,10,1,100342391,11440118,931590288,1000000000,3524124993472,(1051523946667/140665423367503872),⟨299370660,42534723,43077257,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_1can_ok68 : Valid slice39_1can ∧ Priced slice39_1can :=
  tested68_sound slice39_1can (by decide +kernel) (fastPoints68 slice39_1can ⟨0,0,3095640,0,2553100⟩ ⟨43077257,0,3095640,0,3095634⟩ (by decide +kernel))
theorem slice39_1can_cover:Covers 8 6 9 10 1 (1373/128) (2793/256):=
  cover_leaf slice39_1can slice39_1can_ok68.1 slice39_1can_ok68.2
def slice39_2can:Plan:=⟨(2793/256),(355/32),2,10,8,6,9,10,1,99957369,11632629,928041370,1000000000,3521694439680,(349910556419/46709851564277760),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_2can_ok68 : Valid slice39_2can ∧ Priced slice39_2can :=
  tested68_sound slice39_2can (by decide +kernel) (fastPoints68 slice39_2can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_2can_cover:Covers 8 6 9 10 1 (2793/256) (355/32):=
  cover_leaf slice39_2can slice39_2can_ok68.1 slice39_2can_ok68.2
def slice39_3can:Plan:=⟨(355/32),(5779/512),2,10,8,6,9,10,1,99551865,11835381,924519388,1000000000,3521694439680,(26807771785/3579429569691648),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_3can_ok68 : Valid slice39_3can ∧ Priced slice39_3can :=
  tested68_sound slice39_3can (by decide +kernel) (fastPoints68 slice39_3can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_3can_cover:Covers 8 6 9 10 1 (355/32) (5779/512):=
  cover_leaf slice39_3can slice39_3can_ok68.1 slice39_3can_ok68.2
def slice39_4can:Plan:=⟨(5779/512),(1471/128),2,10,8,6,9,10,1,99121785,12050421,924519388,1000000000,3521694439680,(115949151655/15510861468663808),⟨6148727,0,2049576,0,2049576,2049576,0,204958⟩⟩
private theorem slice39_4can_ok68 : Valid slice39_4can ∧ Priced slice39_4can :=
  tested68_sound slice39_4can (by decide +kernel) (fastPoints68 slice39_4can ⟨0,0,2049576,0,0⟩ ⟨2049576,0,2049576,0,2049572⟩ (by decide +kernel))
theorem slice39_4can_cover:Covers 8 6 9 10 1 (5779/512) (1471/128):=
  cover_leaf slice39_4can slice39_4can_ok68.1 slice39_4can_ok68.2
def slice39_5can:Plan:=⟨(1471/128),(5993/512),2,10,8,6,9,10,1,98675321,12273653,921024038,1000000000,3524124991488,(1041506935519/139069973040463872),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_5can_ok68 : Valid slice39_5can ∧ Priced slice39_5can :=
  tested68_sound slice39_5can (by decide +kernel) (fastPoints68 slice39_5can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_5can_cover:Covers 8 6 9 10 1 (1471/128) (5993/512):=
  cover_leaf slice39_5can slice39_5can_ok68.1 slice39_5can_ok68.2
def slice39_6can:Plan:=⟨(5993/512),(3053/256),2,10,8,6,9,10,1,98212473,12505077,917555018,1000000000,3524124991488,(2074272677653/277092337119657984),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_6can_ok68 : Valid slice39_6can ∧ Priced slice39_6can :=
  tested68_sound slice39_6can (by decide +kernel) (fastPoints68 slice39_6can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_6can_cover:Covers 8 6 9 10 1 (5993/512) (3053/256):=
  cover_leaf slice39_6can slice39_6can_ok68.1 slice39_6can_ok68.2
def slice39_7can:Plan:=⟨(3053/256),(6221/512),2,10,8,6,9,10,1,97741435,12740596,914112031,1000000000,3524124991488,(1182898700689/157744337063510016),⟨1627605,0,542535,0,3095640,3095640,0,54254⟩⟩
private theorem slice39_7can_ok68 : Valid slice39_7can ∧ Priced slice39_7can :=
  tested68_sound slice39_7can (by decide +kernel) (fastPoints68 slice39_7can ⟨0,0,3095640,0,2553100⟩ ⟨542535,0,3095640,0,3095635⟩ (by decide +kernel))
theorem slice39_7can_cover:Covers 8 6 9 10 1 (3053/256) (6221/512):=
  cover_leaf slice39_7can slice39_7can_ok68.1 slice39_7can_ok68.2
def slice39_8can:Plan:=⟨(6221/512),(3169/256),2,10,8,6,9,10,1,97262203,12980212,910694787,1000000000,3524124991488,(229039552241/30557846303145984),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_8can_ok68 : Valid slice39_8can ∧ Priced slice39_8can :=
  tested68_sound slice39_8can (by decide +kernel) (fastPoints68 slice39_8can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_8can_cover:Covers 8 6 9 10 1 (6221/512) (3169/256):=
  cover_leaf slice39_8can slice39_8can_ok68.1 slice39_8can_ok68.2
def slice39_9can:Plan:=⟨(3169/256),(6455/512),2,10,8,6,9,10,1,96782971,13219828,907302997,1000000000,3524124991488,(228574777073/30444036716232704),⟨0,0,0,0,2553105,3095640,0,54254⟩⟩
private theorem slice39_9can_ok68 : Valid slice39_9can ∧ Priced slice39_9can :=
  tested68_sound slice39_9can (by decide +kernel) (fastPoints68 slice39_9can ⟨0,0,3095640,0,2553100⟩ ⟨0,0,3095640,0,2553100⟩ (by decide +kernel))
theorem slice39_9can_cover:Covers 8 6 9 10 1 (3169/256) (6455/512):=
  cover_leaf slice39_9can slice39_9can_ok68.1 slice39_9can_ok68.2
def slice39_10can:Plan:=⟨(6455/512),(823/64),1,8,8,6,9,10,1,77670093,13484020,1038852373,1000000000,2292999998848,(2046938167849/627445823541608448),⟨0,0,0,0,0,65104167,0,6510417⟩⟩
private theorem slice39_10can_ok68 : Valid slice39_10can ∧ Priced slice39_10can :=
  tested68_sound slice39_10can (by decide +kernel) (fastPoints68 slice39_10can ⟨0,0,65104167,0,0⟩ ⟨0,0,65104167,0,0⟩ (by decide +kernel))
theorem slice39_10can_cover:Covers 8 6 9 10 1 (6455/512) (823/64):=
  cover_leaf slice39_10can slice39_10can_ok68.1 slice39_10can_ok68.2
def slice39_11can:Plan:=⟨(823/64),(74448821/4194300),0,6,8,6,9,10,1,70902719,18612206,935166453,1000000000,1765874998656,(90374684233/41838638874492928),⟨0,0,0,0,0,129665799,0,12966580⟩⟩
private theorem slice39_11can_ok68 : Valid slice39_11can ∧ Priced slice39_11can :=
  tested68_sound slice39_11can (by decide +kernel) (fastPoints68 slice39_11can ⟨0,0,129665799,0,0⟩ ⟨0,0,129665799,0,0⟩ (by decide +kernel))
theorem slice39_11can_cover:Covers 8 6 9 10 1 (823/64) (74448821/4194300):=
  cover_leaf slice39_11can slice39_11can_ok68.1 slice39_11can_ok68.2
theorem coverX39_cover:Covers 8 6 9 10 1 (527/50) (74448821/4194300):= (join (join (join slice39_0can_cover (join slice39_1can_cover slice39_2can_cover)) (join slice39_3can_cover (join slice39_4can_cover slice39_5can_cover))) (join (join slice39_6can_cover (join slice39_7can_cover slice39_8can_cover)) (join slice39_9can_cover (join slice39_10can_cover slice39_11can_cover))))
