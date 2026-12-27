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
def slice5_0canr0:Plan:=⟨(10485748/1048575),(5420083663/536870400),2,10,8,4,9,10,0,102050425,10586101,942401790,1000000000,3524571428608,(2838665640959/379461081350799360),⟨300843254,42534722,43154762,0,435435482,435435482,0,62004⟩⟩
private theorem slice5_0canr0_ok68 : Valid slice5_0canr0 ∧ Priced slice5_0canr0 :=
  tested68_sound slice5_0canr0 (by decide +kernel) (fastPoints68 slice5_0canr0 ⟨0,0,435435482,0,434815442⟩ ⟨43154762,0,435435482,0,435435482⟩ (by decide +kernel))
theorem slice5_0canr0_cover:Covers 8 4 9 10 0 (10485748/1048575) (5420083663/536870400):=
  cover_leaf slice5_0canr0 slice5_0canr0_ok68.1 slice5_0canr0_ok68.2
def slice5_0canr1:Plan:=⟨(5420083663/536870400),(2609/256),2,10,8,4,9,10,0,101849719,10686454,942401790,1000000000,3524571430400,(709016649653/94865270337699840),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_0canr1_ok68 : Valid slice5_0canr1 ∧ Priced slice5_0canr1 :=
  tested68_sound slice5_0canr1 (by decide +kernel) (fastPoints68 slice5_0canr1 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_0canr1_cover:Covers 8 4 9 10 0 (5420083663/536870400) (2609/256):=
  cover_leaf slice5_0canr1 slice5_0canr1_ok68.1 slice5_0canr1_ok68.2
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (2609/256):=
  (join slice5_0canr0_cover slice5_0canr1_cover)
def slice5_1canr0:Plan:=⟨(2609/256),(10535/1024),2,10,8,4,9,10,0,101646967,10787830,938770181,1000000000,3524571430400,(561491753/75079211286528),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1canr0_ok68 : Valid slice5_1canr0 ∧ Priced slice5_1canr0 :=
  tested68_sound slice5_1canr0 (by decide +kernel) (fastPoints68 slice5_1canr0 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1canr0_cover:Covers 8 4 9 10 0 (2609/256) (10535/1024):=
  cover_leaf slice5_1canr0 slice5_1canr0_ok68.1 slice5_1canr0_ok68.2
def slice5_1canr1:Plan:=⟨(10535/1024),(5317/512),2,10,8,4,9,10,0,101444215,10889206,938770181,1000000000,3524571430400,(33097866739/4429673465905152),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_1canr1_ok68 : Valid slice5_1canr1 ∧ Priced slice5_1canr1 :=
  tested68_sound slice5_1canr1 (by decide +kernel) (fastPoints68 slice5_1canr1 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_1canr1_cover:Covers 8 4 9 10 0 (10535/1024) (5317/512):=
  cover_leaf slice5_1canr1 slice5_1canr1_ok68.1 slice5_1canr1_ok68.2
theorem slice5_1can_cover:Covers 8 4 9 10 0 (2609/256) (5317/512):=
  (join slice5_1canr0_cover slice5_1canr1_cover)
def slice5_2canr0:Plan:=⟨(5317/512),(10733/1024),2,10,8,4,9,10,0,101241463,10990582,938770181,1000000000,3524571430400,(33067720051/4429673465905152),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2canr0_ok68 : Valid slice5_2canr0 ∧ Priced slice5_2canr0 :=
  tested68_sound slice5_2canr0 (by decide +kernel) (fastPoints68 slice5_2canr0 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2canr0_cover:Covers 8 4 9 10 0 (5317/512) (10733/1024):=
  cover_leaf slice5_2canr0 slice5_2canr0_ok68.1 slice5_2canr0_ok68.2
def slice5_2canr1:Plan:=⟨(10733/1024),(677/64),2,10,8,4,9,10,0,101038711,11091958,935166453,1000000000,3524571430400,(33037573363/4412668943794176),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_2canr1_ok68 : Valid slice5_2canr1 ∧ Priced slice5_2canr1 :=
  tested68_sound slice5_2canr1 (by decide +kernel) (fastPoints68 slice5_2canr1 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_2canr1_cover:Covers 8 4 9 10 0 (10733/1024) (677/64):=
  cover_leaf slice5_2canr1 slice5_2canr1_ok68.1 slice5_2canr1_ok68.2
theorem slice5_2can_cover:Covers 8 4 9 10 0 (5317/512) (677/64):=
  (join slice5_2canr0_cover slice5_2canr1_cover)
def slice5_3canr0:Plan:=⟨(677/64),(107/10),2,10,8,4,9,10,0,100783121,11219753,935166453,1000000000,3524571430400,(263996562599/35301351550353408),⟨300843254,42534722,43154762,0,2553105,3173144,0,62004⟩⟩
private theorem slice5_3canr0_ok68 : Valid slice5_3canr0 ∧ Priced slice5_3canr0 :=
  tested68_sound slice5_3canr0 (by decide +kernel) (fastPoints68 slice5_3canr0 ⟨0,0,3173144,0,2553104⟩ ⟨43154762,0,2553105,0,2553105⟩ (by decide +kernel))
theorem slice5_3canr0_cover:Covers 8 4 9 10 0 (677/64) (107/10):=
  cover_leaf slice5_3canr0 slice5_3canr0_ok68.1 slice5_3canr0_ok68.2
theorem slice5_3can_cover:Covers 8 4 9 10 0 (677/64) (107/10):=
  slice5_3canr0_cover
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):= (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover))
def slice6_0canr0:Plan:=⟨(9437173/1048575),(4872727513/536870400),2,10,6,4,8,9,0,104188535,9517046,957213618,1000000000,3480769238208,(8641034935171/1156275333167579136),⟨120192308,0,30048077,0,0,453039653,0,3338675⟩⟩
private theorem slice6_0canr0_ok68 : Valid slice6_0canr0 ∧ Priced slice6_0canr0 :=
  tested68_sound slice6_0canr0 (by decide +kernel) (fastPoints68 slice6_0canr0 ⟨0,0,30048075,0,0⟩ ⟨30048075,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0canr0_cover:Covers 6 4 8 9 0 (9437173/1048575) (4872727513/536870400):=
  cover_leaf slice6_0canr0 slice6_0canr0_ok68.1 slice6_0canr0_ok68.2
def slice6_0canr1:Plan:=⟨(4872727513/536870400),(2343/256),2,10,6,4,8,9,0,104028789,9596919,957213618,1000000000,3521658249920,(8634566659885/1156275333167579136),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_0canr1_ok68 : Valid slice6_0canr1 ∧ Priced slice6_0canr1 :=
  tested68_sound slice6_0canr1 (by decide +kernel) (fastPoints68 slice6_0canr1 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_0canr1_cover:Covers 6 4 8 9 0 (4872727513/536870400) (2343/256):=
  cover_leaf slice6_0canr1 slice6_0canr1_ok68.1 slice6_0canr1_ok68.2
theorem slice6_0can_cover:Covers 6 4 8 9 0 (9437173/1048575) (2343/256):=
  (join slice6_0canr0_cover slice6_0canr1_cover)
def slice6_1canr0:Plan:=⟨(2343/256),(9453/1024),2,10,6,4,8,9,0,103862901,9679863,957213618,1000000000,3521658249920,(8627849688877/1156275333167579136),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1canr0_ok68 : Valid slice6_1canr0 ∧ Priced slice6_1canr0 :=
  tested68_sound slice6_1canr0 (by decide +kernel) (fastPoints68 slice6_1canr0 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1canr0_cover:Covers 6 4 8 9 0 (2343/256) (9453/1024):=
  cover_leaf slice6_1canr0 slice6_1canr0_ok68.1 slice6_1canr0_ok68.2
def slice6_1canr1:Plan:=⟨(9453/1024),(4767/512),2,10,6,4,8,9,0,103697013,9762807,953467182,1000000000,3521658249920,(477820841267/63986099445301248),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_1canr1_ok68 : Valid slice6_1canr1 ∧ Priced slice6_1canr1 :=
  tested68_sound slice6_1canr1 (by decide +kernel) (fastPoints68 slice6_1canr1 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_1canr1_cover:Covers 6 4 8 9 0 (9453/1024) (4767/512):=
  cover_leaf slice6_1canr1 slice6_1canr1_ok68.1 slice6_1canr1_ok68.2
theorem slice6_1can_cover:Covers 6 4 8 9 0 (2343/256) (4767/512):=
  (join slice6_1canr0_cover slice6_1canr1_cover)
def slice6_2canr0:Plan:=⟨(4767/512),(9619/1024),2,10,6,4,8,9,0,103522933,9849847,953467182,1000000000,3521658249920,(477436994867/63986099445301248),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2canr0_ok68 : Valid slice6_2canr0 ∧ Priced slice6_2canr0 :=
  tested68_sound slice6_2canr0 (by decide +kernel) (fastPoints68 slice6_2canr0 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2canr0_cover:Covers 6 4 8 9 0 (4767/512) (9619/1024):=
  cover_leaf slice6_2canr0 slice6_2canr0_ok68.1 slice6_2canr0_ok68.2
def slice6_2canr1:Plan:=⟨(9619/1024),(1213/128),2,10,6,4,8,9,0,103348853,9936887,953467182,1000000000,3521658249920,(477053148467/63986099445301248),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_2canr1_ok68 : Valid slice6_2canr1 ∧ Priced slice6_2canr1 :=
  tested68_sound slice6_2canr1 (by decide +kernel) (fastPoints68 slice6_2canr1 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_2canr1_cover:Covers 6 4 8 9 0 (9619/1024) (1213/128):=
  cover_leaf slice6_2canr1 slice6_2canr1_ok68.1 slice6_2canr1_ok68.2
theorem slice6_2can_cover:Covers 6 4 8 9 0 (4767/512) (1213/128):=
  (join slice6_2canr0_cover slice6_2canr1_cover)
def slice6_3canr0:Plan:=⟨(1213/128),(2377/250),2,10,6,4,8,9,0,103282923,9969852,949749958,1000000000,3521658249920,(476907772817/63736640765427712),⟨289945394,40123457,42393756,0,0,2270299,0,252255⟩⟩
private theorem slice6_3canr0_ok68 : Valid slice6_3canr0 ∧ Priced slice6_3canr0 :=
  tested68_sound slice6_3canr0 (by decide +kernel) (fastPoints68 slice6_3canr0 ⟨0,0,2270295,0,0⟩ ⟨42393752,0,0,0,0⟩ (by decide +kernel))
theorem slice6_3canr0_cover:Covers 6 4 8 9 0 (1213/128) (2377/250):=
  cover_leaf slice6_3canr0 slice6_3canr0_ok68.1 slice6_3canr0_ok68.2
theorem slice6_3can_cover:Covers 6 4 8 9 0 (1213/128) (2377/250):=
  slice6_3canr0_cover
theorem cover6:Covers 6 4 8 9 0 (9437173/1048575) (2377/250):= (join (join slice6_0can_cover slice6_1can_cover) (join slice6_2can_cover slice6_3can_cover))
def slice7_0canr0:Plan:=⟨(8388598/1048575),(4327468513/536870400),2,10,6,4,6,8,0,106318453,8452087,972498479,1000000000,3458333336896,(2192763819097/293684706753380352),⟨299479167,42534722,71469907,0,0,0,427460224,3616898⟩⟩
private theorem slice7_0canr0_ok68 : Valid slice7_0canr0 ∧ Priced slice7_0canr0 :=
  tested68_sound slice7_0canr0 (by decide +kernel) (fastPoints68 slice7_0canr0 ⟨0,0,0,28935184,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0canr0_cover:Covers 6 4 6 8 0 (8388598/1048575) (4327468513/536870400):=
  cover_leaf slice7_0canr0 slice7_0canr0_ok68.1 slice7_0canr0_ok68.2
def slice7_0canr1:Plan:=⟨(4327468513/536870400),(2079/256),2,10,6,4,6,8,0,106191475,8515576,972498479,1000000000,3458333338368,(8765700931573/1174738827013521408),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_0canr1_ok68 : Valid slice7_0canr1 ∧ Priced slice7_0canr1 :=
  tested68_sound slice7_0canr1 (by decide +kernel) (fastPoints68 slice7_0canr1 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_0canr1_cover:Covers 6 4 6 8 0 (4327468513/536870400) (2079/256):=
  cover_leaf slice7_0canr1 slice7_0canr1_ok68.1 slice7_0canr1_ok68.2
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (2079/256):=
  (join slice7_0canr0_cover slice7_0canr1_cover)
def slice7_1canr0:Plan:=⟨(2079/256),(4189/512),2,10,6,4,6,8,0,106064499,8579064,972498479,1000000000,3458333338368,(2920115557031/391579609004507136),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1canr0_ok68 : Valid slice7_1canr0 ∧ Priced slice7_1canr0 :=
  tested68_sound slice7_1canr0 (by decide +kernel) (fastPoints68 slice7_1canr0 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1canr0_cover:Covers 6 4 6 8 0 (2079/256) (4189/512):=
  cover_leaf slice7_1canr0 slice7_1canr0_ok68.1 slice7_1canr0_ok68.2
def slice7_1canr1:Plan:=⟨(4189/512),(1055/128),2,10,6,4,6,8,0,105937523,8642552,972498479,1000000000,3458333338368,(8754992410613/1174738827013521408),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_1canr1_ok68 : Valid slice7_1canr1 ∧ Priced slice7_1canr1 :=
  tested68_sound slice7_1canr1 (by decide +kernel) (fastPoints68 slice7_1canr1 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_1canr1_cover:Covers 6 4 6 8 0 (4189/512) (1055/128):=
  cover_leaf slice7_1canr1 slice7_1canr1_ok68.1 slice7_1canr1_ok68.2
theorem slice7_1can_cover:Covers 6 4 6 8 0 (2079/256) (1055/128):=
  (join slice7_1canr0_cover slice7_1canr1_cover)
def slice7_2canr0:Plan:=⟨(1055/128),(4253/512),2,10,6,4,6,8,0,105802355,8710136,968631683,1000000000,3458333338368,(2182016958869/292516973462421504),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_2canr0_ok68 : Valid slice7_2canr0 ∧ Priced slice7_2canr0 :=
  tested68_sound slice7_2canr0 (by decide +kernel) (fastPoints68 slice7_2canr0 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_2canr0_cover:Covers 6 4 6 8 0 (1055/128) (4253/512):=
  cover_leaf slice7_2canr0 slice7_2canr0_ok68.1 slice7_2canr0_ok68.2
def slice7_2canr1:Plan:=⟨(4253/512),(2143/256),2,10,6,4,6,8,0,105667187,8777720,968631683,1000000000,3458333338368,(2180619659669/292516973462421504),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_2canr1_ok68 : Valid slice7_2canr1 ∧ Priced slice7_2canr1 :=
  tested68_sound slice7_2canr1 (by decide +kernel) (fastPoints68 slice7_2canr1 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_2canr1_cover:Covers 6 4 6 8 0 (4253/512) (2143/256):=
  cover_leaf slice7_2canr1 slice7_2canr1_ok68.1 slice7_2canr1_ok68.2
theorem slice7_2can_cover:Covers 6 4 6 8 0 (1055/128) (2143/256):=
  (join slice7_2canr0_cover slice7_2canr1_cover)
def slice7_3canr0:Plan:=⟨(2143/256),(17/2),2,10,6,4,6,8,0,105396851,8912888,964795514,1000000000,3458333338368,(2177825061269/291358489215762432),⟨86805556,0,28935185,0,0,0,28935185,3616898⟩⟩
private theorem slice7_3canr0_ok68 : Valid slice7_3canr0 ∧ Priced slice7_3canr0 :=
  tested68_sound slice7_3canr0 (by decide +kernel) (fastPoints68 slice7_3canr0 ⟨0,0,0,28935184,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice7_3canr0_cover:Covers 6 4 6 8 0 (2143/256) (17/2):=
  cover_leaf slice7_3canr0 slice7_3canr0_ok68.1 slice7_3canr0_ok68.2
theorem slice7_3can_cover:Covers 6 4 6 8 0 (2143/256) (17/2):=
  slice7_3canr0_cover
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):= (join (join slice7_0can_cover slice7_1can_cover) (join slice7_2can_cover slice7_3can_cover))
def slice8_0canr0:Plan:=⟨(8388598/1048575),(4327468513/536870400),2,10,6,4,7,8,0,106318453,8452087,972498479,1000000000,3458333336896,(2192763819097/293684706753380352),⟨299479167,42534722,71469907,0,0,427460224,0,3616898⟩⟩
private theorem slice8_0canr0_ok68 : Valid slice8_0canr0 ∧ Priced slice8_0canr0 :=
  tested68_sound slice8_0canr0 (by decide +kernel) (fastPoints68 slice8_0canr0 ⟨0,0,28935184,0,0⟩ ⟨71469906,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0canr0_cover:Covers 6 4 7 8 0 (8388598/1048575) (4327468513/536870400):=
  cover_leaf slice8_0canr0 slice8_0canr0_ok68.1 slice8_0canr0_ok68.2
def slice8_0canr1:Plan:=⟨(4327468513/536870400),(2079/256),2,10,6,4,7,8,0,106191475,8515576,972498479,1000000000,3458333338368,(8765700931573/1174738827013521408),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_0canr1_ok68 : Valid slice8_0canr1 ∧ Priced slice8_0canr1 :=
  tested68_sound slice8_0canr1 (by decide +kernel) (fastPoints68 slice8_0canr1 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_0canr1_cover:Covers 6 4 7 8 0 (4327468513/536870400) (2079/256):=
  cover_leaf slice8_0canr1 slice8_0canr1_ok68.1 slice8_0canr1_ok68.2
theorem slice8_0can_cover:Covers 6 4 7 8 0 (8388598/1048575) (2079/256):=
  (join slice8_0canr0_cover slice8_0canr1_cover)
def slice8_1canr0:Plan:=⟨(2079/256),(4189/512),2,10,6,4,7,8,0,106064499,8579064,972498479,1000000000,3458333338368,(2920115557031/391579609004507136),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1canr0_ok68 : Valid slice8_1canr0 ∧ Priced slice8_1canr0 :=
  tested68_sound slice8_1canr0 (by decide +kernel) (fastPoints68 slice8_1canr0 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1canr0_cover:Covers 6 4 7 8 0 (2079/256) (4189/512):=
  cover_leaf slice8_1canr0 slice8_1canr0_ok68.1 slice8_1canr0_ok68.2
def slice8_1canr1:Plan:=⟨(4189/512),(1055/128),2,10,6,4,7,8,0,105937523,8642552,972498479,1000000000,3458333338368,(8754992410613/1174738827013521408),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_1canr1_ok68 : Valid slice8_1canr1 ∧ Priced slice8_1canr1 :=
  tested68_sound slice8_1canr1 (by decide +kernel) (fastPoints68 slice8_1canr1 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_1canr1_cover:Covers 6 4 7 8 0 (4189/512) (1055/128):=
  cover_leaf slice8_1canr1 slice8_1canr1_ok68.1 slice8_1canr1_ok68.2
theorem slice8_1can_cover:Covers 6 4 7 8 0 (2079/256) (1055/128):=
  (join slice8_1canr0_cover slice8_1canr1_cover)
def slice8_2canr0:Plan:=⟨(1055/128),(4253/512),2,10,6,4,7,8,0,105802355,8710136,968631683,1000000000,3458333338368,(2182016958869/292516973462421504),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2canr0_ok68 : Valid slice8_2canr0 ∧ Priced slice8_2canr0 :=
  tested68_sound slice8_2canr0 (by decide +kernel) (fastPoints68 slice8_2canr0 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2canr0_cover:Covers 6 4 7 8 0 (1055/128) (4253/512):=
  cover_leaf slice8_2canr0 slice8_2canr0_ok68.1 slice8_2canr0_ok68.2
def slice8_2canr1:Plan:=⟨(4253/512),(2143/256),2,10,6,4,7,8,0,105667187,8777720,968631683,1000000000,3458333338368,(2180619659669/292516973462421504),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_2canr1_ok68 : Valid slice8_2canr1 ∧ Priced slice8_2canr1 :=
  tested68_sound slice8_2canr1 (by decide +kernel) (fastPoints68 slice8_2canr1 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_2canr1_cover:Covers 6 4 7 8 0 (4253/512) (2143/256):=
  cover_leaf slice8_2canr1 slice8_2canr1_ok68.1 slice8_2canr1_ok68.2
theorem slice8_2can_cover:Covers 6 4 7 8 0 (1055/128) (2143/256):=
  (join slice8_2canr0_cover slice8_2canr1_cover)
def slice8_3canr0:Plan:=⟨(2143/256),(17/2),2,10,6,4,7,8,0,105396851,8912888,964795514,1000000000,3458333338368,(2177825061269/291358489215762432),⟨86805556,0,28935185,0,0,28935185,0,3616898⟩⟩
private theorem slice8_3canr0_ok68 : Valid slice8_3canr0 ∧ Priced slice8_3canr0 :=
  tested68_sound slice8_3canr0 (by decide +kernel) (fastPoints68 slice8_3canr0 ⟨0,0,28935184,0,0⟩ ⟨28935184,0,0,0,0⟩ (by decide +kernel))
theorem slice8_3canr0_cover:Covers 6 4 7 8 0 (2143/256) (17/2):=
  cover_leaf slice8_3canr0 slice8_3canr0_ok68.1 slice8_3canr0_ok68.2
theorem slice8_3can_cover:Covers 6 4 7 8 0 (2143/256) (17/2):=
  slice8_3canr0_cover
theorem cover8:Covers 6 4 7 8 0 (8388598/1048575) (17/2):= (join (join slice8_0can_cover slice8_1can_cover) (join slice8_2can_cover slice8_3can_cover))
def slice9_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,6,10,12,0,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_0canr0_ok68 : Valid slice9_0canr0 ∧ Priced slice9_0canr0 :=
  tested68_sound slice9_0canr0 (by decide +kernel) (fastPoints68 slice9_0canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0canr0_cover:Covers 10 6 10 12 0 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice9_0canr0 slice9_0canr0_ok68.1 slice9_0canr0_ok68.2
def slice9_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,6,10,12,0,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_0canr1_ok68 : Valid slice9_0canr1 ∧ Priced slice9_0canr1 :=
  tested68_sound slice9_0canr1 (by decide +kernel) (fastPoints68 slice9_0canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_0canr1_cover:Covers 10 6 10 12 0 (13013863301/1073740800) (6267/512):=
  cover_leaf slice9_0canr1 slice9_0canr1_ok68.1 slice9_0canr1_ok68.2
theorem slice9_0can_cover:Covers 10 6 10 12 0 (12582898/1048575) (6267/512):=
  (join slice9_0canr0_cover slice9_0canr1_cover)
def slice9_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,6,10,12,0,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1canr0_ok68 : Valid slice9_1canr0 ∧ Priced slice9_1canr0 :=
  tested68_sound slice9_1canr0 (by decide +kernel) (fastPoints68 slice9_1canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1canr0_cover:Covers 10 6 10 12 0 (6267/512) (6329/512):=
  cover_leaf slice9_1canr0 slice9_1canr0_ok68.1 slice9_1canr0_ok68.2
def slice9_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,6,10,12,0,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_1canr1_ok68 : Valid slice9_1canr1 ∧ Priced slice9_1canr1 :=
  tested68_sound slice9_1canr1 (by decide +kernel) (fastPoints68 slice9_1canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_1canr1_cover:Covers 10 6 10 12 0 (6329/512) (6391/512):=
  cover_leaf slice9_1canr1 slice9_1canr1_ok68.1 slice9_1canr1_ok68.2
theorem slice9_1can_cover:Covers 10 6 10 12 0 (6267/512) (6391/512):=
  (join slice9_1canr0_cover slice9_1canr1_cover)
def slice9_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,6,10,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice9_2canr0_ok68 : Valid slice9_2canr0 ∧ Priced slice9_2canr0 :=
  tested68_sound slice9_2canr0 (by decide +kernel) (fastPoints68 slice9_2canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice9_2canr0_cover:Covers 10 6 10 12 0 (6391/512) (25/2):=
  cover_leaf slice9_2canr0 slice9_2canr0_ok68.1 slice9_2canr0_ok68.2
theorem slice9_2can_cover:Covers 10 6 10 12 0 (6391/512) (25/2):=
  slice9_2canr0_cover
theorem cover9:Covers 10 6 10 12 0 (12582898/1048575) (25/2):= (join slice9_0can_cover (join slice9_1can_cover slice9_2can_cover))
def slice10_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,6,11,12,0,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_0canr0_ok68 : Valid slice10_0canr0 ∧ Priced slice10_0canr0 :=
  tested68_sound slice10_0canr0 (by decide +kernel) (fastPoints68 slice10_0canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_0canr0_cover:Covers 10 6 11 12 0 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice10_0canr0 slice10_0canr0_ok68.1 slice10_0canr0_ok68.2
def slice10_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,6,11,12,0,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_0canr1_ok68 : Valid slice10_0canr1 ∧ Priced slice10_0canr1 :=
  tested68_sound slice10_0canr1 (by decide +kernel) (fastPoints68 slice10_0canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_0canr1_cover:Covers 10 6 11 12 0 (13013863301/1073740800) (6267/512):=
  cover_leaf slice10_0canr1 slice10_0canr1_ok68.1 slice10_0canr1_ok68.2
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (6267/512):=
  (join slice10_0canr0_cover slice10_0canr1_cover)
def slice10_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,6,11,12,0,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1canr0_ok68 : Valid slice10_1canr0 ∧ Priced slice10_1canr0 :=
  tested68_sound slice10_1canr0 (by decide +kernel) (fastPoints68 slice10_1canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1canr0_cover:Covers 10 6 11 12 0 (6267/512) (6329/512):=
  cover_leaf slice10_1canr0 slice10_1canr0_ok68.1 slice10_1canr0_ok68.2
def slice10_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,6,11,12,0,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_1canr1_ok68 : Valid slice10_1canr1 ∧ Priced slice10_1canr1 :=
  tested68_sound slice10_1canr1 (by decide +kernel) (fastPoints68 slice10_1canr1 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_1canr1_cover:Covers 10 6 11 12 0 (6329/512) (6391/512):=
  cover_leaf slice10_1canr1 slice10_1canr1_ok68.1 slice10_1canr1_ok68.2
theorem slice10_1can_cover:Covers 10 6 11 12 0 (6267/512) (6391/512):=
  (join slice10_1canr0_cover slice10_1canr1_cover)
def slice10_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,6,11,12,0,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,3634983,0,0⟩⟩
private theorem slice10_2canr0_ok68 : Valid slice10_2canr0 ∧ Priced slice10_2canr0 :=
  tested68_sound slice10_2canr0 (by decide +kernel) (fastPoints68 slice10_2canr0 ⟨0,0,3634983,0,3634983⟩ ⟨868056,0,3634983,0,3634983⟩ (by decide +kernel))
theorem slice10_2canr0_cover:Covers 10 6 11 12 0 (6391/512) (25/2):=
  cover_leaf slice10_2canr0 slice10_2canr0_ok68.1 slice10_2canr0_ok68.2
theorem slice10_2can_cover:Covers 10 6 11 12 0 (6391/512) (25/2):=
  slice10_2canr0_cover
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):= (join slice10_0can_cover (join slice10_1can_cover slice10_2can_cover))
def slice11_0canr0:Plan:=⟨(12582898/1048575),(13013863301/1073740800),2,10,10,8,10,12,1,97804925,12708851,914112031,1000000000,3526000000000,(591611093387/78872168531755008),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_0canr0_ok68 : Valid slice11_0canr0 ∧ Priced slice11_0canr0 :=
  tested68_sound slice11_0canr0 (by decide +kernel) (fastPoints68 slice11_0canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0canr0_cover:Covers 10 8 10 12 1 (12582898/1048575) (13013863301/1073740800):=
  cover_leaf slice11_0canr0 slice11_0canr0_ok68.1 slice11_0canr0_ok68.2
def slice11_0canr1:Plan:=⟨(13013863301/1073740800),(6267/512),2,10,10,8,10,12,1,97553019,12834804,914112031,1000000000,3526000000000,(8273570953975/1104210359444570112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_0canr1_ok68 : Valid slice11_0canr1 ∧ Priced slice11_0canr1 :=
  tested68_sound slice11_0canr1 (by decide +kernel) (fastPoints68 slice11_0canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_0canr1_cover:Covers 10 8 10 12 1 (13013863301/1073740800) (6267/512):=
  cover_leaf slice11_0canr1 slice11_0canr1_ok68.1 slice11_0canr1_ok68.2
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (6267/512):=
  (join slice11_0canr0_cover slice11_0canr1_cover)
def slice11_1canr0:Plan:=⟨(6267/512),(6329/512),2,10,10,8,10,12,1,97299067,12961780,910694787,1000000000,3526000000000,(229075304177/30557846303145984),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1canr0_ok68 : Valid slice11_1canr0 ∧ Priced slice11_1canr0 :=
  tested68_sound slice11_1canr0 (by decide +kernel) (fastPoints68 slice11_1canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1canr0_cover:Covers 10 8 10 12 1 (6267/512) (6329/512):=
  cover_leaf slice11_1canr0 slice11_1canr0_ok68.1 slice11_1canr0_ok68.2
def slice11_1canr1:Plan:=⟨(6329/512),(6391/512),2,10,10,8,10,12,1,97045115,13088756,910694787,1000000000,3526000000000,(686487039187/91673538909437952),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_1canr1_ok68 : Valid slice11_1canr1 ∧ Priced slice11_1canr1 :=
  tested68_sound slice11_1canr1 (by decide +kernel) (fastPoints68 slice11_1canr1 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_1canr1_cover:Covers 10 8 10 12 1 (6329/512) (6391/512):=
  cover_leaf slice11_1canr1 slice11_1canr1_ok68.1 slice11_1canr1_ok68.2
theorem slice11_1can_cover:Covers 10 8 10 12 1 (6267/512) (6391/512):=
  (join slice11_1canr0_cover slice11_1canr1_cover)
def slice11_2canr0:Plan:=⟨(6391/512),(25/2),2,10,10,8,10,12,1,97008251,13107188,907302997,1000000000,3526000000000,(686379783379/91332110148698112),⟨7812500,868056,868056,0,3634983,0,3634983,0⟩⟩
private theorem slice11_2canr0_ok68 : Valid slice11_2canr0 ∧ Priced slice11_2canr0 :=
  tested68_sound slice11_2canr0 (by decide +kernel) (fastPoints68 slice11_2canr0 ⟨0,0,0,3634983,3634983⟩ ⟨868056,0,0,3634983,3634983⟩ (by decide +kernel))
theorem slice11_2canr0_cover:Covers 10 8 10 12 1 (6391/512) (25/2):=
  cover_leaf slice11_2canr0 slice11_2canr0_ok68.1 slice11_2canr0_ok68.2
theorem slice11_2can_cover:Covers 10 8 10 12 1 (6391/512) (25/2):=
  slice11_2canr0_cover
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):= (join slice11_0can_cover (join slice11_1can_cover slice11_2can_cover))
