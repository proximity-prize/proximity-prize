/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G06P00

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
def slice7_0can:Plan:=⟨(8388598/1048575),(135266147/16777200),2,5,6,4,6,8,0,124070117,8454135,856916489,100000000000,454033333376000,(626014534627/143766730299146240),⟨12656250000,1531250000,3197916667,0,17924383073,0,9377604167,208333333⟩⟩
theorem slice7_0can_valid:Valid slice7_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_0can_cover:Covers 6 4 6 8 0 (8388598/1048575) (135266147/16777200):=
  cover_leaf slice7_0can slice7_0can_valid (by unfold Priced;decide +kernel)
def slice7_1can:Plan:=⟨(135266147/16777200),(22719121/2796200),2,5,6,4,6,8,0,123939045,8519671,856916489,100000000000,454033333376000,(125127121095/28753346059829248),⟨5000000000,0,1666666667,0,9377604167,0,9377604167,208333333⟩⟩
theorem slice7_1can_valid:Valid slice7_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_1can_cover:Covers 6 4 6 8 0 (135266147/16777200) (22719121/2796200):=
  cover_leaf slice7_1can slice7_1can_valid (by unfold Priced;decide +kernel)
def slice7_2can:Plan:=⟨(22719121/2796200),(24879821/3050400),2,9,6,4,6,8,0,147512869,8552439,739886815,100000000000,620700000000000,(2366189164241/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_2can_valid:Valid slice7_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_2can_cover:Covers 6 4 6 8 0 (22719121/2796200) (24879821/3050400):=
  cover_leaf slice7_2can slice7_2can_valid (by unfold Priced;decide +kernel)
def slice7_3can:Plan:=⟨(24879821/3050400),(27472661/3355440),2,9,6,4,6,8,0,147447333,8585207,739886815,100000000000,620700000000000,(2365519959761/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_3can_valid:Valid slice7_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_3can_cover:Covers 6 4 6 8 0 (24879821/3050400) (27472661/3355440):=
  cover_leaf slice7_3can slice7_3can_valid (by unfold Priced;decide +kernel)
def slice7_4can:Plan:=⟨(27472661/3355440),(91925063/11184800),2,9,6,4,6,8,0,147381797,8617975,739886815,100000000000,620700000000000,(2364850755281/310331022770176000),⟨7500000000,0,2500000000,0,2289930556,0,4789930556,312500000⟩⟩
theorem slice7_4can_valid:Valid slice7_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_4can_cover:Covers 6 4 6 8 0 (27472661/3355440) (91925063/11184800):=
  cover_leaf slice7_4can slice7_4can_valid (by unfold Priced;decide +kernel)
def slice7_5can:Plan:=⟨(91925063/11184800),(34602971/4194300),2,9,6,4,6,8,0,147316261,8650743,739886815,100000000000,620700000000000,(2364181550801/310331022770176000),⟨7500000000,0,2500000000,0,4789930556,0,4789930556,312500000⟩⟩
theorem slice7_5can_valid:Valid slice7_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_5can_cover:Covers 6 4 6 8 0 (91925063/11184800) (34602971/4194300):=
  cover_leaf slice7_5can slice7_5can_valid (by unfold Priced;decide +kernel)
def slice7_6can:Plan:=⟨(34602971/4194300),(277872347/33554400),2,11,6,4,6,8,0,159070405,8683511,691610461,100000000000,708966666939200,(11399010891861/1160329809205657600),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem slice7_6can_valid:Valid slice7_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_6can_cover:Covers 6 4 6 8 0 (34602971/4194300) (277872347/33554400):=
  cover_leaf slice7_6can slice7_6can_valid (by unfold Priced;decide +kernel)
def slice7_7can:Plan:=⟨(277872347/33554400),(46486821/5592400),2,11,6,4,6,8,0,159004869,8716279,691610461,100000000000,708966666939200,(11395893672021/1160329809205657600),⟨0,0,0,0,160511364,2916666667,160511364,364583333⟩⟩
theorem slice7_7can_valid:Valid slice7_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_7can_cover:Covers 6 4 6 8 0 (277872347/33554400) (46486821/5592400):=
  cover_leaf slice7_7can slice7_7can_valid (by unfold Priced;decide +kernel)
def slice7_8can:Plan:=⟨(46486821/5592400),(55993901/6710880),2,11,6,4,6,8,0,158939331,8749048,691610461,10000000000,70896666990400,(11392776357051/1160329809205657600),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_8can_valid:Valid slice7_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_8can_cover:Covers 6 4 6 8 0 (46486821/5592400) (55993901/6710880):=
  cover_leaf slice7_8can slice7_8can_valid (by unfold Priced;decide +kernel)
def slice7_9can:Plan:=⟨(55993901/6710880),(70254521/8388600),2,11,6,4,6,8,0,158873795,8781816,689653994,10000000000,70896666990400,(11389659137211/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_9can_valid:Valid slice7_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_9can_cover:Covers 6 4 6 8 0 (55993901/6710880) (70254521/8388600):=
  cover_leaf slice7_9can slice7_9can_valid (by unfold Priced;decide +kernel)
def slice7_10can:Plan:=⟨(70254521/8388600),(141557621/16777200),2,11,6,4,6,8,0,158742723,8847352,689653994,10000000000,70896666990400,(11383424697531/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_10can_valid:Valid slice7_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_10can_cover:Covers 6 4 6 8 0 (70254521/8388600) (141557621/16777200):=
  cover_leaf slice7_10can slice7_10can_valid (by unfold Priced;decide +kernel)
def slice7_11can:Plan:=⟨(141557621/16777200),(17/2),2,11,6,4,6,8,0,158611651,8912888,689653994,10000000000,70896666990400,(11377190257851/1157047402260070400),⟨0,0,0,0,16051136,291666667,16051136,36458333⟩⟩
theorem slice7_11can_valid:Valid slice7_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice7_11can_cover:Covers 6 4 6 8 0 (141557621/16777200) (17/2):=
  cover_leaf slice7_11can slice7_11can_valid (by unfold Priced;decide +kernel)
theorem cover7:Covers 6 4 6 8 0 (8388598/1048575) (17/2):=(join (join (join slice7_0can_cover (join slice7_1can_cover slice7_2can_cover)) (join slice7_3can_cover (join slice7_4can_cover slice7_5can_cover))) (join (join slice7_6can_cover (join slice7_7can_cover slice7_8can_cover)) (join slice7_9can_cover (join slice7_10can_cover slice7_11can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
