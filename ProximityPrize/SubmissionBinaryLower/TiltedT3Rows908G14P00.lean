/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G13P00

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
def slice14_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,6,8,10,1,119744745,10616821,833479435,10000000000,46140624993600,(6082655279867/1398346451255296000),⟨1271679687,171289062,195507812,0,1178125000,36328125,1202343750,6054688⟩⟩
theorem slice14_0can_valid:Valid slice14_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_0can_cover:Covers 8 6 8 10 1 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice14_0can slice14_0can_valid (by unfold Priced;decide +kernel)
def slice14_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,9,8,6,8,10,1,143253033,10682357,722348739,10000000000,62826875457600,(2303460311231/302975020538265600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_1can_valid:Valid slice14_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_1can_cover:Covers 8 6 8 10 1 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice14_1can slice14_1can_valid (by unfold Priced;decide +kernel)
def slice14_2can:Plan:=⟨(34183541/3355440),(42991571/4194300),2,9,8,6,8,10,1,143121961,10747893,722348739,10000000000,62826875457600,(460439604467/60595004107653120),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_2can_valid:Valid slice14_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_2can_cover:Covers 8 6 8 10 1 (34183541/3355440) (42991571/4194300):=
  cover_leaf slice14_2can slice14_2can_valid (by unfold Priced;decide +kernel)
def slice14_3can:Plan:=⟨(42991571/4194300),(57671621/5592400),2,9,8,6,8,10,1,142990889,10813429,720214767,10000000000,62826875457600,(766978577813/100693322602905600),⟨1363085938,194726563,194726563,0,404687500,138671875,404687500,13867187⟩⟩
theorem slice14_3can_valid:Valid slice14_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_3can_cover:Covers 8 6 8 10 1 (42991571/4194300) (57671621/5592400):=
  cover_leaf slice14_3can slice14_3can_valid (by unfold Priced;decide +kernel)
def slice14_4can:Plan:=⟨(57671621/5592400),(87031721/8388600),2,10,8,6,8,10,1,148769655,10878966,697547038,10000000000,67408124987200,(20218153063437/2340579465337241600),⟨1404101563,200585938,200585938,0,287828947,158203125,287828947,15820313⟩⟩
theorem slice14_4can_valid:Valid slice14_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_4can_cover:Covers 8 6 8 10 1 (57671621/5592400) (87031721/8388600):=
  cover_leaf slice14_4can slice14_4can_valid (by unfold Priced;decide +kernel)
def slice14_5can:Plan:=⟨(87031721/8388600),(175112021/16777200),2,10,8,6,8,10,1,148638583,10944502,695556888,100000000000,674081250000000,(6735765128879/777967210017587200),⟨14041015625,2005859375,2005859375,0,2878289474,1582031250,2878289474,158203125⟩⟩
theorem slice14_5can_valid:Valid slice14_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_5can_cover:Covers 8 6 8 10 1 (87031721/8388600) (175112021/16777200):=
  cover_leaf slice14_5can slice14_5can_valid (by unfold Priced;decide +kernel)
def slice14_6can:Plan:=⟨(175112021/16777200),(21/2),2,13,8,6,8,10,1,166237031,11010038,634051137,100000000000,821118750000000,(3307802102677/265940322012364800),⟨15271484375,2181640625,2181640625,0,0,2167968750,0,216796875⟩⟩
theorem slice14_6can_valid:Valid slice14_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice14_6can_cover:Covers 8 6 8 10 1 (175112021/16777200) (21/2):=
  cover_leaf slice14_6can slice14_6can_valid (by unfold Priced;decide +kernel)
theorem cover14:Covers 8 6 8 10 1 (10485748/1048575) (21/2):=(join (join slice14_0can_cover (join slice14_1can_cover slice14_2can_cover)) (join (join slice14_3can_cover slice14_4can_cover) (join slice14_5can_cover slice14_6can_cover)))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
