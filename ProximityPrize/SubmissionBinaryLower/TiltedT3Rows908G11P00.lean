/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G10P00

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
def slice11_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,8,10,12,1,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,0,1209375000,0⟩⟩
theorem slice11_0can_valid:Valid slice11_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_0can_cover:Covers 10 8 10 12 1 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice11_0can slice11_0can_valid (by unfold Priced;decide +kernel)
def slice11_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,7,10,8,10,12,1,127107981,12845043,753609615,10000000000,54481578942400,(14678350281473/2528694258106368000),⟨251644737,0,83881579,0,732693713,16776316,816575292,8388158⟩⟩
theorem slice11_1can_valid:Valid slice11_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_1can_cover:Covers 10 8 10 12 1 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice11_1can slice11_1can_valid (by unfold Priced;decide +kernel)
def slice11_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,8,10,12,1,138796589,12910579,703586414,10000000000,63109473664000,(1121306825657/147552765529292800),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_2can_valid:Valid slice11_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_2can_cover:Covers 10 8 10 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice11_2can slice11_2can_valid (by unfold Priced;decide +kernel)
def slice11_3can:Plan:=⟨(68856421/5592400),(103808921/8388600),2,9,10,8,10,12,1,138665515,12976116,703586414,10000000000,63109473664000,(4482850472249/590211062117171200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_3can_valid:Valid slice11_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_3can_cover:Covers 10 8 10 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf slice11_3can slice11_3can_valid (by unfold Priced;decide +kernel)
def slice11_4can:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,8,10,12,1,138534443,13041652,703586414,10000000000,63109473664000,(4480473678137/590211062117171200),⟨0,0,0,0,419210526,140131579,419210526,11677632⟩⟩
theorem slice11_4can_valid:Valid slice11_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_4can_cover:Covers 10 8 10 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf slice11_4can slice11_4can_valid (by unfold Priced;decide +kernel)
def slice11_5can:Plan:=⟨(208666421/16777200),(25/2),2,10,10,8,10,12,1,144313211,13107188,680035377,100000000000,677305263409600,(2461574136869/285227510189260800),⟨0,0,0,0,2904895511,1598684211,2904895511,133223684⟩⟩
theorem slice11_5can_valid:Valid slice11_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice11_5can_cover:Covers 10 8 10 12 1 (208666421/16777200) (25/2):=
  cover_leaf slice11_5can slice11_5can_valid (by unfold Priced;decide +kernel)
theorem cover11:Covers 10 8 10 12 1 (12582898/1048575) (25/2):=(join (join slice11_0can_cover (join slice11_1can_cover slice11_2can_cover)) (join slice11_3can_cover (join slice11_4can_cover slice11_5can_cover)))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
