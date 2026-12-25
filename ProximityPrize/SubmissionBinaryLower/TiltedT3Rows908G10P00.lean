/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G09P00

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
def slice10_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,6,11,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,1931240577,0,0⟩⟩
theorem slice10_0can_valid:Valid slice10_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_0can_cover:Covers 10 6 11 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice10_0can slice10_0can_valid (by unfold Priced;decide +kernel)
def slice10_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,8,10,6,11,12,0,133017821,12845043,728827210,100000000000,596200000115200,(2030337234641/305692288221184000),⟨15031250000,1531250000,1781250000,0,7640625000,7640625000,0,20833333⟩⟩
theorem slice10_1can_valid:Valid slice10_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_1can_cover:Covers 10 6 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice10_1can slice10_1can_valid (by unfold Priced;decide +kernel)
def slice10_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,6,11,12,0,138796589,12910579,703586414,10000000000,64160000195200,(1121306825657/147552765529292800),⟨1607291667,153125000,198958333,0,640833333,640833333,0,3819444⟩⟩
theorem slice10_2can_valid:Valid slice10_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_2can_cover:Covers 10 6 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice10_2can slice10_2can_valid (by unfold Priced;decide +kernel)
def slice10_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,10,10,6,11,12,0,144640891,12943348,681937577,10000000000,68859999996800,(2464775509029/286025350696140800),⟨1711458333,153125000,219791667,0,533394608,533394608,0,5555556⟩⟩
theorem slice10_3can_valid:Valid slice10_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_3can_cover:Covers 10 6 11 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice10_3can slice10_3can_valid (by unfold Priced;decide +kernel)
def slice10_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,10,10,6,11,12,0,144575355,12976116,681937577,10000000000,68859999996800,(2464135234597/286025350696140800),⟨1711458333,153125000,219791667,0,533394608,533394608,0,5555556⟩⟩
theorem slice10_4can_valid:Valid slice10_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_4can_cover:Covers 10 6 11 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice10_4can slice10_4can_valid (by unfold Priced;decide +kernel)
def slice10_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,11,10,6,11,12,0,150419659,13008884,659790728,100000000000,737200000000000,(47889698597/4897987415244800),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem slice10_5can_valid:Valid slice10_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_5can_cover:Covers 10 6 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice10_5can slice10_5can_valid (by unfold Priced;decide +kernel)
def slice10_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,6,11,12,0,150354123,13041652,659790728,100000000000,737200000000000,(5410139565909/553472577922662400),⟨18156250000,1531250000,2406250000,0,4351973684,4351973684,0,72916667⟩⟩
theorem slice10_6can_valid:Valid slice10_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_6can_cover:Covers 10 6 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice10_6can slice10_6can_valid (by unfold Priced;decide +kernel)
def slice10_7can:Plan:=⟨(208666421/16777200),(418381421/33554400),2,13,10,6,11,12,0,162108267,13074420,622714321,100000000000,839199999996800,(12916526775367/1044741266971033600),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem slice10_7can_valid:Valid slice10_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_7can_cover:Covers 10 6 11 12 0 (208666421/16777200) (418381421/33554400):=
  cover_leaf slice10_7can slice10_7can_valid (by unfold Priced;decide +kernel)
def slice10_8can:Plan:=⟨(418381421/33554400),(25/2),2,13,10,6,11,12,0,162042731,13107188,621127786,100000000000,839199999996800,(12913282022471/1042079502932377600),⟨20239583333,1531250000,2822916667,0,2568840580,2568840580,0,107638889⟩⟩
theorem slice10_8can_valid:Valid slice10_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice10_8can_cover:Covers 10 6 11 12 0 (418381421/33554400) (25/2):=
  cover_leaf slice10_8can slice10_8can_valid (by unfold Priced;decide +kernel)
theorem cover10:Covers 10 6 11 12 0 (12582898/1048575) (25/2):=(join (join (join slice10_0can_cover slice10_1can_cover) (join slice10_2can_cover slice10_3can_cover)) (join (join slice10_4can_cover slice10_5can_cover) (join slice10_6can_cover (join slice10_7can_cover slice10_8can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
