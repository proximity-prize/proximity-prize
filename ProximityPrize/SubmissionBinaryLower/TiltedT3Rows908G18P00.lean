/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G17P00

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
def slice18_0can:Plan:=⟨(12582898/1048575),(40894421/3355440),2,6,10,4,11,12,0,121329213,12779507,782641155,10000000000,50940000000000,(2639142294701/525221588316979200),⟨1153125000,128125000,128125000,0,1931240577,1931240577,0,0⟩⟩
theorem slice18_0can_valid:Valid slice18_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_0can_cover:Covers 10 4 11 12 0 (12582898/1048575) (40894421/3355440):=
  cover_leaf slice18_0can slice18_0can_valid (by unfold Priced;decide +kernel)
def slice18_1can:Plan:=⟨(40894421/3355440),(51380171/4194300),2,9,10,4,11,12,0,138927661,12845043,705622845,10000000000,64270000000000,(224380204837/29595967212748800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_1can_valid:Valid slice18_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_1can_cover:Covers 10 4 11 12 0 (40894421/3355440) (51380171/4194300):=
  cover_leaf slice18_1can slice18_1can_valid (by unfold Priced;decide +kernel)
def slice18_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,9,10,4,11,12,0,138796589,12910579,703586414,10000000000,64270000000000,(1121306825657/147552765529292800),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_2can_valid:Valid slice18_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_2can_cover:Covers 10 4 11 12 0 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice18_2can slice18_2can_valid (by unfold Priced;decide +kernel)
def slice18_3can:Plan:=⟨(68856421/5592400),(82837421/6710880),2,9,10,4,11,12,0,138731051,12943348,703586414,100000000000,642700000000000,(896807773861/118042212423434240),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem slice18_3can_valid:Valid slice18_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_3can_cover:Covers 10 4 11 12 0 (68856421/5592400) (82837421/6710880):=
  cover_leaf slice18_3can slice18_3can_valid (by unfold Priced;decide +kernel)
def slice18_4can:Plan:=⟨(82837421/6710880),(103808921/8388600),2,9,10,4,11,12,0,138665515,12976116,703586414,100000000000,642700000000000,(4482850472249/590211062117171200),⟨17390625000,1531250000,2046875000,0,6465625000,6465625000,0,42968750⟩⟩
theorem slice18_4can_valid:Valid slice18_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_4can_cover:Covers 10 4 11 12 0 (82837421/6710880) (103808921/8388600):=
  cover_leaf slice18_4can slice18_4can_valid (by unfold Priced;decide +kernel)
def slice18_5can:Plan:=⟨(103808921/8388600),(138761421/11184800),2,9,10,4,11,12,0,138599979,13008884,703586414,10000000000,64270000000000,(4481662075193/590211062117171200),⟨1739062500,153125000,204687500,0,646562500,646562500,0,4296875⟩⟩
theorem slice18_5can_valid:Valid slice18_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_5can_cover:Covers 10 4 11 12 0 (103808921/8388600) (138761421/11184800):=
  cover_leaf slice18_5can slice18_5can_valid (by unfold Priced;decide +kernel)
def slice18_6can:Plan:=⟨(138761421/11184800),(208666421/16777200),2,11,10,4,11,12,0,150354123,13041652,659790728,10000000000,73930000025600,(5410139565909/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_6can_valid:Valid slice18_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_6can_cover:Covers 10 4 11 12 0 (138761421/11184800) (208666421/16777200):=
  cover_leaf slice18_6can slice18_6can_valid (by unfold Priced;decide +kernel)
def slice18_7can:Plan:=⟨(208666421/16777200),(278571421/22369600),2,11,10,4,11,12,0,150321355,13058036,659790728,10000000000,73930000025600,(5409441378133/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_7can_valid:Valid slice18_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_7can_cover:Covers 10 4 11 12 0 (208666421/16777200) (278571421/22369600):=
  cover_leaf slice18_7can slice18_7can_valid (by unfold Priced;decide +kernel)
def slice18_8can:Plan:=⟨(278571421/22369600),(418381421/33554400),2,11,10,4,11,12,0,150288587,13074420,659790728,10000000000,73930000025600,(5408743190357/553472577922662400),⟨2067187500,153125000,251562500,0,446134868,446134868,0,8203125⟩⟩
theorem slice18_8can_valid:Valid slice18_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_8can_cover:Covers 10 4 11 12 0 (278571421/22369600) (418381421/33554400):=
  cover_leaf slice18_8can slice18_8can_valid (by unfold Priced;decide +kernel)
def slice18_9can:Plan:=⟨(418381421/33554400),(837811421/67108800),2,14,10,4,11,12,0,167985339,13090804,604194913,10000000000,89620000000000,(439769533737/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,192625000,0,14062500⟩⟩
theorem slice18_9can_valid:Valid slice18_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_9can_cover:Covers 10 4 11 12 0 (418381421/33554400) (837811421/67108800):=
  cover_leaf slice18_9can slice18_9can_valid (by unfold Priced;decide +kernel)
def slice18_10can:Plan:=⟨(837811421/67108800),(25/2),2,14,10,4,11,12,0,167952571,13107188,604194913,10000000000,89620000000000,(439714770217/31677214254694400),⟨2559375000,153125000,321875000,0,192625000,192625000,0,14062500⟩⟩
theorem slice18_10can_valid:Valid slice18_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice18_10can_cover:Covers 10 4 11 12 0 (837811421/67108800) (25/2):=
  cover_leaf slice18_10can slice18_10can_valid (by unfold Priced;decide +kernel)
theorem cover18:Covers 10 4 11 12 0 (12582898/1048575) (25/2):=(join (join (join slice18_0can_cover slice18_1can_cover) (join slice18_2can_cover (join slice18_3can_cover slice18_4can_cover))) (join (join slice18_5can_cover (join slice18_6can_cover slice18_7can_cover)) (join slice18_8can_cover (join slice18_9can_cover slice18_10can_cover))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
