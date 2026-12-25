/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G12P00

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
def slice13_0can:Plan:=⟨(12582898/1048575),(33903921/2796200),2,7,10,10,11,12,1,127370125,12713971,755946391,10000000000,54291000000000,(14694289292033/2536535177245491200),⟨63750000,0,63750000,0,724305556,2030084141,0,7968750⟩⟩
theorem slice13_0can_valid:Valid slice13_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_0can_cover:Covers 10 10 11 12 1 (12582898/1048575) (33903921/2796200):=
  cover_leaf slice13_0can slice13_0can_valid (by unfold Priced;decide +kernel)
def slice13_1can:Plan:=⟨(33903921/2796200),(51380171/4194300),2,9,10,10,11,12,1,138927661,12845043,705622845,10000000000,63031000000000,(224380204837/29595967212748800),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_1can_valid:Valid slice13_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_1can_cover:Covers 10 10 11 12 1 (33903921/2796200) (51380171/4194300):=
  cover_leaf slice13_1can slice13_1can_valid (by unfold Priced;decide +kernel)
def slice13_2can:Plan:=⟨(51380171/4194300),(68856421/5592400),2,11,10,10,11,12,1,150616269,12910579,661581207,100000000000,724110000000000,(1805241703577/184991513522995200),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem slice13_2can_valid:Valid slice13_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_2can_cover:Covers 10 10 11 12 1 (51380171/4194300) (68856421/5592400):=
  cover_leaf slice13_2can slice13_2can_valid (by unfold Priced;decide +kernel)
def slice13_3can:Plan:=⟨(68856421/5592400),(103808921/8388600),2,11,10,10,11,12,1,150485195,12976116,659790728,100000000000,724110000000000,(5412932317013/553472577922662400),⟨1137500000,0,1137500000,0,2703289474,3272039474,0,142187500⟩⟩
theorem slice13_3can_valid:Valid slice13_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_3can_cover:Covers 10 10 11 12 1 (68856421/5592400) (103808921/8388600):=
  cover_leaf slice13_3can slice13_3can_valid (by unfold Priced;decide +kernel)
def slice13_4can:Plan:=⟨(103808921/8388600),(208666421/16777200),2,9,10,10,11,12,1,138534443,13041652,703586414,10000000000,63031000000000,(4480473678137/590211062117171200),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_4can_valid:Valid slice13_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_4can_cover:Covers 10 10 11 12 1 (103808921/8388600) (208666421/16777200):=
  cover_leaf slice13_4can slice13_4can_valid (by unfold Priced;decide +kernel)
def slice13_5can:Plan:=⟨(208666421/16777200),(25/2),2,9,10,10,11,12,1,138403371,13107188,703586414,10000000000,63031000000000,(3575088043739/472168849693736960),⟨88750000,0,88750000,0,496750000,541125000,0,11093750⟩⟩
theorem slice13_5can_valid:Valid slice13_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice13_5can_cover:Covers 10 10 11 12 1 (208666421/16777200) (25/2):=
  cover_leaf slice13_5can slice13_5can_valid (by unfold Priced;decide +kernel)
theorem cover13:Covers 10 10 11 12 1 (12582898/1048575) (25/2):=(join (join slice13_0can_cover (join slice13_1can_cover slice13_2can_cover)) (join slice13_3can_cover (join slice13_4can_cover slice13_5can_cover)))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
