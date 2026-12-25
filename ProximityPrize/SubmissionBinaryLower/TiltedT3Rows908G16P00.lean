/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G15P00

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
def slice16_0can:Plan:=⟨(6291448/1048575),(105770743/17318400),2,5,4,4,5,6,0,128170211,6404088,881709756,10000000000,44122000000000,(2147867012077/493087834190643200),⟨241875000,0,241875000,0,538636364,1908618391,0,40312500⟩⟩
theorem slice16_0can_valid:Valid slice16_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_0can_cover:Covers 4 4 5 6 0 (6291448/1048575) (105770743/17318400):=
  cover_leaf slice16_0can slice16_0can_valid (by unfold Priced;decide +kernel)
def slice16_1can:Plan:=⟨(105770743/17318400),(111218823/17895680),2,5,4,4,5,6,0,127944931,6516728,881709756,10000000000,44122000000000,(2145544600557/493087834190643200),⟨241875000,0,241875000,0,780511364,780511364,0,40312500⟩⟩
theorem slice16_1can_valid:Valid slice16_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_1can_cover:Covers 4 4 5 6 0 (105770743/17318400) (111218823/17895680):=
  cover_leaf slice16_1can slice16_1can_valid (by unfold Priced;decide +kernel)
def slice16_2can:Plan:=⟨(111218823/17895680),(3394236347/536870400),2,10,4,4,5,6,0,157268851,6629368,731012601,100000000000,649220000000000,(7109622588107/817623753713254400),⟨3356250000,0,3356250000,0,3356250000,3356250000,0,559375000⟩⟩
theorem slice16_2can_valid:Valid slice16_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_2can_cover:Covers 4 4 5 6 0 (111218823/17895680) (3394236347/536870400):=
  cover_leaf slice16_2can slice16_2can_valid (by unfold Priced;decide +kernel)
def slice16_3can:Plan:=⟨(3394236347/536870400),(862977001/134217600),2,9,4,4,5,6,0,151133731,6742008,755946391,10000000000,60442000028800,(606446608237/79266724288921600),⟨316875000,0,316875000,0,380690789,380690789,0,52812500⟩⟩
theorem slice16_3can_valid:Valid slice16_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_3can_cover:Covers 4 4 5 6 0 (3394236347/536870400) (862977001/134217600):=
  cover_leaf slice16_3can slice16_3can_valid (by unfold Priced;decide +kernel)
def slice16_4can:Plan:=⟨(862977001/134217600),(1169859887/178956800),2,9,4,4,5,6,0,150908451,6854648,753609615,10000000000,60442000028800,(4835688645277/632173564526592000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_4can_valid:Valid slice16_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_4can_cover:Covers 4 4 5 6 0 (862977001/134217600) (1169859887/178956800):=
  cover_leaf slice16_4can slice16_4can_valid (by unfold Priced;decide +kernel)
def slice16_5can:Plan:=⟨(1169859887/178956800),(1783625659/268435200),2,9,4,4,5,6,0,150683171,6967288,753609615,10000000000,60442000028800,(1610296201439/210724521508864000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_5can_valid:Valid slice16_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_5can_cover:Covers 4 4 5 6 0 (1169859887/178956800) (1783625659/268435200):=
  cover_leaf slice16_5can slice16_5can_valid (by unfold Priced;decide +kernel)
def slice16_6can:Plan:=⟨(1783625659/268435200),(144996919/21474816),2,9,4,4,5,6,0,150457891,7079928,753609615,10000000000,60442000028800,(4826088563357/632173564526592000),⟨0,0,0,0,63815789,380690789,0,52812500⟩⟩
theorem slice16_6can_valid:Valid slice16_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_6can_cover:Covers 4 4 5 6 0 (1783625659/268435200) (144996919/21474816):=
  cover_leaf slice16_6can slice16_6can_valid (by unfold Priced;decide +kernel)
def slice16_7can:Plan:=⟨(144996919/21474816),(151/16),0,5,4,4,5,6,0,118196799,9895927,859939125,10000000000,36194000000000,(34699982909/11271394099200000),⟨0,0,0,0,0,886875000,0,147812500⟩⟩
theorem slice16_7can_valid:Valid slice16_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice16_7can_cover:Covers 4 4 5 6 0 (144996919/21474816) (151/16):=
  cover_leaf slice16_7can slice16_7can_valid (by unfold Priced;decide +kernel)
theorem cover16:Covers 4 4 5 6 0 (6291448/1048575) (151/16):=(join (join (join slice16_0can_cover slice16_1can_cover) (join slice16_2can_cover slice16_3can_cover)) (join (join slice16_4can_cover slice16_5can_cover) (join slice16_6can_cover slice16_7can_cover)))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
