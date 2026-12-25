/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P01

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
def slice5_24can:Plan:=⟨(88290011/8388600),(94273879/8947840),2,13,8,4,9,10,0,166161665,11047721,634051137,10000000000,82954285715200,(3306819706867/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_24can_valid:Valid slice5_24can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_24can_cover:Covers 8 4 9 10 0 (88290011/8388600) (94273879/8947840):=
  cover_leaf slice5_24can slice5_24can_valid (by unfold Priced;decide +kernel)
def slice5_25can:Plan:=⟨(94273879/8947840),(707788097/67108800),2,13,8,4,9,10,0,166138727,11059190,634051137,10000000000,82954285715200,(3306520710037/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_25can_valid:Valid slice5_25can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_25can_cover:Covers 8 4 9 10 0 (94273879/8947840) (707788097/67108800):=
  cover_leaf slice5_25can slice5_25can_valid (by unfold Priced;decide +kernel)
def slice5_26can:Plan:=⟨(707788097/67108800),(944206799/89478400),2,12,8,4,9,10,0,160217419,11064924,652724688,10000000000,77817142854400,(1351624969/122219900436480),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_26can_valid:Valid slice5_26can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_26can_cover:Covers 8 4 9 10 0 (707788097/67108800) (944206799/89478400):=
  cover_leaf slice5_26can slice5_26can_valid (by unfold Priced;decide +kernel)
def slice5_27can:Plan:=⟨(944206799/89478400),(1417044203/134217600),2,12,8,4,9,10,0,160205951,11070658,652724688,10000000000,77817142854400,(1513750839043/136886288488857600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_27can_valid:Valid slice5_27can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_27can_cover:Covers 8 4 9 10 0 (944206799/89478400) (1417044203/134217600):=
  cover_leaf slice5_27can slice5_27can_valid (by unfold Priced;decide +kernel)
def slice5_28can:Plan:=⟨(1417044203/134217600),(567111283/53687040),2,12,8,4,9,10,0,160194481,11076393,652724688,10000000000,77817142854400,(3027363401501/273772576977715200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_28can_valid:Valid slice5_28can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_28can_cover:Covers 8 4 9 10 0 (1417044203/134217600) (567111283/53687040):=
  cover_leaf slice5_28can slice5_28can_valid (by unfold Priced;decide +kernel)
def slice5_29can:Plan:=⟨(567111283/53687040),(118209351/11184800),2,12,8,4,9,10,0,160183013,11082127,652724688,10000000000,77817142854400,(3027225149027/273772576977715200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_29can_valid:Valid slice5_29can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_29can_cover:Covers 8 4 9 10 0 (567111283/53687040) (118209351/11184800):=
  cover_leaf slice5_29can slice5_29can_valid (by unfold Priced;decide +kernel)
def slice5_30can:Plan:=⟨(118209351/11184800),(2838492433/268435200),2,13,8,4,9,10,0,166081383,11087862,634051137,10000000000,82954285715200,(3305773230997/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_30can_valid:Valid slice5_30can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_30can_cover:Covers 8 4 9 10 0 (118209351/11184800) (2838492433/268435200):=
  cover_leaf slice5_30can slice5_30can_valid (by unfold Priced;decide +kernel)
def slice5_31can:Plan:=⟨(2838492433/268435200),(129089111/12201600),2,13,8,4,9,10,0,166069915,11093596,634051137,10000000000,82954285715200,(3305623745617/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_31can_valid:Valid slice5_31can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_31can_cover:Covers 8 4 9 10 0 (2838492433/268435200) (129089111/12201600):=
  cover_leaf slice5_31can slice5_31can_valid (by unfold Priced;decide +kernel)
def slice5_32can:Plan:=⟨(129089111/12201600),(947142817/89478400),2,13,8,4,9,10,0,166058447,11099330,634051137,10000000000,82954285715200,(3305474260237/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_32can_valid:Valid slice5_32can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_32can_cover:Covers 8 4 9 10 0 (129089111/12201600) (947142817/89478400):=
  cover_leaf slice5_32can slice5_32can_valid (by unfold Priced;decide +kernel)
def slice5_33can:Plan:=⟨(947142817/89478400),(142144823/13421760),2,13,8,4,9,10,0,166046977,11105065,634051137,10000000000,82954285715200,(3305324748787/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_33can_valid:Valid slice5_33can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_33can_cover:Covers 8 4 9 10 0 (947142817/89478400) (142144823/13421760):=
  cover_leaf slice5_33can slice5_33can_valid (by unfold Priced;decide +kernel)
def slice5_34can:Plan:=⟨(142144823/13421760),(2844364469/268435200),2,13,8,4,9,10,0,166035509,11110799,634051137,10000000000,82954285715200,(3305175263407/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_34can_valid:Valid slice5_34can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_34can_cover:Covers 8 4 9 10 0 (142144823/13421760) (2844364469/268435200):=
  cover_leaf slice5_34can slice5_34can_valid (by unfold Priced;decide +kernel)
def slice5_35can:Plan:=⟨(2844364469/268435200),(474305413/44739200),2,13,8,4,9,10,0,166024039,11116534,634051137,10000000000,82954285715200,(3305025751957/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_35can_valid:Valid slice5_35can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_35can_cover:Covers 8 4 9 10 0 (2844364469/268435200) (474305413/44739200):=
  cover_leaf slice5_35can slice5_35can_valid (by unfold Priced;decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
