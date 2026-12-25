/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P02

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
def slice5_36can:Plan:=⟨(474305413/44739200),(2847300487/268435200),2,13,8,4,9,10,0,166012571,11122268,634051137,10000000000,82954285715200,(3304876266577/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_36can_valid:Valid slice5_36can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_36can_cover:Covers 8 4 9 10 0 (474305413/44739200) (2847300487/268435200):=
  cover_leaf slice5_36can slice5_36can_valid (by unfold Priced;decide +kernel)
def slice5_37can:Plan:=⟨(2847300487/268435200),(178048031/16777200),2,13,8,4,9,10,0,166001103,11128002,634051137,10000000000,82954285715200,(3304726781197/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_37can_valid:Valid slice5_37can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_37can_cover:Covers 8 4 9 10 0 (2847300487/268435200) (178048031/16777200):=
  cover_leaf slice5_37can slice5_37can_valid (by unfold Priced;decide +kernel)
def slice5_38can:Plan:=⟨(178048031/16777200),(190015767/17895680),2,13,8,4,9,10,0,165989633,11133737,634051137,10000000000,82954285715200,(3304577269747/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_38can_valid:Valid slice5_38can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_38can_cover:Covers 8 4 9 10 0 (178048031/16777200) (190015767/17895680):=
  cover_leaf slice5_38can slice5_38can_valid (by unfold Priced;decide +kernel)
def slice5_39can:Plan:=⟨(190015767/17895680),(1425852257/134217600),2,13,8,4,9,10,0,165978165,11139471,634051137,10000000000,82954285715200,(3304427784367/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_39can_valid:Valid slice5_39can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_39can_cover:Covers 8 4 9 10 0 (190015767/17895680) (1425852257/134217600):=
  cover_leaf slice5_39can slice5_39can_valid (by unfold Priced;decide +kernel)
def slice5_40can:Plan:=⟨(1425852257/134217600),(2853172523/268435200),2,13,8,4,9,10,0,165966695,11145206,634051137,10000000000,82954285715200,(3304278272917/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_40can_valid:Valid slice5_40can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_40can_cover:Covers 8 4 9 10 0 (1425852257/134217600) (2853172523/268435200):=
  cover_leaf slice5_40can slice5_40can_valid (by unfold Priced;decide +kernel)
def slice5_41can:Plan:=⟨(2853172523/268435200),(237886711/22369600),2,13,8,4,9,10,0,165955227,11150940,634051137,10000000000,82954285715200,(3304128787537/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_41can_valid:Valid slice5_41can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_41can_cover:Covers 8 4 9 10 0 (2853172523/268435200) (237886711/22369600):=
  cover_leaf slice5_41can slice5_41can_valid (by unfold Priced;decide +kernel)
def slice5_42can:Plan:=⟨(237886711/22369600),(259646231/24403200),2,13,8,4,9,10,0,165943759,11156674,634051137,100000000000,829542857152000,(3303979302157/265940322012364800),⟨23107142857,1531250000,4008928571,0,2477678571,2477678571,0,247767857⟩⟩
theorem slice5_42can_valid:Valid slice5_42can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_42can_cover:Covers 8 4 9 10 0 (237886711/22369600) (259646231/24403200):=
  cover_leaf slice5_42can slice5_42can_valid (by unfold Priced;decide +kernel)
def slice5_43can:Plan:=⟨(259646231/24403200),(1904561697/178956800),2,13,8,4,9,10,0,165938023,11159542,634051137,10000000000,82954285715200,(3303904533397/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_43can_valid:Valid slice5_43can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_43can_cover:Covers 8 4 9 10 0 (259646231/24403200) (1904561697/178956800):=
  cover_leaf slice5_43can slice5_43can_valid (by unfold Priced;decide +kernel)
def slice5_44can:Plan:=⟨(1904561697/178956800),(57151531/5368704),2,13,8,4,9,10,0,165932289,11162409,634051137,10000000000,82954285715200,(3303829790707/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_44can_valid:Valid slice5_44can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_44can_cover:Covers 8 4 9 10 0 (1904561697/178956800) (57151531/5368704):=
  cover_leaf slice5_44can slice5_44can_valid (by unfold Priced;decide +kernel)
def slice5_45can:Plan:=⟨(57151531/5368704),(5716621109/536870400),2,13,8,4,9,10,0,165926555,11165276,634051137,10000000000,82954285715200,(3303755048017/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_45can_valid:Valid slice5_45can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_45can_cover:Covers 8 4 9 10 0 (57151531/5368704) (5716621109/536870400):=
  cover_leaf slice5_45can slice5_45can_valid (by unfold Priced;decide +kernel)
def slice5_46can:Plan:=⟨(5716621109/536870400),(953014853/89478400),2,13,8,4,9,10,0,165920821,11168143,634051137,10000000000,82954285715200,(3303680305327/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_46can_valid:Valid slice5_46can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_46can_cover:Covers 8 4 9 10 0 (5716621109/536870400) (953014853/89478400):=
  cover_leaf slice5_46can slice5_46can_valid (by unfold Priced;decide +kernel)
def slice5_47can:Plan:=⟨(953014853/89478400),(5719557127/536870400),2,13,8,4,9,10,0,165915085,11171011,634051137,10000000000,82954285715200,(3303605536567/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_47can_valid:Valid slice5_47can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_47can_cover:Covers 8 4 9 10 0 (953014853/89478400) (5719557127/536870400):=
  cover_leaf slice5_47can slice5_47can_valid (by unfold Priced;decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
