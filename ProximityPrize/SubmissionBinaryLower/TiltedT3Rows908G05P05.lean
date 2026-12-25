/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P04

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
def slice5_60can:Plan:=⟨(955950871/89478400),(1042988951/97612800),2,13,8,4,9,10,0,165849141,11203983,634051137,10000000000,82954285715200,(3302745956527/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_60can_valid:Valid slice5_60can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_60can_cover:Covers 8 4 9 10 0 (955950871/89478400) (1042988951/97612800):=
  cover_leaf slice5_60can slice5_60can_valid (by unfold Priced;decide +kernel)
def slice5_61can:Plan:=⟨(1042988951/97612800),(1147434647/107374080),2,13,8,4,9,10,0,165846273,11205417,634051137,10000000000,82954285715200,(3302708572147/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_61can_valid:Valid slice5_61can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_61can_cover:Covers 8 4 9 10 0 (1042988951/97612800) (1147434647/107374080):=
  cover_leaf slice5_61can slice5_61can_valid (by unfold Priced;decide +kernel)
def slice5_62can:Plan:=⟨(1147434647/107374080),(3825271493/357913600),2,13,8,4,9,10,0,165843405,11206851,634051137,10000000000,82954285715200,(3302671187767/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_62can_valid:Valid slice5_62can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_62can_cover:Covers 8 4 9 10 0 (1147434647/107374080) (3825271493/357913600):=
  cover_leaf slice5_62can slice5_62can_valid (by unfold Priced;decide +kernel)
def slice5_63can:Plan:=⟨(3825271493/357913600),(1434660311/134217600),2,13,8,4,9,10,0,165840539,11208284,634051137,10000000000,82954285715200,(3302633829457/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_63can_valid:Valid slice5_63can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_63can_cover:Covers 8 4 9 10 0 (3825271493/357913600) (1434660311/134217600):=
  cover_leaf slice5_63can slice5_63can_valid (by unfold Priced;decide +kernel)
def slice5_64can:Plan:=⟨(1434660311/134217600),(11478750497/1073740800),2,13,8,4,9,10,0,165837671,11209718,634051137,10000000000,82954285715200,(3302596445077/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_64can_valid:Valid slice5_64can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_64can_cover:Covers 8 4 9 10 0 (1434660311/134217600) (11478750497/1073740800):=
  cover_leaf slice5_64can slice5_64can_valid (by unfold Priced;decide +kernel)
def slice5_65can:Plan:=⟨(11478750497/1073740800),(1913369751/178956800),2,13,8,4,9,10,0,165834805,11211151,634051137,10000000000,82954285715200,(3302559086767/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_65can_valid:Valid slice5_65can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_65can_cover:Covers 8 4 9 10 0 (11478750497/1073740800) (1913369751/178956800):=
  cover_leaf slice5_65can slice5_65can_valid (by unfold Priced;decide +kernel)
def slice5_66can:Plan:=⟨(1913369751/178956800),(2296337303/214748160),2,13,8,4,9,10,0,165831937,11212585,634051137,10000000000,82954285715200,(3302521702387/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_66can_valid:Valid slice5_66can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_66can_cover:Covers 8 4 9 10 0 (1913369751/178956800) (2296337303/214748160):=
  cover_leaf slice5_66can slice5_66can_valid (by unfold Priced;decide +kernel)
def slice5_67can:Plan:=⟨(2296337303/214748160),(2870788631/268435200),2,13,8,4,9,10,0,165829069,11214019,634051137,10000000000,82954285715200,(3302484318007/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_67can_valid:Valid slice5_67can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_67can_cover:Covers 8 4 9 10 0 (2296337303/214748160) (2870788631/268435200):=
  cover_leaf slice5_67can slice5_67can_valid (by unfold Priced;decide +kernel)
def slice5_68can:Plan:=⟨(2870788631/268435200),(3828207511/357913600),2,13,8,4,9,10,0,165826203,11215452,634051137,10000000000,82954285715200,(3302446959697/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_68can_valid:Valid slice5_68can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_68can_cover:Covers 8 4 9 10 0 (2870788631/268435200) (3828207511/357913600):=
  cover_leaf slice5_68can slice5_68can_valid (by unfold Priced;decide +kernel)
def slice5_69can:Plan:=⟨(3828207511/357913600),(5743045271/536870400),2,13,8,4,9,10,0,165823335,11216886,634051137,10000000000,82954285715200,(3302409575317/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_69can_valid:Valid slice5_69can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_69can_cover:Covers 8 4 9 10 0 (3828207511/357913600) (5743045271/536870400):=
  cover_leaf slice5_69can slice5_69can_valid (by unfold Priced;decide +kernel)
def slice5_70can:Plan:=⟨(5743045271/536870400),(11487558551/1073740800),2,13,8,4,9,10,0,165820469,11218319,634051137,10000000000,82954285715200,(3302372217007/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_70can_valid:Valid slice5_70can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_70can_cover:Covers 8 4 9 10 0 (5743045271/536870400) (11487558551/1073740800):=
  cover_leaf slice5_70can slice5_70can_valid (by unfold Priced;decide +kernel)
def slice5_71can:Plan:=⟨(11487558551/1073740800),(107/10),2,13,8,4,9,10,0,165817601,11219753,634051137,10000000000,82954285715200,(3302334832627/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_71can_valid:Valid slice5_71can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_71can_cover:Covers 8 4 9 10 0 (11487558551/1073740800) (107/10):=
  cover_leaf slice5_71can slice5_71can_valid (by unfold Priced;decide +kernel)
theorem cover5:Covers 8 4 9 10 0 (10485748/1048575) (107/10):=(join (join (join (join (join (join slice5_0can_cover slice5_1can_cover) (join slice5_2can_cover slice5_3can_cover)) (join (join slice5_4can_cover slice5_5can_cover) (join slice5_6can_cover (join slice5_7can_cover slice5_8can_cover)))) (join (join (join slice5_9can_cover slice5_10can_cover) (join slice5_11can_cover slice5_12can_cover)) (join (join slice5_13can_cover slice5_14can_cover) (join slice5_15can_cover (join slice5_16can_cover slice5_17can_cover))))) (join (join (join (join slice5_18can_cover slice5_19can_cover) (join slice5_20can_cover slice5_21can_cover)) (join (join slice5_22can_cover slice5_23can_cover) (join slice5_24can_cover (join slice5_25can_cover slice5_26can_cover)))) (join (join (join slice5_27can_cover slice5_28can_cover) (join slice5_29can_cover slice5_30can_cover)) (join (join slice5_31can_cover slice5_32can_cover) (join slice5_33can_cover (join slice5_34can_cover slice5_35can_cover)))))) (join (join (join (join (join slice5_36can_cover slice5_37can_cover) (join slice5_38can_cover slice5_39can_cover)) (join (join slice5_40can_cover slice5_41can_cover) (join slice5_42can_cover (join slice5_43can_cover slice5_44can_cover)))) (join (join (join slice5_45can_cover slice5_46can_cover) (join slice5_47can_cover slice5_48can_cover)) (join (join slice5_49can_cover slice5_50can_cover) (join slice5_51can_cover (join slice5_52can_cover slice5_53can_cover))))) (join (join (join (join slice5_54can_cover slice5_55can_cover) (join slice5_56can_cover slice5_57can_cover)) (join (join slice5_58can_cover slice5_59can_cover) (join slice5_60can_cover (join slice5_61can_cover slice5_62can_cover)))) (join (join (join slice5_63can_cover slice5_64can_cover) (join slice5_65can_cover slice5_66can_cover)) (join (join slice5_67can_cover slice5_68can_cover) (join slice5_69can_cover (join slice5_70can_cover slice5_71can_cover)))))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
