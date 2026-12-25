/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G05P03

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
def slice5_48can:Plan:=⟨(5719557127/536870400),(357564071/33554400),2,13,8,4,9,10,0,165909351,11173878,634051137,10000000000,82954285715200,(3303530793877/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_48can_valid:Valid slice5_48can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_48can_cover:Covers 8 4 9 10 0 (5719557127/536870400) (357564071/33554400):=
  cover_leaf slice5_48can slice5_48can_valid (by unfold Priced;decide +kernel)
def slice5_49can:Plan:=⟨(357564071/33554400),(381499543/35791360),2,13,8,4,9,10,0,165903617,11176745,634051137,10000000000,82954285715200,(3303456051187/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_49can_valid:Valid slice5_49can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_49can_cover:Covers 8 4 9 10 0 (357564071/33554400) (381499543/35791360):=
  cover_leaf slice5_49can slice5_49can_valid (by unfold Priced;decide +kernel)
def slice5_50can:Plan:=⟨(381499543/35791360),(2861980577/268435200),2,13,8,4,9,10,0,165897883,11179612,634051137,10000000000,82954285715200,(3303381308497/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_50can_valid:Valid slice5_50can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_50can_cover:Covers 8 4 9 10 0 (381499543/35791360) (2861980577/268435200):=
  cover_leaf slice5_50can slice5_50can_valid (by unfold Priced;decide +kernel)
def slice5_51can:Plan:=⟨(2861980577/268435200),(5725429163/536870400),2,13,8,4,9,10,0,165892149,11182479,634051137,10000000000,82954285715200,(3303306565807/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_51can_valid:Valid slice5_51can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_51can_cover:Covers 8 4 9 10 0 (2861980577/268435200) (5725429163/536870400):=
  cover_leaf slice5_51can slice5_51can_valid (by unfold Priced;decide +kernel)
def slice5_52can:Plan:=⟨(5725429163/536870400),(477241431/44739200),2,13,8,4,9,10,0,165886413,11185347,634051137,10000000000,82954285715200,(3303231797047/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_52can_valid:Valid slice5_52can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_52can_cover:Covers 8 4 9 10 0 (5725429163/536870400) (477241431/44739200):=
  cover_leaf slice5_52can slice5_52can_valid (by unfold Priced;decide +kernel)
def slice5_53can:Plan:=⟨(477241431/44739200),(520760471/48806400),2,13,8,4,9,10,0,165880679,11188214,634051137,10000000000,82954285715200,(3303157054357/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_53can_valid:Valid slice5_53can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_53can_cover:Covers 8 4 9 10 0 (477241431/44739200) (520760471/48806400):=
  cover_leaf slice5_53can slice5_53can_valid (by unfold Priced;decide +kernel)
def slice5_54can:Plan:=⟨(520760471/48806400),(572983319/53687040),2,13,8,4,9,10,0,165874945,11191081,634051137,10000000000,82954285715200,(3303082311667/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_54can_valid:Valid slice5_54can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_54can_cover:Covers 8 4 9 10 0 (520760471/48806400) (572983319/53687040):=
  cover_leaf slice5_54can slice5_54can_valid (by unfold Priced;decide +kernel)
def slice5_55can:Plan:=⟨(572983319/53687040),(1910433733/178956800),2,13,8,4,9,10,0,165869211,11193948,634051137,10000000000,82954285715200,(3303007568977/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_55can_valid:Valid slice5_55can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_55can_cover:Covers 8 4 9 10 0 (572983319/53687040) (1910433733/178956800):=
  cover_leaf slice5_55can slice5_55can_valid (by unfold Priced;decide +kernel)
def slice5_56can:Plan:=⟨(1910433733/178956800),(716596151/67108800),2,13,8,4,9,10,0,165863477,11196815,634051137,10000000000,82954285715200,(3302932826287/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_56can_valid:Valid slice5_56can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_56can_cover:Covers 8 4 9 10 0 (1910433733/178956800) (716596151/67108800):=
  cover_leaf slice5_56can slice5_56can_valid (by unfold Priced;decide +kernel)
def slice5_57can:Plan:=⟨(716596151/67108800),(5734237217/536870400),2,13,8,4,9,10,0,165857741,11199683,634051137,10000000000,82954285715200,(3302858057527/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_57can_valid:Valid slice5_57can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_57can_cover:Covers 8 4 9 10 0 (716596151/67108800) (5734237217/536870400):=
  cover_leaf slice5_57can slice5_57can_valid (by unfold Priced;decide +kernel)
def slice5_58can:Plan:=⟨(5734237217/536870400),(11469942443/1073740800),2,13,8,4,9,10,0,165854875,11201116,634051137,10000000000,82954285715200,(3302820699217/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_58can_valid:Valid slice5_58can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_58can_cover:Covers 8 4 9 10 0 (5734237217/536870400) (11469942443/1073740800):=
  cover_leaf slice5_58can slice5_58can_valid (by unfold Priced;decide +kernel)
def slice5_59can:Plan:=⟨(11469942443/1073740800),(955950871/89478400),2,13,8,4,9,10,0,165852007,11202550,634051137,10000000000,82954285715200,(3302783314837/265940322012364800),⟨2310714286,153125000,400892857,0,247767857,247767857,0,24776786⟩⟩
theorem slice5_59can_valid:Valid slice5_59can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_59can_cover:Covers 8 4 9 10 0 (11469942443/1073740800) (955950871/89478400):=
  cover_leaf slice5_59can slice5_59can_valid (by unfold Priced;decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
