/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G04P00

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
def slice5_0can:Plan:=⟨(10485748/1048575),(169239977/16777200),2,9,8,4,9,10,0,143462749,10577499,722348739,10000000000,63365714355200,(2305479981169/302975020538265600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_0can_valid:Valid slice5_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_0can_cover:Covers 8 4 9 10 0 (10485748/1048575) (169239977/16777200):=
  cover_leaf slice5_0can slice5_0can_valid (by unfold Priced;decide +kernel)
def slice5_1can:Plan:=⟨(169239977/16777200),(28451331/2796200),2,7,8,4,9,10,0,131459567,10669250,772718595,100000000000,545314285713600,(15080037578701/2592813355106304000),⟨16410714286,1531250000,2669642857,0,6715909091,7854301948,0,113839286⟩⟩
theorem slice5_1can_valid:Valid slice5_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_1can_cover:Covers 8 4 9 10 0 (169239977/16777200) (28451331/2796200):=
  cover_leaf slice5_1can slice5_1can_valid (by unfold Priced;decide +kernel)
def slice5_2can:Plan:=⟨(28451331/2796200),(31171271/3050400),2,9,8,4,9,10,0,143187497,10715125,722348739,10000000000,63365714355200,(767609722261/100991673512755200),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_2can_valid:Valid slice5_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_2can_cover:Covers 8 4 9 10 0 (28451331/2796200) (31171271/3050400):=
  cover_leaf slice5_2can slice5_2can_valid (by unfold Priced;decide +kernel)
def slice5_3can:Plan:=⟨(31171271/3050400),(229078657/22369600),2,9,8,4,9,10,0,143141621,10738063,722348739,10000000000,63365714355200,(153492490531/20198334702551040),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_3can_valid:Valid slice5_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_3can_cover:Covers 8 4 9 10 0 (31171271/3050400) (229078657/22369600):=
  cover_leaf slice5_3can slice5_3can_valid (by unfold Priced;decide +kernel)
def slice5_4can:Plan:=⟨(229078657/22369600),(34435199/3355440),2,9,8,4,9,10,0,143095747,10761000,720214767,10000000000,63365714355200,(287743196051/37759995976089600),⟨1864285714,153125000,311607143,0,563169643,563169643,0,15848214⟩⟩
theorem slice5_4can_valid:Valid slice5_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_4can_cover:Covers 8 4 9 10 0 (229078657/22369600) (34435199/3355440):=
  cover_leaf slice5_4can slice5_4can_valid (by unfold Priced;decide +kernel)
def slice5_5can:Plan:=⟨(34435199/3355440),(690171989/67108800),2,9,8,4,9,10,0,143049871,10783938,720214767,100000000000,633657142854400,(230150375959/30207996780871680),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem slice5_5can_valid:Valid slice5_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_5can_cover:Covers 8 4 9 10 0 (34435199/3355440) (690171989/67108800):=
  cover_leaf slice5_5can slice5_5can_valid (by unfold Priced;decide +kernel)
def slice5_6can:Plan:=⟨(690171989/67108800),(115273333/11184800),2,9,8,4,9,10,0,143003997,10806875,720214767,100000000000,633657142854400,(2301061970033/302079967808716800),⟨18642857143,1531250000,3116071429,0,5631696429,5631696429,0,158482143⟩⟩
theorem slice5_6can_valid:Valid slice5_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_6can_cover:Covers 8 4 9 10 0 (690171989/67108800) (115273333/11184800):=
  cover_leaf slice5_6can slice5_6can_valid (by unfold Priced;decide +kernel)
def slice5_7can:Plan:=⟨(115273333/11184800),(693108007/67108800),2,12,8,4,9,10,0,160687641,10829813,654476971,100000000000,778171428568000,(24316778517911/2196060301898547200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_7can_valid:Valid slice5_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_7can_cover:Covers 8 4 9 10 0 (115273333/11184800) (693108007/67108800):=
  cover_leaf slice5_7can slice5_7can_valid (by unfold Priced;decide +kernel)
def slice5_8can:Plan:=⟨(693108007/67108800),(43411001/4194300),2,12,8,4,9,10,0,160641765,10852751,654476971,100000000000,778171428568000,(24312296868533/2196060301898547200),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_8can_valid:Valid slice5_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_8can_cover:Covers 8 4 9 10 0 (693108007/67108800) (43411001/4194300):=
  cover_leaf slice5_8can slice5_8can_valid (by unfold Priced;decide +kernel)
def slice5_9can:Plan:=⟨(43411001/4194300),(9280587/894784),2,12,8,4,9,10,0,160595891,10875688,654476971,100000000000,778171428568000,(3038476926817/274507537737318400),⟨21991071429,1531250000,3785714286,0,2968952922,2968952922,0,225446429⟩⟩
theorem slice5_9can_valid:Valid slice5_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_9can_cover:Covers 8 4 9 10 0 (43411001/4194300) (9280587/894784):=
  cover_leaf slice5_9can slice5_9can_valid (by unfold Priced;decide +kernel)
def slice5_10can:Plan:=⟨(9280587/894784),(1393556059/134217600),2,12,8,4,9,10,0,160572953,10887157,654476971,10000000000,77817142854400,(24305574589847/2196060301898547200),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_10can_valid:Valid slice5_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_10can_cover:Covers 8 4 9 10 0 (9280587/894784) (1393556059/134217600):=
  cover_leaf slice5_10can slice5_10can_valid (by unfold Priced;decide +kernel)
def slice5_11can:Plan:=⟨(1393556059/134217600),(348756017/33554400),2,12,8,4,9,10,0,160550015,10898626,654476971,10000000000,77817142854400,(12151666882579/1098030150949273600),⟨2199107143,153125000,378571429,0,296895292,296895292,0,22544643⟩⟩
theorem slice5_11can_valid:Valid slice5_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice5_11can_cover:Covers 8 4 9 10 0 (1393556059/134217600) (348756017/33554400):=
  cover_leaf slice5_11can slice5_11can_valid (by unfold Priced;decide +kernel)

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
