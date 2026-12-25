/-
Source-only proof-preserving split of the published Apache-2.0 #908 TiltedT36410 source.
Original SHA256 355de9a193c43738fbf9ac03b9947c80dc204369575b46591a7fae49e6b649f7.
All mathematical data and proof obligations unchanged. This draft has not been compiled.
-/
import ProximityPrize.SubmissionBinaryLower.TiltedT3Rows908G03P00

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
def slice4_0can:Plan:=⟨(10485748/1048575),(28311521/2796200),2,5,8,4,8,10,0,119744745,10616821,833479435,10000000000,46337142854400,(6082655279867/1398346451255296000),⟨1417857143,153125000,222321429,0,1178125000,0,1247321429,6919643⟩⟩
theorem slice4_0can_valid:Valid slice4_0can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_0can_cover:Covers 8 4 8 10 0 (10485748/1048575) (28311521/2796200):=
  cover_leaf slice4_0can slice4_0can_valid (by unfold Priced;decide +kernel)
def slice4_1can:Plan:=⟨(28311521/2796200),(34183541/3355440),2,5,8,4,8,10,0,119613673,10682357,833479435,10000000000,46337142854400,(5173720381/1190082086174720),⟨1417857143,153125000,222321429,0,1247321429,0,1247321429,6919643⟩⟩
theorem slice4_1can_valid:Valid slice4_1can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_1can_cover:Covers 8 4 8 10 0 (28311521/2796200) (34183541/3355440):=
  cover_leaf slice4_1can slice4_1can_valid (by unfold Priced;decide +kernel)
def slice4_2can:Plan:=⟨(34183541/3355440),(114294663/11184800),2,9,8,4,8,10,0,143187497,10715125,722348739,100000000000,633657142854400,(767609722261/100991673512755200),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem slice4_2can_valid:Valid slice4_2can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_2can_cover:Covers 8 4 8 10 0 (34183541/3355440) (114294663/11184800):=
  cover_leaf slice4_2can slice4_2can_valid (by unfold Priced;decide +kernel)
def slice4_3can:Plan:=⟨(114294663/11184800),(42991571/4194300),2,9,8,4,8,10,0,143121961,10747893,722348739,100000000000,633657142854400,(460439604467/60595004107653120),⟨18642857143,1531250000,3116071429,0,5631696429,0,5631696429,158482143⟩⟩
theorem slice4_3can_valid:Valid slice4_3can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_3can_cover:Covers 8 4 8 10 0 (114294663/11184800) (42991571/4194300):=
  cover_leaf slice4_3can slice4_3can_valid (by unfold Priced;decide +kernel)
def slice4_4can:Plan:=⟨(42991571/4194300),(344981147/33554400),2,9,8,4,8,10,0,143056425,10780661,720214767,10000000000,63365714508800,(2301566877887/302079967808716800),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_4can_valid:Valid slice4_4can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_4can_cover:Covers 8 4 8 10 0 (42991571/4194300) (344981147/33554400):=
  cover_leaf slice4_4can slice4_4can_valid (by unfold Priced;decide +kernel)
def slice4_5can:Plan:=⟨(344981147/33554400),(691010873/67108800),2,9,8,4,8,10,0,143023657,10797045,720214767,10000000000,63365714508800,(2301251305663/302079967808716800),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_5can_valid:Valid slice4_5can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_5can_cover:Covers 8 4 8 10 0 (344981147/33554400) (691010873/67108800):=
  cover_leaf slice4_5can slice4_5can_valid (by unfold Priced;decide +kernel)
def slice4_6can:Plan:=⟨(691010873/67108800),(57671621/5592400),2,9,8,4,8,10,0,142990889,10813429,720214767,10000000000,63365714508800,(766978577813/100693322602905600),⟨1864285714,153125000,311607143,0,404687500,0,563169643,15848214⟩⟩
theorem slice4_6can_valid:Valid slice4_6can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_6can_cover:Covers 8 4 8 10 0 (691010873/67108800) (57671621/5592400):=
  cover_leaf slice4_6can slice4_6can_valid (by unfold Priced;decide +kernel)
def slice4_7can:Plan:=⟨(57671621/5592400),(63009821/6100800),2,9,8,4,8,10,0,142958121,10829813,720214767,100000000000,633657142854400,(460124032243/60415993561743360),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem slice4_7can_valid:Valid slice4_7can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_7can_cover:Covers 8 4 8 10 0 (57671621/5592400) (63009821/6100800):=
  cover_leaf slice4_7can slice4_7can_valid (by unfold Priced;decide +kernel)
def slice4_8can:Plan:=⟨(63009821/6100800),(69415661/6710880),2,9,8,4,8,10,0,142925351,10846198,720214767,100000000000,633657142854400,(76676818991/10069332260290560),⟨18642857143,1531250000,3116071429,0,4046875000,0,5631696429,158482143⟩⟩
theorem slice4_8can_valid:Valid slice4_8can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_8can_cover:Covers 8 4 8 10 0 (63009821/6100800) (69415661/6710880):=
  cover_leaf slice4_8can slice4_8can_valid (by unfold Priced;decide +kernel)
def slice4_9can:Plan:=⟨(69415661/6710880),(231735063/22369600),2,11,8,4,8,10,0,154712263,10862582,676262639,100000000000,728400000000000,(22202948231119/2269160873446604800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_9can_valid:Valid slice4_9can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_9can_cover:Covers 8 4 8 10 0 (69415661/6710880) (231735063/22369600):=
  cover_leaf slice4_9can slice4_9can_valid (by unfold Priced;decide +kernel)
def slice4_10can:Plan:=⟨(231735063/22369600),(87031721/8388600),2,11,8,4,8,10,0,154679495,10878966,674391924,100000000000,728400000000000,(22199995473871/2262883795520716800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_10can_valid:Valid slice4_10can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_10can_cover:Covers 8 4 8 10 0 (231735063/22369600) (87031721/8388600):=
  cover_leaf slice4_10can slice4_10can_valid (by unfold Priced;decide +kernel)
def slice4_11can:Plan:=⟨(87031721/8388600),(697302347/67108800),2,11,8,4,8,10,0,154646727,10895350,674391924,10000000000,72840000000000,(22197042716623/2262883795520716800),⟨2087500000,153125000,356250000,0,177232143,0,380357143,20312500⟩⟩
theorem slice4_11can_valid:Valid slice4_11can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_11can_cover:Covers 8 4 8 10 0 (87031721/8388600) (697302347/67108800):=
  cover_leaf slice4_11can slice4_11can_valid (by unfold Priced;decide +kernel)
def slice4_12can:Plan:=⟨(697302347/67108800),(116391821/11184800),2,11,8,4,8,10,0,154613959,10911734,674391924,100000000000,728400000000000,(887763598375/90515351820828672),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_12can_valid:Valid slice4_12can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_12can_cover:Covers 8 4 8 10 0 (697302347/67108800) (116391821/11184800):=
  cover_leaf slice4_12can slice4_12can_valid (by unfold Priced;decide +kernel)
def slice4_13can:Plan:=⟨(116391821/11184800),(139879901/13421760),2,12,8,4,8,10,0,160491031,10928118,654476971,10000000000,77817142854400,(12148785794353/1098030150949273600),⟨2199107143,153125000,378571429,0,71448864,0,296895292,22544643⟩⟩
theorem slice4_13can_valid:Valid slice4_13can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_13can_cover:Covers 8 4 8 10 0 (116391821/11184800) (139879901/13421760):=
  cover_leaf slice4_13can slice4_13can_valid (by unfold Priced;decide +kernel)
def slice4_14can:Plan:=⟨(139879901/13421760),(175112021/16777200),2,13,8,4,8,10,0,166368103,10944502,635704467,100000000000,829542857156800,(3309510626197/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_14can_valid:Valid slice4_14can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_14can_cover:Covers 8 4 8 10 0 (139879901/13421760) (175112021/16777200):=
  cover_leaf slice4_14can slice4_14can_valid (by unfold Priced;decide +kernel)
def slice4_15can:Plan:=⟨(175112021/16777200),(233832221/22369600),2,13,8,4,8,10,0,166335335,10960886,635704467,100000000000,829542857156800,(3309083495317/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_15can_valid:Valid slice4_15can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_15can_cover:Covers 8 4 8 10 0 (175112021/16777200) (233832221/22369600):=
  cover_leaf slice4_15can slice4_15can_valid (by unfold Priced;decide +kernel)
def slice4_16can:Plan:=⟨(233832221/22369600),(280808381/26843520),2,11,8,4,8,10,0,154499271,10969078,674391924,100000000000,728400000000000,(22183755309007/2262883795520716800),⟨20875000000,1531250000,3562500000,0,1772321429,0,3803571429,203125000⟩⟩
theorem slice4_16can_valid:Valid slice4_16can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_16can_cover:Covers 8 4 8 10 0 (233832221/22369600) (280808381/26843520):=
  cover_leaf slice4_16can slice4_16can_valid (by unfold Priced;decide +kernel)
def slice4_17can:Plan:=⟨(280808381/26843520),(351272621/33554400),2,13,8,4,8,10,0,166302567,10977270,635704467,100000000000,829542857156800,(3308656364437/266633778875596800),⟨23107142857,1531250000,4008928571,0,0,0,2477678571,247767857⟩⟩
theorem slice4_17can_valid:Valid slice4_17can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_17can_cover:Covers 8 4 8 10 0 (280808381/26843520) (351272621/33554400):=
  cover_leaf slice4_17can slice4_17can_valid (by unfold Priced;decide +kernel)
def slice4_18can:Plan:=⟨(351272621/33554400),(562665341/53687040),2,13,8,4,8,10,0,166277991,10989558,635704467,10000000000,82954285715200,(3308336016277/266633778875596800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_18can_valid:Valid slice4_18can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_18can_cover:Covers 8 4 8 10 0 (351272621/33554400) (562665341/53687040):=
  cover_leaf slice4_18can slice4_18can_valid (by unfold Priced;decide +kernel)
def slice4_19can:Plan:=⟨(562665341/53687040),(1877997821/178956800),2,13,8,4,8,10,0,166249319,11003894,634051137,10000000000,82954285715200,(3307962276757/265940322012364800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_19can_valid:Valid slice4_19can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_19can_cover:Covers 8 4 8 10 0 (562665341/53687040) (1877997821/178956800):=
  cover_leaf slice4_19can slice4_19can_valid (by unfold Priced;decide +kernel)
def slice4_20can:Plan:=⟨(1877997821/178956800),(21/2),2,13,8,4,8,10,0,166237031,11010038,634051137,10000000000,82954285715200,(3307802102677/265940322012364800),⟨2310714286,153125000,400892857,0,0,0,247767857,24776786⟩⟩
theorem slice4_20can_valid:Valid slice4_20can:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fastPoints67 _ (by decide +kernel), ?_⟩
  all_goals first | decide +kernel | (unfold Shape;decide +kernel) | (unfold Corners;decide +kernel)
theorem slice4_20can_cover:Covers 8 4 8 10 0 (1877997821/178956800) (21/2):=
  cover_leaf slice4_20can slice4_20can_valid (by unfold Priced;decide +kernel)
theorem cover4:Covers 8 4 8 10 0 (10485748/1048575) (21/2):=(join (join (join (join slice4_0can_cover slice4_1can_cover) (join slice4_2can_cover (join slice4_3can_cover slice4_4can_cover))) (join (join slice4_5can_cover slice4_6can_cover) (join slice4_7can_cover (join slice4_8can_cover slice4_9can_cover)))) (join (join (join slice4_10can_cover slice4_11can_cover) (join slice4_12can_cover (join slice4_13can_cover slice4_14can_cover))) (join (join slice4_15can_cover (join slice4_16can_cover slice4_17can_cover)) (join slice4_18can_cover (join slice4_19can_cover slice4_20can_cover)))))

end ProximityPrize.SubmissionBinaryLower.B6410TiltedT3
