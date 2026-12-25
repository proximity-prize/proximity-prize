import ProximityPrize.SubmissionLower.Sky081
set_option autoImplicit false
set_option Elab.async true
/- QuartzRoundSet1 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Deck
open Module Axis Axis.Flank Alternate Pulse
variable {P Q : Panel} {A D : I → Frame} {q : I → ℕ} {E S h u μ ν : ℕ} {d : Plan}
open Congruence Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K} {s n o : ℕ}
variable {m : Bool}
namespace Adjust
namespace Round
def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,197,64,53,143,74719,1273,53181,1143,45192,26753,1329200,⟨429977,565805,1341311,1144244,881269,1295295⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨382992,0,-135828,-96885,-151051,224028,16957,-31308,26285399838⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1092792⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,580999392⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71262467⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨382992,0,-135828,-96885,-151051,224028,16957,-31308,26285399838⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1092792⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-288,0,0,-1620,0,580999392⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71262467⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r3 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,227,75,12,104,40513,1273,53181,1143,45192,30653,1894242,⟨666133,649805,1256891,1478681,1414471,922731⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨404733,0,16328,182673,126808,-48212,7219,2904,-11554611878⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-981006⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,55297515⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71150681⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨404733,0,16328,182673,126808,-48212,7219,2904,-11554611878⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,33,-14,-11,-7,-2,-981006⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-210,0,0,-390,0,55297515⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-33,14,10,7,2,71150681⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,213,65,55,114,56475,1273,53181,1143,45192,28833,1464759,⟨644384,629616,1420273,1352863,1196460,1283810⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨409386,0,14768,170576,126719,-46014,-9744,12238,-10615834752⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-805062⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,363686120⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70974737⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨409386,0,14768,170576,126719,-46014,-9744,12238,-10615834752⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨65,0,0,31,2,-11,2,-5,-805062⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-230,0,0,-2072,0,363686120⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70974737⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,202,35,84,194,29872,1639,77000,1491,66710,31387,706104,⟨650801,853409,1501991,1517169,1547350,1678659⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨392441,0,-202608,-161568,-224264,299691,15178,-61568,41199699554⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-309152⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,495095250⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69299188⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨392441,0,-202608,-161568,-224264,299691,15178,-61568,41199699554⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-309152⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-390,0,0,-1700,0,495095250⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69299188⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r6 : Round := ⟨⟨90,21,65,1,21,20,6,21,6⟩,false,155,129,10,88,81593,1771,88550,1617,77231,25487,3125100,⟨547316,694925,1317149,1329056,1023916,1104851⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨162723,0,-147609,-98904,-158100,223531,11907,-26191,29167105813⟩ v ∨
    Row.Holds ⟨129,0,0,21,-15,-2,0,-13,-725367⟩ v ∨
    Row.Holds ⟨0,0,0,-178,0,0,-275,0,79877589⟩ v ∨
    Row.Holds ⟨-129,0,0,-21,15,1,0,13,68928977⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨162723,0,-147609,-98904,-158100,223531,11907,-26191,29167105813⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨129,0,0,21,-15,-2,0,-13,-725367⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-178,0,0,-275,0,79877589⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-129,0,0,-21,15,1,0,13,68928977⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,156,129,31,71,80239,1771,88550,1617,77231,25641,3144195,⟨550655,699230,1456950,1284168,1083196,1111787⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨163494,0,-148575,-97759,-160952,224994,6705,-29797,29345688364⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-725961⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,184866048⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68929571⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨163494,0,-148575,-97759,-160952,224994,6705,-29797,29345688364⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-725961⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-144,0,0,-960,0,184866048⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68929571⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r8 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,154,45,31,7,61335,2052,109720,1886,96623,27450,795501,⟨671179,814837,1451384,1455269,1347781,1503729⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨439749,0,-143658,-63982,-130810,206208,3885,-29762,27338438565⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-596470⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-800,0,15701248⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68013654⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨439749,0,-143658,-63982,-130810,206208,3885,-29762,27338438565⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨45,0,0,21,-3,-4,0,-5,-596470⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-16,0,0,-800,0,15701248⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-45,0,0,-21,3,3,0,5,68013654⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r9 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,140,39,65,18,62709,2327,131326,2150,116525,26930,649950,⟨621350,812475,1510103,1577268,1266999,1209425⟩⟩
theorem sound9 : r9.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r9.by_tests (by decide +kernel)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨400320,0,-191125,-145403,-224617,298850,13305,-39821,38413698465⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-928995⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,78634578⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67690824⟩ v := by
  have hh := r9.omitted v hc h sound9 rfl
  unfold Conflict at hh
  rw [show r9.margin = ⟨400320,0,-191125,-145403,-224617,298850,13305,-39821,38413698465⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-928995⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.lossRow = ⟨0,0,0,-38,0,0,-1650,0,78634578⟩ by
        decide +kernel,
      show r9.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67690824⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r10 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,123,36,63,57,93379,2275,129025,2100,114400,23625,501966,⟨662791,719587,1334456,1291514,1253737,1312818⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨348534,0,-56796,65948,2321,67200,-19317,-9473,6858389121⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-795300⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,346615424⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67426058⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨348534,0,-56796,65948,2321,67200,-19317,-9473,6858389121⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨36,0,0,27,1,-9,1,-2,-795300⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-116,0,0,-2048,0,346615424⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67426058⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,115,36,88,53,105704,2275,129025,2100,114400,22225,470142,⟨623167,675419,1303612,1280821,1176449,1231018⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨329958,0,-52252,61348,5353,61600,-22791,-6753,6150064227⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-796170⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,508003812⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67426928⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨329958,0,-52252,61348,5353,61600,-22791,-6753,6150064227⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨36,0,0,30,-2,-9,0,-5,-796170⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-108,0,0,-3026,0,508003812⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-36,0,0,-30,2,8,0,5,67426928⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,121,76,52,41,91021,2353,133978,2175,118975,23713,1321196,⟨595146,772146,1332864,1338480,1134449,1462936⟩⟩
theorem sound12 : r12.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r12.by_tests (by decide +kernel)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨480992,0,-177000,-139500,-195595,261000,5616,-33099,36103353045⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-346183⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,202608294⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66976941⟩ v := by
  have hh := r12.omitted v hc h sound12 rfl
  unfold Conflict at hh
  rw [show r12.margin = ⟨480992,0,-177000,-139500,-195595,261000,5616,-33099,36103353045⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-346183⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.lossRow = ⟨0,0,0,-84,0,0,-1166,0,202608294⟩ by
        decide +kernel,
      show r12.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66976941⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,135,36,42,32,69078,2353,133978,2175,118975,26205,568860,⟨734569,802475,1484766,1414490,1400355,1470052⟩⟩
theorem sound13 : r13.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r13.by_tests (by decide +kernel)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨374520,0,-67906,69315,-3152,81810,-17866,-12070,8706587034⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-794012⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,98018844⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67424770⟩ v := by
  have hh := r13.omitted v hc h sound13 rfl
  unfold Conflict at hh
  rw [show r13.margin = ⟨374520,0,-67906,69315,-3152,81810,-17866,-12070,8706587034⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.floorRow = ⟨36,0,0,26,2,-9,2,-1,-794012⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.lossRow = ⟨0,0,0,-66,0,0,-1376,0,98018844⟩ by
        decide +kernel,
      show r13.ceilingRow = ⟨-36,0,0,-26,-2,8,-2,1,67424770⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,126,68,36,14,80496,2405,139360,2225,123950,24905,1185496,⟨617776,802151,1485198,1494063,1179345,1328140⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨508044,0,-184375,-144002,-207652,278125,8865,-33952,37481227311⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-607751⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,44674170⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66976367⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨508044,0,-184375,-144002,-207652,278125,8865,-33952,37481227311⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨68,0,0,22,-15,-1,0,-14,-607751⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-30,0,0,-962,0,44674170⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-68,0,0,-22,15,0,0,14,66976367⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,137,17,26,26,57122,2484,144495,2301,128700,27372,244171,⟨648964,848748,1673205,1629162,1259258,1633900⟩⟩
theorem sound15 : r15.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r15.by_tests (by decide +kernel)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨221153,0,-199784,-150858,-223714,312936,10701,-40676,40158907195⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-964793⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,41640480⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67333409⟩ v := by
  have hh := r15.omitted v hc h sound15 rfl
  unfold Conflict at hh
  rw [show r15.margin = ⟨221153,0,-199784,-150858,-223714,312936,10701,-40676,40158907195⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-964793⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.lossRow = ⟨0,0,0,-54,0,0,-783,0,41640480⟩ by
        decide +kernel,
      show r15.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67333409⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r16 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,150,87,11,74,40894,2431,142090,2250,126475,29400,1943850,⟨694225,906550,1784667,1680132,1313658,1743768⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨613950,0,-212325,-156182,-240036,335250,13065,-45126,42573558525⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1096689⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,36802800⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67334234⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨613950,0,-212325,-156182,-240036,335250,13065,-45126,42573558525⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨87,0,0,21,-6,-1,4,-14,-1096689⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-150,0,0,-348,0,36802800⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-87,0,0,-21,6,0,-4,14,67334234⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,150,87,23,99,40894,2431,142090,2250,126475,29400,1943850,⟨694225,906550,1814883,1680132,1403805,1743768⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42542776725⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1097736⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,98140800⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67335281⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42542776725⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1097736⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-200,0,0,-720,0,98140800⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67335281⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r18 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,157,87,23,97,29735,2431,142090,2250,126475,30667,2030496,⟨724542,946842,1893682,1754668,1466637,1822175⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨637533,0,-222300,-163819,-251509,351000,14321,-49306,44573908079⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1097684⟩ v ∨
    Row.Holds ⟨0,0,0,-196,0,0,-720,0,69932016⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67335229⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨637533,0,-222300,-163819,-251509,351000,14321,-49306,44573908079⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1097684⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-196,0,0,-720,0,69932016⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67335229⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,150,87,6,42,40894,2431,142090,2250,126475,29400,1943850,⟨694225,906550,1814883,1680132,1434390,1743768⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨613950,0,-212325,-156182,-240036,335250,12249,-48258,42599342325⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1095812⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,12308492⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67333357⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨613950,0,-212325,-156182,-240036,335250,12249,-48258,42599342325⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨87,0,0,21,-6,-1,5,-10,-1095812⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-86,0,0,-210,0,12308492⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-87,0,0,-21,6,0,-5,10,67333357⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r20 : Round := ⟨⟨105,25,71,0,27,21,8,27,15⟩,false,153,87,20,74,36112,2431,142090,2250,126475,29943,1980984,⟨707218,923818,1879592,1712076,1369152,1777371⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨624057,0,-216600,-159455,-244953,342000,12142,-46335,43431562017⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,6,-13,-1097102⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-651,0,56873250⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-6,13,67334647⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨624057,0,-216600,-159455,-244953,342000,12142,-46335,43431562017⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨87,0,0,21,-6,-1,6,-13,-1097102⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-150,0,0,-651,0,56873250⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-87,0,0,-21,6,0,-6,13,67334647⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r21 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,129,29,15,28,73000,2457,144846,2275,129025,25753,418990,⟨631354,820154,1572542,1503062,1259140,1787830⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨327847,0,-188800,-142095,-207509,291200,7779,-39361,38148790363⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-869825⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,33871072⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66976299⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨327847,0,-188800,-142095,-207509,291200,7779,-39361,38148790363⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨29,0,0,21,3,-1,3,-11,-869825⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-58,0,0,-448,0,33871072⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-29,0,0,-21,-3,0,-3,11,66976299⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
