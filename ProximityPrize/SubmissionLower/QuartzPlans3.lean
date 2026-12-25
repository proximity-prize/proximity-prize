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
def r160 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,139,24,13,18,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1637350,1765399,1295633,1827016⟩⟩
theorem sound160 : r160.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r160.by_tests (by decide +kernel)
theorem miss160 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14457,-41398,42147911105⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1129521⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,7453852⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66973853⟩ v := by
  have hh := r160.omitted v hc h sound160 rfl
  unfold Conflict at hh
  rw [show r160.margin = ⟨309132,0,-209898,-157384,-232005,331890,14457,-41398,42147911105⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r160.floorRow = ⟨24,0,0,25,-6,-1,-4,-18,-1129521⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r160.lossRow = ⟨0,0,0,-38,0,0,-350,0,7453852⟩ by
        decide +kernel,
      show r160.ceilingRow = ⟨-24,0,0,-25,6,0,4,18,66973853⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r161 : Round := ⟨⟨108,26,73,0,22,25,7,22,19⟩,false,129,24,10,17,44499,2592,155997,2405,139360,26528,346020,⟨642177,836865,1553781,1645639,1206533,1701096⟩⟩
theorem sound161 : r161.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r161.by_tests (by decide +kernel)
theorem miss161 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨290652,0,-194688,-145574,-214625,307840,12274,-38398,39044366557⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-3,-18,-1129442⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-286,0,8810406⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,3,18,66973774⟩ v := by
  have hh := r161.omitted v hc h sound161 rfl
  unfold Conflict at hh
  rw [show r161.margin = ⟨290652,0,-194688,-145574,-214625,307840,12274,-38398,39044366557⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r161.floorRow = ⟨24,0,0,25,-6,-1,-3,-18,-1129442⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r161.lossRow = ⟨0,0,0,-36,0,0,-286,0,8810406⟩ by
        decide +kernel,
      show r161.ceilingRow = ⟨-24,0,0,-25,6,0,3,18,66973774⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r162 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,127,65,8,19,39294,2730,167664,2538,150192,26922,1194438,⟨672630,876750,1558571,1675848,1341436,1635962⟩⟩
theorem sound162 : r162.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r162.by_tests (by decide +kernel)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555492,0,-204120,-152970,-229334,319788,9589,-42496,41109706532⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1034632⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,7072560⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66616822⟩ v := by
  have hh := r162.omitted v hc h sound162 rfl
  unfold Conflict at hh
  rw [show r162.margin = ⟨555492,0,-204120,-152970,-229334,319788,9589,-42496,41109706532⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r162.floorRow = ⟨65,0,0,24,-10,-1,-4,-14,-1034632⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r162.lossRow = ⟨0,0,0,-40,0,0,-216,0,7072560⟩ by
        decide +kernel,
      show r162.ceilingRow = ⟨-65,0,0,-24,10,0,4,14,66616822⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r163 : Round := ⟨⟨110,25,75,0,20,24,11,20,14⟩,false,130,65,8,8,45879,2561,156130,2375,139475,26555,1151625,⟨664775,861500,1528770,1646171,1340950,1599569⟩⟩
theorem sound163 : r163.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r163.by_tests (by decide +kernel)
theorem miss163 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨574450,0,-196725,-147351,-218948,306375,11181,-39994,39686363415⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-13,-1034412⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-216,0,3716037⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,13,66616602⟩ v := by
  have hh := r163.omitted v hc h sound163 rfl
  unfold Conflict at hh
  rw [show r163.margin = ⟨574450,0,-196725,-147351,-218948,306375,11181,-39994,39686363415⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r163.floorRow = ⟨65,0,0,24,-10,-1,-4,-13,-1034412⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r163.lossRow = ⟨0,0,0,-18,0,0,-216,0,3716037⟩ by
        decide +kernel,
      show r163.ceilingRow = ⟨-65,0,0,-24,10,0,4,13,66616602⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r164 : Round := ⟨⟨127,30,87,0,23,27,16,23,25⟩,false,93,127,36,9,63283,3503,247473,3285,224720,23559,2385264,⟨679964,874544,1558269,1654160,1437606,1817331⟩⟩
theorem sound164 : r164.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r164.by_tests (by decide +kernel)
theorem miss164 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨606729,0,-194580,-143523,-210289,302220,1655,-42595,39124548274⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,-4,-11,-1122046⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-999,0,23413970⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,4,11,64476029⟩ v := by
  have hh := r164.omitted v hc h sound164 rfl
  unfold Conflict at hh
  rw [show r164.margin = ⟨606729,0,-194580,-143523,-210289,302220,1655,-42595,39124548274⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r164.floorRow = ⟨127,0,0,27,-2,-1,-4,-11,-1122046⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r164.lossRow = ⟨0,0,0,-20,0,0,-999,0,23413970⟩ by
        decide +kernel,
      show r164.ceilingRow = ⟨-127,0,0,-27,2,0,4,11,64476029⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r165 : Round := ⟨⟨126,30,87,0,19,26,10,19,25⟩,false,93,127,11,10,64378,3472,243536,3255,221030,23436,2385264,⟨679964,874544,1463368,1628786,1291934,1815887⟩⟩
theorem sound165 : r165.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r165.by_tests (by decide +kernel)
theorem miss165 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨591108,0,-194580,-144906,-210537,299460,1366,-38124,39279035440⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-7,-16,-990272⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-276,0,8497632⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,7,16,64475326⟩ v := by
  have hh := r165.omitted v hc h sound165 rfl
  unfold Conflict at hh
  rw [show r165.margin = ⟨591108,0,-194580,-144906,-210537,299460,1366,-38124,39279035440⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r165.floorRow = ⟨127,0,0,26,-1,-1,-7,-16,-990272⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r165.lossRow = ⟨0,0,0,-22,0,0,-276,0,8497632⟩ by
        decide +kernel,
      show r165.ceilingRow = ⟨-127,0,0,-26,1,0,7,16,64475326⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r166 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,122,29,15,28,64221,2457,144846,2275,129025,24479,396695,⟨599672,778147,1493701,1426209,1194110,1695374⟩⟩
theorem sound166 : r166.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r166.by_tests (by decide +kernel)
theorem miss166 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨313196,0,-178475,-134003,-195728,275275,5945,-37170,36080160877⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-867708⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,29797616⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66974182⟩ v := by
  have hh := r166.omitted v hc h sound166 rfl
  unfold Conflict at hh
  rw [show r166.margin = ⟨313196,0,-178475,-134003,-195728,275275,5945,-37170,36080160877⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r166.floorRow = ⟨29,0,0,21,3,-1,3,-11,-867708⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r166.lossRow = ⟨0,0,0,-58,0,0,-448,0,29797616⟩ by
        decide +kernel,
      show r166.ceilingRow = ⟨-29,0,0,-21,-3,0,-3,11,66974182⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r167 : Round := ⟨⟨106,26,73,0,25,21,10,25,24⟩,false,122,29,23,28,58666,2538,150192,2353,133978,24923,410440,⟨609984,794025,1550669,1455708,1220705,1733057⟩⟩
theorem sound167 : r167.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r167.by_tests (by decide +kernel)
theorem miss167 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨312327,0,-184041,-138300,-202580,284713,4731,-39150,37169006415⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,4,-11,-867951⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-696,0,40830144⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-4,11,66974425⟩ v := by
  have hh := r167.omitted v hc h sound167 rfl
  unfold Conflict at hh
  rw [show r167.margin = ⟨312327,0,-184041,-138300,-202580,284713,4731,-39150,37169006415⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r167.floorRow = ⟨29,0,0,21,3,-1,4,-11,-867951⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r167.lossRow = ⟨0,0,0,-58,0,0,-696,0,40830144⟩ by
        decide +kernel,
      show r167.ceilingRow = ⟨-29,0,0,-21,-3,0,-4,11,66974425⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r168 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,106,75,30,146,60621,3066,206808,2862,186642,24486,1212540,⟨729813,933933,1135218,2147272,1374427,3169530⟩⟩
theorem sound168 : r168.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r168.by_tests (by decide +kernel)
theorem miss168 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨623910,0,-204120,-209413,-165248,300510,8128,13779,41688281690⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-467792⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,276240783⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64477130⟩ v := by
  have hh := r168.omitted v hc h sound168 rfl
  unfold Conflict at hh
  rw [show r168.margin = ⟨623910,0,-204120,-209413,-165248,300510,8128,13779,41688281690⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r168.floorRow = ⟨75,0,0,41,35,-1,-41,-31,-467792⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r168.lossRow = ⟨0,0,0,-294,0,0,-124,0,276240783⟩ by
        decide +kernel,
      show r168.ceilingRow = ⟨-75,0,0,-41,-35,0,41,31,64477130⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r169 : Round := ⟨⟨123,24,103,5,0,14,0,20,18⟩,true,102,11,119,1000200,82184,2800,188350,2604,169336,22596,100428,⟨753178,865816,1329589,1627294,1329589,1388128⟩⟩
theorem sound169 : r169.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r169.by_tests (by decide +kernel)
theorem miss169 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨148128,0,-112638,6786,-122370,150024,-18639,-18639,20046248124⟩ v ∨
    Row.Holds ⟨11,0,0,34,-16,-6,-14,-14,-366849⟩ v ∨
    Row.Holds ⟨0,0,0,-2000402,0,0,-480,0,9863822229840⟩ v ∨
    Row.Holds ⟨-11,0,0,-34,16,5,14,14,64245116⟩ v := by
  have hh := r169.omitted v hc h sound169 rfl
  unfold Conflict at hh
  rw [show r169.margin = ⟨148128,0,-112638,6786,-122370,150024,-18639,-18639,20046248124⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r169.floorRow = ⟨11,0,0,34,-16,-6,-14,-14,-366849⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r169.lossRow = ⟨0,0,0,-2000402,0,0,-480,0,9863822229840⟩ by
        decide +kernel,
      show r169.ceilingRow = ⟨-11,0,0,-34,16,5,14,14,64245116⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r170 : Round := ⟨⟨122,26,103,5,0,15,2,20,18⟩,true,108,11,101,1000175,62400,2970,199656,2769,179946,24477,114560,⟨817998,949350,1462612,1809452,1511656,1535334⟩⟩
theorem sound170 : r170.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r170.by_tests (by decide +kernel)
theorem miss170 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨154687,0,-131352,-3407,-141991,173898,-20315,-20405,23953053629⟩ v ∨
    Row.Holds ⟨11,0,0,35,-17,-6,-15,-13,-235267⟩ v ∨
    Row.Holds ⟨0,0,0,-2000352,0,0,-408,0,6365716168896⟩ v ∨
    Row.Holds ⟨-11,0,0,-35,17,5,15,13,64244605⟩ v := by
  have hh := r170.omitted v hc h sound170 rfl
  unfold Conflict at hh
  rw [show r170.margin = ⟨154687,0,-131352,-3407,-141991,173898,-20315,-20405,23953053629⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r170.floorRow = ⟨11,0,0,35,-17,-6,-15,-13,-235267⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r170.lossRow = ⟨0,0,0,-2000352,0,0,-408,0,6365716168896⟩ by
        decide +kernel,
      show r170.ceilingRow = ⟨-11,0,0,-35,17,5,15,13,64244605⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r171 : Round := ⟨⟨119,26,95,3,0,16,10,12,14⟩,true,111,66,148,1000200,60742,2889,189855,2691,170820,24669,1040787,⟨778187,938982,1326765,1694979,1578245,1527282⟩⟩
theorem sound171 : r171.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r171.by_tests (by decide +kernel)
theorem miss171 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨587367,0,-160795,-65265,-177669,222003,-26490,-31280,31172231283⟩ v ∨
    Row.Holds ⟨66,0,0,28,-14,-4,-16,-6,-221695⟩ v ∨
    Row.Holds ⟨0,0,0,-2000402,0,0,-596,0,9052079102260⟩ v ∨
    Row.Holds ⟨-66,0,0,-28,14,3,16,6,64624246⟩ v := by
  have hh := r171.omitted v hc h sound171 rfl
  unfold Conflict at hh
  rw [show r171.margin = ⟨587367,0,-160795,-65265,-177669,222003,-26490,-31280,31172231283⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r171.floorRow = ⟨66,0,0,28,-14,-4,-16,-6,-221695⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r171.lossRow = ⟨0,0,0,-2000402,0,0,-596,0,9052079102260⟩ by
        decide +kernel,
      show r171.ceilingRow = ⟨-66,0,0,-28,14,3,16,6,64624246⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r172 : Round := ⟨⟨118,27,95,3,0,17,8,12,14⟩,true,128,66,82,1000200,26566,2954,193312,2754,174060,28354,1227387,⟨899244,1092630,1548271,2000649,1779299,1787801⟩⟩
theorem sound172 : r172.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r172.by_tests (by decide +kernel)
theorem miss172 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨643977,0,-193386,-85753,-212462,264696,-29640,-33836,37847589780⟩ v ∨
    Row.Holds ⟨66,0,0,29,-15,-4,-17,-9,-88858⟩ v ∨
    Row.Holds ⟨0,0,0,-2000402,0,0,-332,0,2205255167212⟩ v ∨
    Row.Holds ⟨-66,0,0,-29,15,3,17,9,64622480⟩ v := by
  have hh := r172.omitted v hc h sound172 rfl
  unfold Conflict at hh
  rw [show r172.margin = ⟨643977,0,-193386,-85753,-212462,264696,-29640,-33836,37847589780⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r172.floorRow = ⟨66,0,0,29,-15,-4,-17,-9,-88858⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r172.lossRow = ⟨0,0,0,-2000402,0,0,-332,0,2205255167212⟩ by
        decide +kernel,
      show r172.ceilingRow = ⟨-66,0,0,-29,15,3,17,9,64622480⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r173 : Round := ⟨⟨122,29,103,5,0,15,4,20,22⟩,true,114,11,83,1000200,34997,3255,221030,3045,199955,26985,133964,⟨897914,1054583,1631190,2011599,1740674,1828471⟩⟩
theorem sound173 : r173.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r173.by_tests (by decide +kernel)
theorem miss173 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨162871,0,-156669,-12541,-167677,209160,-24366,-25910,29077894294⟩ v ∨
    Row.Holds ⟨11,0,0,35,-13,-6,-15,-11,-234637⟩ v ∨
    Row.Holds ⟨0,0,0,-2000402,0,0,-336,0,2940170855580⟩ v ∨
    Row.Holds ⟨-11,0,0,-35,13,5,15,11,64243975⟩ v := by
  have hh := r173.omitted v hc h sound173 rfl
  unfold Conflict at hh
  rw [show r173.margin = ⟨162871,0,-156669,-12541,-167677,209160,-24366,-25910,29077894294⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r173.floorRow = ⟨11,0,0,35,-13,-6,-15,-11,-234637⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r173.lossRow = ⟨0,0,0,-2000402,0,0,-336,0,2940170855580⟩ by
        decide +kernel,
      show r173.ceilingRow = ⟨-11,0,0,-35,13,5,15,11,64243975⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r174 : Round := ⟨⟨118,26,94,3,0,16,5,12,10⟩,true,122,66,91,1000175,42860,2862,186642,2665,167830,26699,1138896,⟨831729,1006509,1426697,1825103,1560344,1541389⟩⟩
theorem sound174 : r174.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r174.by_tests (by decide +kernel)
theorem miss174 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨623238,0,-174780,-71022,-196868,242368,-28778,-28930,34010924710⟩ v ∨
    Row.Holds ⟨66,0,0,28,-18,-4,-16,-11,-267478⟩ v ∨
    Row.Holds ⟨0,0,0,-2000352,0,0,-368,0,3943629956736⟩ v ∨
    Row.Holds ⟨-66,0,0,-28,18,3,16,11,64801100⟩ v := by
  have hh := r174.omitted v hc h sound174 rfl
  unfold Conflict at hh
  rw [show r174.margin = ⟨623238,0,-174780,-71022,-196868,242368,-28778,-28930,34010924710⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r174.floorRow = ⟨66,0,0,28,-18,-4,-16,-11,-267478⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r174.lossRow = ⟨0,0,0,-2000352,0,0,-368,0,3943629956736⟩ by
        decide +kernel,
      show r174.ceilingRow = ⟨-66,0,0,-28,18,3,16,11,64801100⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r175 : Round := ⟨⟨123,30,104,5,0,9,0,20,22⟩,true,126,11,58,1000200,5365,3379,231911,3165,210140,30129,152796,⟨1014910,1198475,1851480,2099315,1851480,2080621⟩⟩
theorem sound175 : r175.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r175.by_tests (by decide +kernel)
theorem miss175 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨178623,0,-183565,-27099,-192209,244980,-23326,-23326,34402786196⟩ v ∨
    Row.Holds ⟨11,0,0,29,-7,-6,-9,-9,-186035⟩ v ∨
    Row.Holds ⟨0,0,0,-2000402,0,0,-236,0,316480599817⟩ v ∨
    Row.Holds ⟨-11,0,0,-29,7,5,9,9,64064302⟩ v := by
  have hh := r175.omitted v hc h sound175 rfl
  unfold Conflict at hh
  rw [show r175.margin = ⟨178623,0,-183565,-27099,-192209,244980,-23326,-23326,34402786196⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r175.floorRow = ⟨11,0,0,29,-7,-6,-9,-9,-186035⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r175.lossRow = ⟨0,0,0,-2000402,0,0,-236,0,316480599817⟩ by
        decide +kernel,
      show r175.ceilingRow = ⟨-11,0,0,-29,7,5,9,9,64064302⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r176 : Round := ⟨⟨123,28,103,5,0,20,0,20,22⟩,true,119,11,53,1000175,30205,3190,217500,2982,196644,27734,135254,⟨919765,1077930,1666498,2198819,1666498,1866323⟩⟩
theorem sound176 : r176.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r176.by_tests (by decide +kernel)
theorem miss176 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨169820,0,-158165,-11529,-166716,213206,-22359,-22359,29295727096⟩ v ∨
    Row.Holds ⟨11,0,0,40,-18,-6,-20,-20,-364923⟩ v ∨
    Row.Holds ⟨0,0,0,-2000352,0,0,-216,0,1631249049312⟩ v ∨
    Row.Holds ⟨-11,0,0,-40,18,5,20,20,64243190⟩ v := by
  have hh := r176.omitted v hc h sound176 rfl
  unfold Conflict at hh
  rw [show r176.margin = ⟨169820,0,-158165,-11529,-166716,213206,-22359,-22359,29295727096⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r176.floorRow = ⟨11,0,0,40,-18,-6,-20,-20,-364923⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r176.lossRow = ⟨0,0,0,-2000352,0,0,-216,0,1631249049312⟩ by
        decide +kernel,
      show r176.ceilingRow = ⟨-11,0,0,-40,18,5,20,20,64243190⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r177 : Round := ⟨⟨122,30,103,5,0,0,0,20,18⟩,true,118,11,11,1000000,21784,3348,228098,3135,206570,28269,143148,⟨939665,1107948,1715863,1715863,1715863,1816759⟩⟩
theorem sound177 : r177.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r177.by_tests (by decide +kernel)
theorem miss177 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨167811,0,-168283,-42535,-157434,225450,0,0,31423658956⟩ v ∨
    Row.Holds ⟨11,0,0,20,-2,-6,0,0,-231952⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-48,0,261384261384⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,2,5,0,0,64241290⟩ v := by
  have hh := r177.omitted v hc h sound177 rfl
  unfold Conflict at hh
  rw [show r177.margin = ⟨167811,0,-168283,-42535,-157434,225450,0,0,31423658956⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r177.floorRow = ⟨11,0,0,20,-2,-6,0,0,-231952⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r177.lossRow = ⟨0,0,0,-2000002,0,0,-48,0,261384261384⟩ by
        decide +kernel,
      show r177.ceilingRow = ⟨-11,0,0,-20,2,5,0,0,64241290⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
