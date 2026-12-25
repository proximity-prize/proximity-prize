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
def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,201,64,53,143,90158,1273,53181,1143,45192,27273,1355520,⟨438405,577005,1367107,1166828,898781,1321039⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨389952,0,-138600,-98909,-154211,228600,17905,-31956,26814725168⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1093282⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,701053056⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71262957⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨389952,0,-138600,-98909,-154211,228600,17905,-31956,26814725168⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1093282⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-288,0,0,-1620,0,701053056⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71262957⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r3 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,231,75,12,104,55952,1273,53181,1143,45192,31173,1926810,⟨677469,661005,1277967,1504041,1438835,938775⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨411165,0,16464,185673,128844,-48840,7863,2860,-11740735480⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-981796⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,76371750⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71151471⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨411165,0,16464,185673,128844,-48840,7863,2860,-11740735480⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,33,-14,-11,-7,-2,-981796⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-210,0,0,-390,0,76371750⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-33,14,10,7,2,71151471⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,217,65,55,114,71915,1273,53181,1143,45192,29353,1491627,⟨656040,641160,1445137,1377567,1218412,1307474⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416318,0,14880,173536,128799,-46642,-8864,12390,-10793209284⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-805862⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,463119720⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70975537⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨416318,0,14880,173536,128799,-46642,-8864,12390,-10793209284⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨65,0,0,31,2,-11,2,-5,-805862⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-230,0,0,-2072,0,463119720⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70975537⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,206,35,84,194,44671,1639,77000,1491,66710,31979,719880,⟨663161,869801,1530643,1546301,1577146,1711127⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨399385,0,-206640,-164836,-228784,305655,15658,-62824,42007240434⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-309752⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,740388675⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69299788⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨399385,0,-206640,-164836,-228784,305655,15658,-62824,42007240434⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-309752⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-390,0,0,-1700,0,740388675⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69299788⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r6 : Round := ⟨⟨90,21,65,1,21,20,6,21,6⟩,false,159,129,10,88,96178,1771,88550,1617,77231,26103,3201480,⟨560672,712145,1349241,1361904,1049452,1132595⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨165807,0,-151473,-101596,-162236,229383,12663,-26887,29925392083⟩ v ∨
    Row.Holds ⟨129,0,0,21,-15,-2,0,-13,-726017⟩ v ∨
    Row.Holds ⟨0,0,0,-178,0,0,-275,0,94156304⟩ v ∨
    Row.Holds ⟨-129,0,0,-21,15,1,0,13,68929627⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨165807,0,-151473,-101596,-162236,229383,12663,-26887,29925392083⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨129,0,0,21,-15,-2,0,-13,-726017⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-178,0,0,-275,0,94156304⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-129,0,0,-21,15,1,0,13,68929627⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,160,129,31,71,94824,1771,88550,1617,77231,26257,3220575,⟨564011,716450,1491866,1315752,1110024,1139531⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨166578,0,-152439,-100419,-165120,230846,7685,-30585,30103508630⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-726611⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,218469888⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68930221⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨166578,0,-152439,-100419,-165120,230846,7685,-30585,30103508630⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-726611⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-144,0,0,-960,0,218469888⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68930221⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r8 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,158,45,31,7,75493,2052,109720,1886,96623,28114,815649,⟨687559,835081,1486920,1491405,1381429,1541517⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨449481,0,-147522,-65930,-134454,211760,4485,-30594,28070737897⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-597230⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-800,0,19325696⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68014414⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨449481,0,-147522,-65930,-134454,211760,4485,-30594,28070737897⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨45,0,0,21,-3,-4,0,-5,-597230⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-16,0,0,-800,0,19325696⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-45,0,0,-21,3,3,0,5,68014414⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r9 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,144,39,65,18,76475,2327,131326,2150,116525,27638,668070,⟨637910,834535,1550471,1619928,1301651,1242865⟩⟩
theorem sound9 : r9.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r9.by_tests (by decide +kernel)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨409812,0,-196625,-149719,-230973,307450,14181,-41017,39517335129⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-929685⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,95897142⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67691514⟩ v := by
  have hh := r9.omitted v hc h sound9 rfl
  unfold Conflict at hh
  rw [show r9.margin = ⟨409812,0,-196625,-149719,-230973,307450,14181,-41017,39517335129⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-929685⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.lossRow = ⟨0,0,0,-38,0,0,-1650,0,95897142⟩ by
        decide +kernel,
      show r9.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67691514⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r10 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,127,36,63,57,107216,2275,129025,2100,114400,24325,517878,⟨682603,741671,1374036,1331118,1292381,1353718⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨357822,0,-59068,67328,1725,70000,-18593,-9913,7180018193⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-796240⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,397978368⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67426998⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨357822,0,-59068,67328,1725,70000,-18593,-9913,7180018193⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨36,0,0,27,1,-9,1,-2,-796240⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-116,0,0,-2048,0,397978368⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67426998⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,119,36,88,53,119541,2275,129025,2100,114400,22925,486054,⟨642979,697503,1344456,1322557,1215093,1271918⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨339246,0,-54524,62696,4789,64400,-21899,-7161,6472400299⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-797110⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,574504434⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67427868⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨339246,0,-54524,62696,4789,64400,-21899,-7161,6472400299⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨36,0,0,30,-2,-9,0,-5,-797110⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-108,0,0,-3026,0,574504434⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-36,0,0,-30,2,8,0,5,67427868⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,125,76,52,41,104752,2353,133978,2175,118975,24425,1362700,⟨613250,796150,1373884,1380112,1170061,1509080⟩⟩
theorem sound12 : r12.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r12.by_tests (by decide +kernel)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨493600,0,-182900,-144312,-202243,269700,6228,-34199,37307523775⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-346913⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,233173500⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66977671⟩ v := by
  have hh := r12.omitted v hc h sound12 rfl
  unfold Conflict at hh
  rw [show r12.margin = ⟨493600,0,-182900,-144312,-202243,269700,6228,-34199,37307523775⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-346913⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.lossRow = ⟨0,0,0,-84,0,0,-1166,0,233173500⟩ by
        decide +kernel,
      show r12.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66977671⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,139,36,42,32,82808,2353,133978,2175,118975,26917,585324,⟨754697,825015,1525190,1454218,1439847,1511924⟩⟩
theorem sound13 : r13.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r13.by_tests (by decide +kernel)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨383688,0,-70318,70639,-3872,84814,-17138,-12546,9053852330⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-794952⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,117501714⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67425710⟩ v := by
  have hh := r13.omitted v hc h sound13 rfl
  unfold Conflict at hh
  rw [show r13.margin = ⟨383688,0,-70318,70639,-3872,84814,-17138,-12546,9053852330⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.floorRow = ⟨36,0,0,26,2,-9,2,-1,-794952⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.lossRow = ⟨0,0,0,-66,0,0,-1376,0,117501714⟩ by
        decide +kernel,
      show r13.ceilingRow = ⟨-36,0,0,-26,-2,8,-2,1,67425710⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,130,68,36,14,94156,2405,139360,2225,123950,25625,1221480,⟨635880,826155,1528870,1538659,1214969,1368600⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨521020,0,-190275,-148754,-214316,287025,9789,-35060,38680593005⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-608481⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,52255470⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66977097⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨521020,0,-190275,-148754,-214316,287025,9789,-35060,38680593005⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨68,0,0,22,-15,-1,0,-14,-608481⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-30,0,0,-962,0,52255470⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-68,0,0,-22,15,0,0,14,66977097⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,141,17,26,26,70674,2484,144495,2301,128700,28104,251231,⟨666572,872232,1718437,1674078,1294402,1679692⟩⟩
theorem sound15 : r15.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r15.by_tests (by decide +kernel)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨226537,0,-205660,-155454,-230446,322140,11849,-41884,41339510571⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-965503⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,51519888⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67334119⟩ v := by
  have hh := r15.omitted v hc h sound15 rfl
  unfold Conflict at hh
  rw [show r15.margin = ⟨226537,0,-205660,-155454,-230446,322140,11849,-41884,41339510571⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-965503⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.lossRow = ⟨0,0,0,-54,0,0,-783,0,51519888⟩ by
        decide +kernel,
      show r15.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67334119⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r16 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,154,87,11,74,54518,2431,142090,2250,126475,30124,1993362,⟨711549,929574,1829035,1722724,1347294,1788572⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨627426,0,-218025,-160546,-246592,344250,14185,-46306,43712663753⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1097399⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,49064400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67334944⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨627426,0,-218025,-160546,-246592,344250,14185,-46306,43712663753⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨87,0,0,21,-6,-1,4,-14,-1097399⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-150,0,0,-348,0,49064400⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-87,0,0,-21,6,0,-4,14,67334944⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,154,87,23,99,54518,2431,142090,2250,126475,30124,1993362,⟨711549,929574,1859911,1722724,1439709,1788572⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨627426,0,-218025,-160546,-246592,344250,13433,-48349,43681123925⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1098446⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,130838400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67335991⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨627426,0,-218025,-160546,-246592,344250,13433,-48349,43681123925⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1098446⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-200,0,0,-720,0,130838400⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67335991⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r18 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,161,87,23,97,43359,2431,142090,2250,126475,31391,2080008,⟨741866,969866,1938710,1797260,1502541,1866979⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨651009,0,-228000,-168183,-258065,360000,15505,-50582,45711393357⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1098394⟩ v ∨
    Row.Holds ⟨0,0,0,-196,0,0,-720,0,101975664⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67335939⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨651009,0,-228000,-168183,-258065,360000,15505,-50582,45711393357⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1098394⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-196,0,0,-720,0,101975664⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67335939⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,154,87,6,42,54518,2431,142090,2250,126475,30124,1993362,⟨711549,929574,1859911,1722724,1471062,1788572⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨627426,0,-218025,-160546,-246592,344250,13433,-49578,43739082501⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1096522⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,16409316⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67334067⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨627426,0,-218025,-160546,-246592,344250,13433,-49578,43739082501⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨87,0,0,21,-6,-1,5,-10,-1096522⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-86,0,0,-210,0,16409316⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-87,0,0,-21,6,0,-5,10,67334067⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r20 : Round := ⟨⟨105,25,71,0,27,21,8,27,15⟩,false,157,87,20,74,49735,2431,142090,2250,126475,30667,2030496,⟨724542,946842,1925280,1754668,1403536,1822175⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨637533,0,-222300,-163819,-251509,351000,13390,-47539,44569982703⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,6,-13,-1097812⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-651,0,78329475⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-6,13,67335357⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨637533,0,-222300,-163819,-251509,351000,13390,-47539,44569982703⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨87,0,0,21,-6,-1,6,-13,-1097812⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-150,0,0,-651,0,78329475⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-87,0,0,-21,6,0,-6,13,67335357⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r21 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,133,29,15,28,86588,2457,144846,2275,129025,26481,431730,⟨649458,844158,1617594,1546978,1296300,1840662⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨336219,0,-194700,-146719,-214241,300300,8827,-40613,39341145821⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-870555⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,40175904⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66977029⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨336219,0,-194700,-146719,-214241,300300,8827,-40613,39341145821⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨29,0,0,21,3,-1,3,-11,-870555⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-58,0,0,-448,0,40175904⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-29,0,0,-21,-3,0,-3,11,66977029⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
