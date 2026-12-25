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
def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,211,64,53,143,78756,1273,53181,1143,45192,28573,1421320,⟨459475,605005,1431597,1223288,942561,1385399⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28158210225⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1093723⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,612391104⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71263398⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28158210225⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1093723⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-288,0,0,-1620,0,612391104⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71263398⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r3 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,241,75,12,104,44550,1273,53181,1143,45192,32473,2008230,⟨705809,689005,1330657,1567441,1499745,978885⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨427245,0,16804,193173,133934,-50410,9473,2750,-12168593113⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-982507⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,60808020⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71152182⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨427245,0,16804,193173,133934,-50410,9473,2750,-12168593113⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,33,-14,-11,-7,-2,-982507⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-210,0,0,-390,0,60808020⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-33,14,10,7,2,71152182⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,55,114,60513,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11201049774⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-806582⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,389690840⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70976257⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11201049774⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨65,0,0,31,2,-11,2,-5,-806582⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-230,0,0,-2072,0,389690840⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70976257⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,31667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,44055105274⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-310292⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,524847375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69300328⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,44055105274⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-310292⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-390,0,0,-1700,0,524847375⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69300328⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r6 : Round := ⟨⟨90,21,65,1,21,20,6,21,6⟩,false,169,129,10,88,82640,1771,88550,1617,77231,27643,3392430,⟨594062,755195,1429471,1444024,1113292,1201955⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨173517,0,-161133,-108326,-172576,244013,14553,-28627,31846352978⟩ v ∨
    Row.Holds ⟨129,0,0,21,-15,-2,0,-13,-726602⟩ v ∨
    Row.Holds ⟨0,0,0,-178,0,0,-275,0,80902602⟩ v ∨
    Row.Holds ⟨-129,0,0,-21,15,1,0,13,68930212⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨173517,0,-161133,-108326,-172576,244013,14553,-28627,31846352978⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨129,0,0,21,-15,-2,0,-13,-726602⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-178,0,0,-275,0,80902602⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-129,0,0,-21,15,1,0,13,68930212⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,170,129,31,71,81286,1771,88550,1617,77231,27797,3411525,⟨597401,759500,1579156,1394712,1177094,1208891⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨174288,0,-162099,-107069,-175540,245476,10135,-32555,32023464675⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-727196⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,187278336⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68930806⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨174288,0,-162099,-107069,-175540,245476,10135,-32555,32023464675⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-727196⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-144,0,0,-960,0,187278336⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68930806⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r8 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,168,45,31,7,60887,2052,109720,1886,96623,29774,866019,⟨728509,885691,1575760,1581745,1465549,1635987⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨473811,0,-157182,-70800,-143564,225640,5985,-32674,29933275811⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-597914⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-800,0,15586560⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68015098⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨473811,0,-157182,-70800,-143564,225640,5985,-32674,29933275811⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨45,0,0,21,-3,-4,0,-5,-597914⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-16,0,0,-800,0,15586560⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-45,0,0,-21,3,3,0,5,68015098⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r9 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,154,39,65,18,60890,2327,131326,2150,116525,29408,713370,⟨679310,889685,1651391,1726578,1388281,1326465⟩⟩
theorem sound9 : r9.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r9.by_tests (by decide +kernel)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433542,0,-210375,-160509,-246863,328950,16371,-44007,42304618671⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-930306⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,76353552⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67692135⟩ v := by
  have hh := r9.omitted v hc h sound9 rfl
  unfold Conflict at hh
  rw [show r9.margin = ⟨433542,0,-210375,-160509,-246863,328950,16371,-44007,42304618671⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-930306⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.lossRow = ⟨0,0,0,-38,0,0,-1650,0,76353552⟩ by
        decide +kernel,
      show r9.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67692135⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r10 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,137,36,63,57,91809,2275,129025,2100,114400,26075,557658,⟨732133,796881,1472986,1430128,1388991,1455968⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨381042,0,-64748,70778,235,77000,-16783,-11013,8017550173⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-797086⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,340787584⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67427844⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨381042,0,-64748,70778,235,77000,-16783,-11013,8017550173⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨36,0,0,27,1,-9,1,-2,-797086⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-116,0,0,-2048,0,340787584⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67427844⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,129,36,88,53,104134,2275,129025,2100,114400,24675,525834,⟨692509,752713,1446566,1426897,1311703,1374168⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨362466,0,-60204,66066,3379,71400,-19669,-8181,7309594179⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-797956⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,500458392⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67428714⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨362466,0,-60204,66066,3379,71400,-19669,-8181,7309594179⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨36,0,0,30,-2,-9,0,-5,-797956⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-108,0,0,-3026,0,500458392⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-36,0,0,-30,2,8,0,5,67428714⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,135,76,52,41,89078,2353,133978,2175,118975,26205,1466460,⟨658510,856160,1476434,1484192,1259091,1624440⟩⟩
theorem sound12 : r12.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r12.by_tests (by decide +kernel)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40344010140⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-347570⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,198283176⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66978328⟩ v := by
  have hh := r12.omitted v hc h sound12 rfl
  unfold Conflict at hh
  rw [show r12.margin = ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40344010140⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-347570⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.lossRow = ⟨0,0,0,-84,0,0,-1166,0,198283176⟩ by
        decide +kernel,
      show r12.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66978328⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,149,36,42,32,67134,2353,133978,2175,118975,28697,626484,⟨805017,881365,1626250,1553538,1538577,1616604⟩⟩
theorem sound13 : r13.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r13.by_tests (by decide +kernel)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨406608,0,-76348,73949,-5672,92324,-15318,-13736,9959319658⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-795798⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,95260308⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67426556⟩ v := by
  have hh := r13.omitted v hc h sound13 rfl
  unfold Conflict at hh
  rw [show r13.margin = ⟨406608,0,-76348,73949,-5672,92324,-15318,-13736,9959319658⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.floorRow = ⟨36,0,0,26,2,-9,2,-1,-795798⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.lossRow = ⟨0,0,0,-66,0,0,-1376,0,95260308⟩ by
        decide +kernel,
      show r13.ceilingRow = ⟨-36,0,0,-26,-2,8,-2,1,67426556⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,140,68,36,14,78304,2405,139360,2225,123950,27425,1311440,⟨681140,886165,1638050,1650149,1304029,1469750⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨553460,0,-205025,-160634,-230976,309275,12099,-37830,41706440640⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-609138⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,43457610⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66977754⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨553460,0,-205025,-160634,-230976,309275,12099,-37830,41706440640⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨68,0,0,22,-15,-1,0,-14,-609138⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-30,0,0,-962,0,43457610⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-68,0,0,-22,15,0,0,14,66977754⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,54555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r15.by_tests (by decide +kernel)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44320476485⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-966142⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,39769137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67334758⟩ v := by
  have hh := r15.omitted v hc h sound15 rfl
  unfold Conflict at hh
  rw [show r15.margin = ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44320476485⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-966142⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.lossRow = ⟨0,0,0,-54,0,0,-783,0,39769137⟩ by
        decide +kernel,
      show r15.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67334758⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r16 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,164,87,11,74,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1939955,1829204,1431384,1900582⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16985,-49256,46592205997⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1098038⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,34717500⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67335583⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨661116,0,-232275,-171456,-262982,366750,16985,-49256,46592205997⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨87,0,0,21,-6,-1,4,-14,-1098038⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-150,0,0,-348,0,34717500⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-87,0,0,-21,6,0,-4,14,67335583⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,164,87,23,99,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1529469,1900582⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-51539,46558771099⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1099085⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,92580000⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67336630⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨661116,0,-232275,-171456,-262982,366750,16393,-51539,46558771099⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1099085⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-200,0,0,-720,0,92580000⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67336630⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r18 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,171,87,23,97,27418,2431,142090,2250,126475,33201,2203788,⟨785176,1027426,2051280,1903740,1592301,1978989⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684699,0,-242250,-179093,-274455,382500,18465,-53772,48588325038⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1099033⟩ v ∨
    Row.Holds ⟨0,0,0,-196,0,0,-720,0,64482432⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67336578⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨684699,0,-242250,-179093,-274455,382500,18465,-53772,48588325038⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1099033⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-196,0,0,-720,0,64482432⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67336578⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,164,87,6,42,38577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1562742,1900582⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46620212115⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1097161⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,11611075⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67334706⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46620212115⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨87,0,0,21,-6,-1,5,-10,-1097161⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-86,0,0,-210,0,11611075⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-87,0,0,-21,6,0,-5,10,67334706⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r20 : Round := ⟨⟨105,25,71,0,27,21,8,27,15⟩,false,167,87,20,74,33794,2431,142090,2250,126475,32477,2154276,⟨767852,1004402,2039500,1861148,1489496,1934185⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨671223,0,-236550,-174729,-267899,373500,16510,-50549,47448430440⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,6,-13,-1098451⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-651,0,53222400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-6,13,67335996⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨671223,0,-236550,-174729,-267899,373500,16510,-50549,47448430440⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨87,0,0,21,-6,-1,6,-13,-1098451⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-150,0,0,-651,0,53222400⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-87,0,0,-21,6,0,-6,13,67335996⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r21 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,143,29,15,28,70558,2457,144846,2275,129025,28301,463580,⟨694718,904168,1730224,1656768,1389200,1972742⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨357149,0,-209450,-158279,-231071,323050,11447,-43743,42350439934⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-871212⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,32737984⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66977686⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨357149,0,-209450,-158279,-231071,323050,11447,-43743,42350439934⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨29,0,0,21,3,-1,3,-11,-871212⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-58,0,0,-448,0,32737984⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-29,0,0,-21,-3,0,-3,11,66977686⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
