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
def r22 : Round := ⟨⟨106,26,73,0,25,21,10,25,24⟩,false,143,29,23,28,64442,2538,150192,2353,133978,28808,479635,⟨706563,922545,1795508,1690887,1420058,2016473⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨355797,0,-215982,-163374,-239162,334126,10611,-46059,43611343060⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,4,-11,-872185⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-696,0,44850240⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-4,11,66978659⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨355797,0,-215982,-163374,-239162,334126,10611,-46059,43611343060⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨29,0,0,21,3,-1,4,-11,-872185⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-58,0,0,-696,0,44850240⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-29,0,0,-21,-3,0,-4,11,66978659⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,133,29,23,48,80739,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1634505,1325128,1881513⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40479835190⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-872685⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,94946712⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66979159⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40479835190⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨29,0,0,23,1,-1,2,-13,-872685⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-98,0,0,-696,0,94946712⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66979159⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r24 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,160,24,13,18,33427,2592,155997,2405,139360,32325,427860,⟨784746,1026585,1868392,2016895,1482743,2091448⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨347940,0,-241839,-182185,-268503,382395,19203,-47698,48532891601⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1133755⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,8891050⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66978087⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨347940,0,-241839,-182185,-268503,382395,19203,-47698,48532891601⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨24,0,0,25,-6,-1,-4,-18,-1133755⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-350,0,8891050⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-24,0,0,-25,6,0,4,18,66978087⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r25 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,160,24,34,18,33427,2592,155997,2405,139360,32325,427860,⟨784746,1026585,1868392,2016895,1548397,2091448⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨347940,0,-241839,-182185,-268503,382395,19203,-48702,48515920976⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1134280⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,22227625⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66978612⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨347940,0,-241839,-182185,-268503,382395,19203,-48702,48515920976⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1134280⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-38,0,0,-875,0,22227625⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66978612⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r26 : Round := ⟨⟨108,26,73,0,22,24,9,22,19⟩,false,159,24,30,21,35074,2592,155997,2405,139360,32138,425220,⟨780147,1020465,1888881,1971335,1539099,2078856⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨346092,0,-240318,-179558,-268211,379990,18178,-49834,48207725231⟩ v ∨
    Row.Holds ⟨24,0,0,24,-5,-1,-2,-15,-1134234⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-806,0,23919104⟩ v ∨
    Row.Holds ⟨-24,0,0,-24,5,0,2,15,66978566⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨346092,0,-240318,-179558,-268211,379990,18178,-49834,48207725231⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨24,0,0,24,-5,-1,-2,-15,-1134234⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-44,0,0,-806,0,23919104⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-24,0,0,-24,5,0,2,15,66978566⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r27 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,153,65,17,17,9240,3135,206570,2929,186441,34447,1510022,⟨916075,1198187,2184181,2341013,1884071,2583650⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56745907604⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1195868⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-486,0,2993112⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65729490⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56745907604⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨65,0,0,27,-2,-1,-4,-15,-1195868⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-36,0,0,-486,0,2993112⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-65,0,0,-27,2,0,4,15,65729490⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r28 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,165,10,62,41,21789,2646,161910,2457,144846,33642,155481,⟨844026,1101998,2050781,2035135,1651666,2256715⟩⟩
theorem sound28 : r28.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r28.by_tests (by decide +kernel)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨180939,0,-257972,-193013,-288864,402948,17996,-53877,52008539564⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1040779⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,57648402⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66622969⟩ v := by
  have hh := r28.omitted v hc h sound28 rfl
  unfold Conflict at hh
  rw [show r28.margin = ⟨180939,0,-257972,-193013,-288864,402948,17996,-53877,52008539564⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.floorRow = ⟨10,0,0,22,-2,-1,1,-13,-1040779⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.lossRow = ⟨0,0,0,-84,0,0,-1701,0,57648402⟩ by
        decide +kernel,
      show r28.ceilingRow = ⟨-10,0,0,-22,2,0,-1,13,66622969⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,159,10,19,34,31781,2646,161910,2457,144846,32508,149847,⟨815226,1063760,1980647,1997992,1661223,2177659⟩⟩
theorem sound29 : r29.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r29.by_tests (by decide +kernel)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50116696346⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1039629⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,22245300⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66621819⟩ v := by
  have hh := r29.omitted v hc h sound29 rfl
  unfold Conflict at hh
  rw [show r29.margin = ⟨175233,0,-248534,-186548,-277191,388206,17345,-53327,50116696346⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.floorRow = ⟨10,0,0,23,-3,-1,0,-12,-1039629⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.lossRow = ⟨0,0,0,-70,0,0,-540,0,22245300⟩ by
        decide +kernel,
      show r29.ceilingRow = ⟨-10,0,0,-23,3,0,0,12,66621819⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r30 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,148,65,8,19,43762,2730,167664,2538,150192,30954,1383501,⟨775005,1013145,1798013,1935576,1552003,1894388⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨628509,0,-238140,-179535,-268352,373086,13747,-49783,47950804208⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1038982⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,7876800⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66621172⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨628509,0,-238140,-179535,-268352,373086,13747,-49783,47950804208⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨65,0,0,24,-10,-1,-4,-14,-1038982⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-40,0,0,-216,0,7876800⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-65,0,0,-24,10,0,4,14,66621172⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,145,75,15,24,56761,2639,164866,2450,147575,29855,1542900,⟨818325,1055925,1798081,1899309,1615789,2158829⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696225,0,-237600,-186574,-259520,352800,11663,-44885,48532034500⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-540449⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,22703600⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65729426⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨696225,0,-237600,-186574,-259520,352800,11663,-44885,48532034500⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨75,0,0,22,0,-1,-3,-11,-540449⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-50,0,0,-368,0,22703600⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-75,0,0,-22,0,0,3,11,65729426⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,11,25,50530,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound32 : r32.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r32.by_tests (by decide +kernel)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50119819586⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-540491⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,15764736⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65729468⟩ v := by
  have hh := r32.omitted v hc h sound32 rfl
  unfold Conflict at hh
  rw [show r32.margin = ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50119819586⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-540491⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.lossRow = ⟨0,0,0,-52,0,0,-324,0,15764736⟩ by
        decide +kernel,
      show r32.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65729468⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r33 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,162,75,36,67,20092,2754,174060,2561,156130,33827,1766484,⟨903246,1173243,2173922,2021137,1877782,2489746⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨770541,0,-269997,-205181,-299474,412321,16350,-59607,54850185842⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-851598⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,50546440⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65909504⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨770541,0,-269997,-205181,-299474,412321,16350,-59607,54850185842⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨75,0,0,19,5,-1,5,-6,-851598⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-136,0,0,-1036,0,50546440⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65909504⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,159,75,38,29,16873,2870,183484,2673,164907,33996,1784304,⟨901842,1152018,2085739,2202982,1777239,2098707⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨765396,0,-250176,-167068,-269681,388338,15255,-50201,49598862206⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1149352⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1053,0,19739070⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66076187⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨765396,0,-250176,-167068,-269681,388338,15255,-50201,49598862206⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨75,0,0,26,-11,-2,-3,-14,-1149352⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-60,0,0,-1053,0,19739070⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-75,0,0,-26,11,1,3,14,66076187⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r35 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,159,75,38,28,10143,2958,189776,2758,170772,34558,1833606,⟨916056,1173765,2160479,2280775,1743014,2143943⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨758244,0,-257709,-173944,-277864,401206,16622,-49725,51070043604⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1149395⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,11469471⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66076230⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨758244,0,-257709,-173944,-277864,401206,16622,-49725,51070043604⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1149395⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-58,0,0,-1092,0,11469471⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66076230⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r36 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,148,15,28,20,27972,2987,193140,2786,173908,32534,243384,⟨856964,1118330,2015101,2094288,1693890,2224722⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52665388892⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1112380⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,17033730⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65908144⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52665388892⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨15,0,0,24,-5,-1,-2,-14,-1112380⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-42,0,0,-754,0,17033730⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-15,0,0,-24,5,0,2,14,65908144⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r37 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,158,75,42,29,10251,2987,193140,2786,173908,34544,1822524,⟨910684,1189830,2176121,2227848,1947612,1963246⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨768276,0,-279146,-208962,-322646,437402,17183,-65204,56287173020⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1112943⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,13221210⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65908707⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨768276,0,-279146,-208962,-322646,437402,17183,-65204,56287173020⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1112943⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-60,0,0,-1161,0,13221210⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65908707⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,143,15,28,22,36832,2987,193140,2786,173908,31529,235224,⟨830104,1082580,2014128,2027508,1639290,2152742⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨237711,0,-252476,-188232,-282879,395612,13380,-53188,50841998140⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1112468⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,24565610⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65908232⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨237711,0,-252476,-188232,-282879,395612,13380,-53188,50841998140⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1112468⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-46,0,0,-812,0,24565610⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65908232⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,146,75,26,48,29968,3016,196533,2814,177072,32306,1689540,⟨863794,1125664,2019207,2164510,1666380,2197260⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52856965514⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1065679⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,39645018⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65730372⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52856965514⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨75,0,0,26,-8,-1,-4,-17,-1065679⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-98,0,0,-702,0,39645018⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-75,0,0,-26,8,0,4,17,65730372⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r40 : Round := ⟨⟨118,28,80,0,22,26,16,22,14⟩,false,145,75,18,34,30209,3045,199955,2842,180264,32277,1678458,⟨858314,1118378,2007230,2151776,1891488,2057572⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨742317,0,-260064,-194196,-293120,409248,15438,-62482,52296104515⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-10,-1196234⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-494,0,20087655⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,10,65729856⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨742317,0,-260064,-194196,-293120,409248,15438,-62482,52296104515⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,26,-12,-1,-4,-10,-1196234⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-70,0,0,-494,0,20087655⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-26,12,0,4,10,65729856⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,146,75,20,26,28419,3045,199955,2842,180264,32480,1689540,⟨863794,1125664,2020141,2165742,1938914,2071173⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨746460,0,-261870,-195598,-295191,412090,15681,-65492,52669518214⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1196110⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,16112439⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65729732⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨746460,0,-261870,-195598,-295191,412090,15681,-65492,52669518214⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,26,-12,-1,-4,-9,-1196110⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-54,0,0,-546,0,16112439⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-26,12,0,4,9,65729732⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
