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
def r22 : Round := ⟨⟨106,26,73,0,25,21,10,25,24⟩,false,133,29,23,28,80739,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1578897,1325128,1881513⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-151434,-221742,310596,7811,-42769,40530704936⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,4,-11,-870798⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-696,0,56192952⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-4,11,66977272⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨335097,0,-200772,-151434,-221742,310596,7811,-42769,40530704936⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨29,0,0,21,3,-1,4,-11,-870798⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-58,0,0,-696,0,56192952⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-29,0,0,-21,-3,0,-4,11,66977272⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,123,29,23,48,97036,2538,150192,2353,133978,25108,413735,⟨614583,800145,1562328,1518745,1230198,1746553⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨314397,0,-185562,-141116,-202700,287066,6633,-37857,37397556116⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-871298⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,114111984⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66977772⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨314397,0,-185562,-141116,-202700,287066,6633,-37857,37397556116⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨29,0,0,23,1,-1,2,-13,-871298⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-98,0,0,-696,0,114111984⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66977772⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r24 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,150,24,13,18,49902,2592,155997,2405,139360,30455,401460,⟨738756,965385,1758372,1897135,1393643,1965528⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨329460,0,-226629,-170375,-251123,358345,16943,-44698,45477410006⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1132368⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,13273400⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66976700⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨329460,0,-226629,-170375,-251123,358345,16943,-44698,45477410006⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨24,0,0,25,-6,-1,-4,-18,-1132368⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-350,0,13273400⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-24,0,0,-25,6,0,4,18,66976700⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r25 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,150,24,34,18,49902,2592,155997,2405,139360,30455,401460,⟨738756,965385,1758372,1897135,1455417,1965528⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨329460,0,-226629,-170375,-251123,358345,16943,-45562,45461421131⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1132893⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,33183500⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66977225⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨329460,0,-226629,-170375,-251123,358345,16943,-45562,45461421131⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1132893⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-38,0,0,-875,0,33183500⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66977225⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r26 : Round := ⟨⟨108,26,73,0,22,24,9,22,19⟩,false,149,24,30,21,51549,2592,155997,2405,139360,30268,398820,⟨734157,959265,1777181,1853505,1446119,1952936⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨327612,0,-225108,-167808,-250771,355940,15788,-46634,45152879997⟩ v ∨
    Row.Holds ⟨24,0,0,24,-5,-1,-2,-15,-1132847⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-806,0,35155054⟩ v ∨
    Row.Holds ⟨-24,0,0,-24,5,0,2,15,66977179⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨327612,0,-225108,-167808,-250771,355940,15788,-46634,45152879997⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨24,0,0,24,-5,-1,-2,-15,-1132847⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-44,0,0,-806,0,35155054⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-24,0,0,-24,5,0,2,15,66977179⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r27 : Round := ⟨⟨108,26,73,0,22,25,7,22,19⟩,false,150,24,9,19,49902,2592,155997,2405,139360,30455,401460,⟨738756,965385,1788351,1897135,1393643,1965528⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨329460,0,-226629,-170375,-251123,358345,17419,-44698,45479237306⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-3,-18,-1132308⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-260,0,9980000⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,3,18,66976640⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨329460,0,-226629,-170375,-251123,358345,17419,-44698,45479237306⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨24,0,0,25,-6,-1,-3,-18,-1132308⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-40,0,0,-260,0,9980000⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-24,0,0,-25,6,0,3,18,66976640⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r28 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,155,10,62,41,38442,2646,161910,2457,144846,31752,146091,⟨796026,1038268,1933891,1917635,1555456,2124955⟩⟩
theorem sound28 : r28.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r28.by_tests (by decide +kernel)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨171429,0,-242242,-180823,-270824,378378,15496,-50597,48838407134⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1039354⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,101712240⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66621544⟩ v := by
  have hh := r28.omitted v hc h sound28 rfl
  unfold Conflict at hh
  rw [show r28.margin = ⟨171429,0,-242242,-180823,-270824,378378,15496,-50597,48838407134⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.floorRow = ⟨10,0,0,22,-2,-1,1,-13,-1039354⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.lossRow = ⟨0,0,0,-84,0,0,-1701,0,101712240⟩ by
        decide +kernel,
      show r28.ceilingRow = ⟨-10,0,0,-22,2,0,-1,13,66621544⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,149,10,19,34,48434,2646,161910,2457,144846,30618,140457,⟨767226,1000030,1863757,1878572,1561023,2045899⟩⟩
theorem sound29 : r29.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r29.by_tests (by decide +kernel)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨165723,0,-232804,-174328,-259181,363636,14815,-49867,46942774466⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1038204⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,33902400⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66620394⟩ v := by
  have hh := r29.omitted v hc h sound29 rfl
  unfold Conflict at hh
  rw [show r29.margin = ⟨165723,0,-232804,-174328,-259181,363636,14815,-49867,46942774466⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.floorRow = ⟨10,0,0,23,-3,-1,0,-12,-1038204⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.lossRow = ⟨0,0,0,-70,0,0,-540,0,33902400⟩ by
        decide +kernel,
      show r29.ceilingRow = ⟨-10,0,0,-23,3,0,0,12,66620394⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r30 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,138,65,8,19,60682,2730,167664,2538,150192,29034,1293471,⟨726255,948195,1683993,1811896,1451733,1771328⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨593739,0,-221940,-166885,-249772,347706,11767,-46313,44678745098⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1037557⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,10922400⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66619747⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨593739,0,-221940,-166885,-249772,347706,11767,-46313,44678745098⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨65,0,0,24,-10,-1,-4,-14,-1037557⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-40,0,0,-216,0,10922400⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-65,0,0,-24,10,0,4,14,66619747⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,135,75,15,24,73414,2639,164866,2450,147575,27965,1440900,⟨765925,987025,1681691,1775489,1509539,2016459⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨656475,0,-221100,-173234,-240970,328300,9903,-41665,45158030650⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-538929⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,29364800⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65727906⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨656475,0,-221100,-173234,-240970,328300,9903,-41665,45158030650⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨75,0,0,22,0,-1,-3,-11,-538929⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-50,0,0,-368,0,29364800⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-75,0,0,-22,0,0,3,11,65727906⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,135,75,11,25,67450,2727,170982,2535,153270,28455,1483146,⟨778481,1006683,1829860,1841064,1483441,2061220⟩⟩
theorem sound32 : r32.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r32.by_tests (by decide +kernel)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨650979,0,-228202,-179916,-248611,339690,11204,-40747,46634406666⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-538971⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,21043776⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65727948⟩ v := by
  have hh := r32.omitted v hc h sound32 rfl
  unfold Conflict at hh
  rw [show r32.margin = ⟨650979,0,-228202,-179916,-248611,339690,11204,-40747,46634406666⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-538971⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.lossRow = ⟨0,0,0,-52,0,0,-324,0,21043776⟩ by
        decide +kernel,
      show r32.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65727948⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r33 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,152,75,36,67,37101,2754,174060,2561,156130,31897,1661544,⟨851106,1104333,2048142,1902337,1766792,2342206⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨730731,0,-253227,-191961,-280384,386711,13680,-55837,51445711179⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-850097⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,93341084⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65908003⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨730731,0,-253227,-191961,-280384,386711,13680,-55837,51445711179⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨75,0,0,19,5,-1,5,-6,-850097⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-136,0,0,-1036,0,93341084⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65908003⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,149,75,38,29,34238,2870,183484,2673,164907,32026,1676424,⟨848912,1083138,1962739,2071672,1670219,1971557⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨725526,0,-234226,-155858,-252171,363578,12855,-46911,46428468880⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1147813⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1053,0,40056120⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66074648⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨725526,0,-234226,-155858,-252171,363578,12855,-46911,46428468880⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨75,0,0,26,-11,-2,-3,-14,-1147813⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-60,0,0,-1053,0,40056120⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-75,0,0,-26,11,1,3,14,66074648⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r35 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,149,75,38,28,27775,2958,189776,2758,170772,32558,1722786,⟨862336,1103615,2033339,2144985,1638014,2014083⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨719064,0,-241279,-162304,-259794,375626,13972,-46515,47803966166⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1147856⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,31411263⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66074691⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨719064,0,-241279,-162304,-259794,375626,13972,-46515,47803966166⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1147856⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-58,0,0,-1092,0,31411263⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66074691⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r36 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,138,15,28,20,45693,2987,193140,2786,173908,30524,227064,⟨803244,1046830,1887911,1960728,1584690,2080762⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨230796,0,-243586,-181322,-272654,381682,11769,-51298,49069973016⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1110879⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,27825819⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65906643⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨230796,0,-243586,-181322,-272654,381682,11769,-51298,49069973016⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨15,0,0,24,-5,-1,-2,-14,-1110879⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-42,0,0,-754,0,27825819⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-15,0,0,-24,5,0,2,14,65906643⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r37 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,148,75,42,29,27972,2987,193140,2786,173908,32534,1711704,⟨856964,1118330,2047131,2094288,1829832,1843376⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨728346,0,-261366,-195142,-302166,409542,14623,-60884,52695905784⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1111442⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,36081300⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65907206⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨728346,0,-261366,-195142,-302166,409542,14623,-60884,52695905784⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1111442⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-60,0,0,-1161,0,36081300⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65907206⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,133,15,28,22,54553,2987,193140,2786,173908,29519,218904,⟨776384,1011080,1883328,1893948,1530090,2008782⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨223881,0,-234696,-174412,-262429,367752,10620,-49408,47245250639⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1110967⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,36385517⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65906731⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨223881,0,-234696,-174412,-262429,367752,10620,-49408,47245250639⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1110967⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-46,0,0,-812,0,36385517⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65906731⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,136,75,26,48,47778,3016,196533,2814,177072,30286,1578720,⟨808994,1052804,1890157,2024930,1557560,2053210⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨692730,0,-243810,-184690,-270568,379890,13629,-47492,49198218424⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1064159⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,63207648⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65728852⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨692730,0,-243810,-184690,-270568,379890,13629,-47492,49198218424⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨75,0,0,26,-8,-1,-4,-17,-1064159⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-98,0,0,-702,0,63207648⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-75,0,0,-26,8,0,4,17,65728852⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r40 : Round := ⟨⟨118,28,80,0,22,26,16,22,14⟩,false,135,75,18,34,48108,3045,199955,2842,180264,30247,1567638,⟨803514,1045518,1878120,2012116,1767498,1921562⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨700887,0,-242004,-180176,-272410,380828,13008,-57852,48648218165⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-10,-1194714⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-494,0,31990490⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,10,65728336⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨700887,0,-242004,-180176,-272410,380828,13008,-57852,48648218165⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,26,-12,-1,-4,-10,-1194714⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-70,0,0,-494,0,31990490⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-26,12,0,4,10,65728336⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,136,75,20,26,46318,3045,199955,2842,180264,30450,1578720,⟨808994,1052804,1891031,2026082,1812694,1935163⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨705030,0,-243810,-181578,-274481,383670,13251,-60662,49021688704⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1194590⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,26261172⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65728212⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨705030,0,-243810,-181578,-274481,383670,13251,-60662,49021688704⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,26,-12,-1,-4,-9,-1194590⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-54,0,0,-546,0,26261172⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-26,12,0,4,9,65728212⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
