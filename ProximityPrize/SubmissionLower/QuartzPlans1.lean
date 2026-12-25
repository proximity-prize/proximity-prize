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
def r22 : Round := ⟨⟨106,26,73,0,25,21,10,25,24⟩,false,122,29,23,28,58666,2538,150192,2353,133978,24923,410440,⟨609984,794025,1550669,1455708,1220705,1733057⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨312327,0,-184041,-138300,-202580,284713,4731,-39150,37150812625⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,4,-11,-868681⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-696,0,40830144⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-4,11,66975155⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨312327,0,-184041,-138300,-202580,284713,4731,-39150,37150812625⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨29,0,0,21,3,-1,4,-11,-868681⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-58,0,0,-696,0,40830144⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-29,0,0,-21,-3,0,-4,11,66975155⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,112,29,23,48,74963,2538,150192,2353,133978,23073,377490,⟨563994,732825,1434079,1391409,1125775,1598097⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34014764855⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-869181⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,88154136⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66975655⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34014764855⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨29,0,0,23,1,-1,2,-13,-869181⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-98,0,0,-696,0,88154136⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66975655⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r24 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,139,24,13,18,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1637350,1765399,1295633,1827016⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14457,-41398,42127180565⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1130251⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,7453852⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66974583⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨309132,0,-209898,-157384,-232005,331890,14457,-41398,42127180565⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨24,0,0,25,-6,-1,-4,-18,-1130251⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-350,0,7453852⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-24,0,0,-25,6,0,4,18,66974583⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r25 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,139,24,34,18,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1637350,1765399,1353139,1827016⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42112271615⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1130776⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,18634630⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66975108⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42112271615⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1130776⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-38,0,0,-875,0,18634630⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66975108⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r26 : Round := ⟨⟨108,26,73,0,22,24,9,22,19⟩,false,138,24,30,21,29672,2592,155997,2405,139360,28211,369780,⟨683568,891945,1654311,1723892,1343841,1814424⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨307284,0,-208377,-154883,-231587,329485,13159,-43114,41803239980⟩ v ∨
    Row.Holds ⟨24,0,0,24,-5,-1,-2,-15,-1130730⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-806,0,20234940⟩ v ∨
    Row.Holds ⟨-24,0,0,-24,5,0,2,15,66975062⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨307284,0,-208377,-154883,-231587,329485,13159,-43114,41803239980⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨24,0,0,24,-5,-1,-2,-15,-1130730⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-44,0,0,-806,0,20234940⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-24,0,0,-24,5,0,2,15,66975062⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r27 : Round := ⟨⟨108,26,73,0,22,25,7,22,19⟩,false,139,24,9,19,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1665481,1765399,1295633,1827016⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14724,-41398,42128884445⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-3,-18,-1130191⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-260,0,5604400⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,3,18,66974523⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨309132,0,-209898,-157384,-232005,331890,14724,-41398,42128884445⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨24,0,0,25,-6,-1,-3,-18,-1130191⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-40,0,0,-260,0,5604400⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-24,0,0,-25,6,0,3,18,66974523⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r28 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,144,10,62,41,16761,2646,161910,2457,144846,29673,135762,⟨743226,968165,1805312,1788385,1449625,1980019⟩⟩
theorem sound28 : r28.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r28.by_tests (by decide +kernel)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨160968,0,-224939,-167414,-250980,351351,12746,-46989,45363066401⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1037179⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,44344314⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66619369⟩ v := by
  have hh := r28.omitted v hc h sound28 rfl
  unfold Conflict at hh
  rw [show r28.margin = ⟨160968,0,-224939,-167414,-250980,351351,12746,-46989,45363066401⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.floorRow = ⟨10,0,0,22,-2,-1,1,-13,-1037179⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.lossRow = ⟨0,0,0,-84,0,0,-1701,0,44344314⟩ by
        decide +kernel,
      show r28.ceilingRow = ⟨-10,0,0,-22,2,0,-1,13,66619369⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,138,10,19,34,26752,2646,161910,2457,144846,28539,130128,⟨714426,929927,1735178,1747210,1450803,1900963⟩⟩
theorem sound29 : r29.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r29.by_tests (by decide +kernel)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨155262,0,-215501,-160886,-239370,336609,12032,-46061,43462576433⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1036029⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,18725000⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66618219⟩ v := by
  have hh := r29.omitted v hc h sound29 rfl
  unfold Conflict at hh
  rw [show r29.margin = ⟨155262,0,-215501,-160886,-239370,336609,12032,-46061,43462576433⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.floorRow = ⟨10,0,0,23,-3,-1,0,-12,-1036029⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.lossRow = ⟨0,0,0,-70,0,0,-540,0,18725000⟩ by
        decide +kernel,
      show r29.ceilingRow = ⟨-10,0,0,-23,3,0,0,12,66618219⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r30 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,127,65,8,19,39294,2730,167664,2538,150192,26922,1194438,⟨672630,876750,1558571,1675848,1341436,1635962⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨555492,0,-204120,-152970,-229334,319788,9589,-42496,41089515032⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1035382⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,7072560⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66617572⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨555492,0,-204120,-152970,-229334,319788,9589,-42496,41089515032⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨65,0,0,24,-10,-1,-4,-14,-1035382⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-40,0,0,-216,0,7072560⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-65,0,0,-24,10,0,4,14,66617572⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,124,75,15,24,51732,2639,164866,2450,147575,25886,1328700,⟨708285,911235,1553662,1639287,1392664,1859852⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨612750,0,-202950,-158560,-220565,301350,7967,-38123,41456764375⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-536609⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,20692000⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65725586⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨612750,0,-202950,-158560,-220565,301350,7967,-38123,41456764375⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨75,0,0,22,0,-1,-3,-11,-536609⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-50,0,0,-368,0,20692000⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-75,0,0,-22,0,0,3,11,65725586⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,124,75,11,25,46062,2727,170982,2535,153270,26343,1367712,⟨719961,929430,1691601,1700022,1368546,1901203⟩⟩
theorem sound32 : r32.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r32.by_tests (by decide +kernel)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42810781214⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-536651⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,14370720⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65725628⟩ v := by
  have hh := r32.omitted v hc h sound32 rfl
  unfold Conflict at hh
  rw [show r32.margin = ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42810781214⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-536651⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.lossRow = ⟨0,0,0,-52,0,0,-324,0,14370720⟩ by
        decide +kernel,
      show r32.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65725628⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r33 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,141,75,36,67,15811,2754,174060,2561,156130,29774,1546110,⟨793752,1028532,1909784,1771657,1644703,2179912⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47713149524⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-847806⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65905712⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47713149524⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨75,0,0,19,5,-1,5,-6,-847806⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65905712⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,138,75,38,29,13339,2870,183484,2673,164907,29859,1557756,⟨790689,1007370,1827439,1927231,1552497,1831692⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681669,0,-216681,-143527,-232910,336342,10215,-43292,42953623184⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1145464⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1053,0,15604290⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66072299⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨681669,0,-216681,-143527,-232910,336342,10215,-43292,42953623184⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨75,0,0,26,-11,-2,-3,-14,-1145464⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-60,0,0,-1053,0,15604290⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-75,0,0,-26,11,1,3,14,66072299⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r35 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,138,75,38,28,7170,2958,189776,2758,170772,30358,1600884,⟨803244,1026450,1893485,1995616,1522514,1871237⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44224088688⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1145507⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66072342⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44224088688⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1145507⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66072342⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r36 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,127,15,28,20,25186,2987,193140,2786,173908,28313,209112,⟨744152,968180,1748002,1813812,1464570,1922406⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨215583,0,-224028,-166120,-250159,351036,9184,-47140,45126163748⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1108588⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,15337056⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65904352⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨215583,0,-224028,-166120,-250159,351036,9184,-47140,45126163748⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨15,0,0,24,-5,-1,-2,-14,-1108588⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-42,0,0,-754,0,15337056⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-15,0,0,-24,5,0,2,14,65904352⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r37 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,137,75,42,29,7465,2987,193140,2786,173908,30323,1589802,⟨797872,1039680,1905242,1947372,1700274,1711519⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48757946219⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1109151⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65904915⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48757946219⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1109151⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65904915⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,122,15,28,22,34047,2987,193140,2786,173908,27308,200952,⟨717292,932430,1739448,1747032,1409970,1850426⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43299333484⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1108676⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,22708015⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65904440⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43299333484⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1108676⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-46,0,0,-812,0,22708015⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65904440⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,125,75,26,48,27369,3016,196533,2814,177072,28064,1456818,⟨748714,972658,1748202,1871392,1437858,1894755⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨647982,0,-223944,-169070,-247875,348936,10934,-43554,45184689473⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1061839⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,36206541⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65726532⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨647982,0,-223944,-169070,-247875,348936,10934,-43554,45184689473⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨75,0,0,26,-8,-1,-4,-17,-1061839⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-98,0,0,-702,0,36206541⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-75,0,0,-26,8,0,4,17,65726532⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r40 : Round := ⟨⟨118,28,80,0,22,26,16,22,14⟩,false,124,75,18,34,27797,3045,199955,2842,180264,28014,1445736,⟨743234,965372,1736099,1858490,1631109,1771951⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨655314,0,-222138,-164754,-249629,349566,10335,-52759,44646568516⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-10,-1192394⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-494,0,18483675⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,10,65726016⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨655314,0,-222138,-164754,-249629,349566,10335,-52759,44646568516⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,26,-12,-1,-4,-10,-1192394⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-70,0,0,-494,0,18483675⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-26,12,0,4,10,65726016⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,125,75,20,26,26007,3045,199955,2842,180264,28217,1456818,⟨748714,972658,1749010,1872456,1673852,1785552⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨659457,0,-223944,-166156,-251700,352408,10578,-55349,45020233123⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1192270⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,14744835⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65725892⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨659457,0,-223944,-166156,-251700,352408,10578,-55349,45020233123⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,26,-12,-1,-4,-9,-1192270⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-54,0,0,-546,0,14744835⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-26,12,0,4,9,65725892⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
