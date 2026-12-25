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
def r22 : Round := ⟨⟨106,26,73,0,25,21,10,25,24⟩,false,129,29,23,28,67258,2538,150192,2353,133978,26218,433505,⟨642177,836865,1632282,1534101,1287156,1827529⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨326817,0,-194688,-146658,-214774,301184,6691,-41453,39301606148⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,4,-11,-870068⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-696,0,46810176⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-4,11,66976542⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨326817,0,-194688,-146658,-214774,301184,6691,-41453,39301606148⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨29,0,0,21,3,-1,4,-11,-870068⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-58,0,0,-696,0,46810176⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-29,0,0,-21,-3,0,-4,11,66976542⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,119,29,23,48,83555,2538,150192,2353,133978,24368,400555,⟨596187,775665,1515692,1472441,1192226,1692569⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨306117,0,-179478,-136312,-195760,277654,5485,-36569,36167476828⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-870568⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,98258328⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66977042⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨306117,0,-179478,-136312,-195760,277654,5485,-36569,36167476828⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨29,0,0,23,1,-1,2,-13,-870568⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-98,0,0,-696,0,98258328⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66977042⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r24 : Round := ⟨⟨108,26,73,0,21,25,7,21,19⟩,false,146,24,13,18,36492,2592,155997,2405,139360,29707,390900,⟨720360,940905,1714364,1849231,1358003,1915160⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨322068,0,-220545,-165651,-244171,348725,16039,-43498,44258969568⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-18,-1131638⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-350,0,9706340⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,18,66975970⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨322068,0,-220545,-165651,-244171,348725,16039,-43498,44258969568⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨24,0,0,25,-6,-1,-4,-18,-1131638⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-350,0,9706340⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-24,0,0,-25,6,0,4,18,66975970⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r25 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,146,24,34,18,36492,2592,155997,2405,139360,29707,390900,⟨720360,940905,1714364,1849231,1418225,1915160⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨322068,0,-220545,-165651,-244171,348725,16039,-44306,44243373393⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1132163⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,24265850⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66976495⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨322068,0,-220545,-165651,-244171,348725,16039,-44306,44243373393⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1132163⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-38,0,0,-875,0,24265850⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66976495⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r26 : Round := ⟨⟨108,26,73,0,22,24,9,22,19⟩,false,145,24,30,21,38139,2592,155997,2405,139360,29520,388260,⟨715761,934785,1732501,1806373,1408927,1902568⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨320220,0,-219024,-163108,-243795,346320,14832,-45354,43934661341⟩ v ∨
    Row.Holds ⟨24,0,0,24,-5,-1,-2,-15,-1132117⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-806,0,26009434⟩ v ∨
    Row.Holds ⟨-24,0,0,-24,5,0,2,15,66976449⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨320220,0,-219024,-163108,-243795,346320,14832,-45354,43934661341⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨24,0,0,24,-5,-1,-2,-15,-1132117⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-44,0,0,-806,0,26009434⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-24,0,0,-24,5,0,2,15,66976449⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r27 : Round := ⟨⟨108,26,73,0,22,25,7,22,19⟩,false,146,24,9,19,36492,2592,155997,2405,139360,29707,390900,⟨720360,940905,1743671,1849231,1358003,1915160⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨322068,0,-220545,-165651,-244171,348725,16439,-43498,44260751988⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-3,-18,-1131578⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-260,0,7298000⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,3,18,66975910⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨322068,0,-220545,-165651,-244171,348725,16439,-43498,44260751988⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨24,0,0,25,-6,-1,-3,-18,-1131578⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-40,0,0,-260,0,7298000⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-24,0,0,-25,6,0,3,18,66975910⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r28 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,151,10,62,41,25103,2646,161910,2457,144846,30996,142335,⟨776826,1012776,1887135,1870635,1516972,2072251⟩⟩
theorem sound28 : r28.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r28.by_tests (by decide +kernel)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨167625,0,-235950,-175947,-263608,368550,14496,-49285,47574425222⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1038604⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,66417246⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66620794⟩ v := by
  have hh := r28.omitted v hc h sound28 rfl
  unfold Conflict at hh
  rw [show r28.margin = ⟨167625,0,-235950,-175947,-263608,368550,14496,-49285,47574425222⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.floorRow = ⟨10,0,0,22,-2,-1,1,-13,-1038604⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r28.lossRow = ⟨0,0,0,-84,0,0,-1701,0,66417246⟩ by
        decide +kernel,
      show r28.ceilingRow = ⟨-10,0,0,-22,2,0,-1,13,66620794⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r29 : Round := ⟨⟨110,26,75,0,23,23,11,23,20⟩,false,145,10,19,34,35095,2646,161910,2457,144846,29862,136701,⟨748026,974538,1817001,1830804,1520943,1993195⟩⟩
theorem sound29 : r29.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r29.by_tests (by decide +kernel)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨161919,0,-226512,-169440,-251977,353808,13803,-48483,45677072654⟩ v ∨
    Row.Holds ⟨10,0,0,23,-3,-1,0,-12,-1037454⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-540,0,24565100⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,3,0,0,12,66619644⟩ v := by
  have hh := r29.omitted v hc h sound29 rfl
  unfold Conflict at hh
  rw [show r29.margin = ⟨161919,0,-226512,-169440,-251977,353808,13803,-48483,45677072654⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.floorRow = ⟨10,0,0,23,-3,-1,0,-12,-1037454⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r29.lossRow = ⟨0,0,0,-70,0,0,-540,0,24565100⟩ by
        decide +kernel,
      show r29.ceilingRow = ⟨-10,0,0,-23,3,0,0,12,66619644⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r30 : Round := ⟨⟨110,27,75,0,20,24,10,20,14⟩,false,134,65,8,19,47450,2730,167664,2538,150192,28266,1257459,⟨706755,922215,1638385,1762424,1411625,1722104⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨579831,0,-215460,-161825,-242340,337554,10975,-44925,43373477174⟩ v ∨
    Row.Holds ⟨65,0,0,24,-10,-1,-4,-14,-1036807⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-216,0,8540640⟩ v ∨
    Row.Holds ⟨-65,0,0,-24,10,0,4,14,66618997⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨579831,0,-215460,-161825,-242340,337554,10975,-44925,43373477174⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨65,0,0,24,-10,-1,-4,-14,-1036807⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-40,0,0,-216,0,8540640⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-65,0,0,-24,10,0,4,14,66618997⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,131,75,15,24,60075,2639,164866,2450,147575,27209,1400100,⟨744965,959465,1635135,1725961,1467039,1959511⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨640575,0,-214500,-167898,-233550,318500,9199,-40377,43812044470⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-538129⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,24029200⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65727106⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨640575,0,-214500,-167898,-233550,318500,9199,-40377,43812044470⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨75,0,0,22,0,-1,-3,-11,-538129⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-50,0,0,-368,0,24029200⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-75,0,0,-22,0,0,3,11,65727106⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r32 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,131,75,11,25,54218,2727,170982,2535,153270,27687,1441170,⟨757201,978591,1779584,1789776,1441661,2003032⟩⟩
theorem sound32 : r32.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r32.by_tests (by decide +kernel)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨635355,0,-221390,-174384,-240943,329550,10192,-39503,45243923098⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-538171⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,16915392⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65727148⟩ v := by
  have hh := r32.omitted v hc h sound32 rfl
  unfold Conflict at hh
  rw [show r32.margin = ⟨635355,0,-221390,-174384,-240943,329550,10192,-39503,45243923098⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-538171⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r32.lossRow = ⟨0,0,0,-52,0,0,-324,0,16915392⟩ by
        decide +kernel,
      show r32.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65727148⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r33 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,148,75,36,67,23905,2754,174060,2561,156130,31125,1619568,⟨830250,1076769,1997830,1854817,1722396,2283190⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨714807,0,-246519,-186673,-272748,376467,12612,-54329,50088200333⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-849307⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,60139948⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65907213⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨714807,0,-246519,-186673,-272748,376467,12612,-54329,50088200333⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨75,0,0,19,5,-1,5,-6,-849307⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-136,0,0,-1036,0,60139948⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65907213⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨115,27,81,1,23,25,10,23,15⟩,false,145,75,38,29,21184,2870,183484,2673,164907,31238,1633272,⟨827740,1055586,1913539,2019148,1627411,1920697⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨709578,0,-227846,-151374,-245167,353674,11895,-45595,45164686392⟩ v ∨
    Row.Holds ⟨75,0,0,26,-11,-2,-3,-14,-1147003⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1053,0,24782940⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,11,1,3,14,66073838⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨709578,0,-227846,-151374,-245167,353674,11895,-45595,45164686392⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨75,0,0,26,-11,-2,-3,-14,-1147003⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-60,0,0,-1053,0,24782940⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-75,0,0,-26,11,1,3,14,66073838⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r35 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,145,75,38,28,14828,2958,189776,2758,170772,31758,1678458,⟨840848,1075555,1982483,2090669,1596014,1962139⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703392,0,-234707,-157648,-252566,365394,12912,-45231,46501985266⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1147046⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,16768206⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66073881⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨703392,0,-234707,-157648,-252566,365394,12912,-45231,46501985266⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1147046⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-58,0,0,-1092,0,16768206⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66073881⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r36 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,134,15,28,20,32781,2987,193140,2786,173908,29720,220536,⟨781756,1018230,1837035,1907304,1541010,2023178⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨225264,0,-236474,-175794,-264474,370538,10829,-49786,47635752052⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1110089⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,19962411⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65905853⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨225264,0,-236474,-175794,-264474,370538,10829,-49786,47635752052⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨15,0,0,24,-5,-1,-2,-14,-1110089⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-42,0,0,-754,0,19962411⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-15,0,0,-24,5,0,2,14,65905853⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r37 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,144,75,42,29,15060,2987,193140,2786,173908,31730,1667376,⟨835476,1089730,1995535,2040864,1782720,1795428⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨712374,0,-254254,-189614,-293974,398398,13599,-59156,51263725372⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1110652⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,19424820⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65906416⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨712374,0,-254254,-189614,-293974,398398,13599,-59156,51263725372⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1110652⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-60,0,0,-1161,0,19424820⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65906416⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r38 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,129,15,28,22,41642,2987,193140,2786,173908,28715,212376,⟨754896,982480,1831008,1840524,1486410,1951198⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨218349,0,-227584,-168884,-254249,356608,9516,-47896,45810306477⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1110177⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,27773880⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65905941⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨218349,0,-227584,-168884,-254249,356608,9516,-47896,45810306477⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1110177⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-46,0,0,-812,0,27773880⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65905941⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,132,75,26,48,34902,3016,196533,2814,177072,29478,1534392,⟨787074,1023660,1838537,1969098,1514032,1995590⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨676458,0,-236586,-179010,-262316,368634,12649,-46060,47738659940⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1063359⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,46172700⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65728052⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨676458,0,-236586,-179010,-262316,368634,12649,-46060,47738659940⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨75,0,0,26,-8,-1,-4,-17,-1063359⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-98,0,0,-702,0,46172700⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-75,0,0,-26,8,0,4,17,65728052⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r40 : Round := ⟨⟨118,28,80,0,22,26,16,22,14⟩,false,131,75,18,34,35267,3045,199955,2842,180264,29435,1523310,⟨781594,1016374,1826476,1956252,1717902,1867158⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684315,0,-234780,-174568,-264126,369460,12036,-56000,47192987209⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-10,-1193914⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-494,0,23451225⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,10,65727536⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨684315,0,-234780,-174568,-264126,369460,12036,-56000,47192987209⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,26,-12,-1,-4,-10,-1193914⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-70,0,0,-494,0,23451225⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-26,12,0,4,10,65727536⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨118,28,80,0,22,26,17,22,14⟩,false,132,75,20,26,33478,3045,199955,2842,180264,29638,1534392,⟨787074,1023660,1839387,1970218,1762206,1880759⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨688458,0,-236586,-175970,-266197,372302,12279,-58730,47566519460⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-9,-1193790⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-546,0,18980892⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,9,65727412⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨688458,0,-236586,-175970,-266197,372302,12279,-58730,47566519460⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,26,-12,-1,-4,-9,-1193790⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-54,0,0,-546,0,18980892⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-26,12,0,4,9,65727412⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
