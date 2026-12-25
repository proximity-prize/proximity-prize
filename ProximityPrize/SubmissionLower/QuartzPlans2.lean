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
def r38 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,125,11,60,1000000,7253,3379,231911,3165,210140,29915,151590,⟨1007624,1189625,1837710,1837710,1837710,2064953⟩⟩
theorem sound38 : r38.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r38.by_tests (by decide +kernel)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨177475,0,-182001,-49785,-167413,242885,0,0,34107545119⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-185673⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64063940⟩ v := by
  have hh := r38.omitted v hc h sound38 rfl
  unfold Conflict at hh
  rw [show r38.margin = ⟨177475,0,-182001,-49785,-167413,242885,0,0,34107545119⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.floorRow = ⟨11,0,0,20,2,-6,0,0,-185673⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r38.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ by
        decide +kernel,
      show r38.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64063940⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r39 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,132,66,60,1000000,7389,3135,206570,2929,186441,30121,1336113,⟨952756,1166090,1657537,1657537,1657537,1919882⟩⟩
theorem sound39 : r39.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r39.by_tests (by decide +kernel)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨651873,0,-213334,-129995,-202103,293336,0,0,41943258371⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-87320⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64620942⟩ v := by
  have hh := r39.omitted v hc h sound39 rfl
  unfold Conflict at hh
  rw [show r39.margin = ⟨651873,0,-213334,-129995,-202103,293336,0,0,41943258371⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.floorRow = ⟨66,0,0,12,2,-4,0,0,-87320⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r39.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ by
        decide +kernel,
      show r39.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64620942⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r51 : Round := ⟨⟨122,28,85,0,14,21,7,14,72⟩,false,131,75,16,41,9607,3161,213933,2954,193312,30071,1523310,⟨863749,1116729,1731677,1940177,1568328,3746584⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨732015,0,-252980,-191957,-272786,384020,-1997,-49145,51574092955⟩ v ∨
    Row.Holds ⟨75,0,0,21,51,-1,-7,-14,-824138⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-306,0,6857970⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-51,0,7,14,64833476⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨732015,0,-252980,-191957,-272786,384020,-1997,-49145,51574092955⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,21,51,-1,-7,-14,-824138⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-84,0,0,-306,0,6857970⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-21,-51,0,7,14,64833476⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨126,29,88,0,23,36,8,23,70⟩,false,125,75,17,25,9140,3375,235970,3161,213933,29911,1496124,⟨889787,1148699,2026277,2450178,1634661,3717200⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨747201,0,-258912,-224683,-250048,391964,35058,-21991,52812851515⟩ v ∨
    Row.Holds ⟨75,0,0,36,34,-1,-13,-28,-813111⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-486,0,4276584⟩ v ∨
    Row.Holds ⟨-75,0,0,-36,-34,0,13,28,64298165⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨747201,0,-258912,-224683,-250048,391964,35058,-21991,52812851515⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨75,0,0,36,34,-1,-13,-28,-813111⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-52,0,0,-486,0,4276584⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-75,0,0,-36,-34,0,13,28,64298165⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r144 : Round := ⟨⟨90,21,65,1,21,20,6,21,6⟩,false,148,129,10,88,71069,1771,88550,1617,77231,24409,2991435,⟨523943,664790,1260988,1271572,979228,1056299⟩⟩
theorem sound144 : r144.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r144.by_tests (by decide +kernel)
theorem miss144 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨157326,0,-140847,-94193,-150862,213290,10584,-24973,27856423643⟩ v ∨
    Row.Holds ⟨129,0,0,21,-15,-2,0,-13,-723482⟩ v ∨
    Row.Holds ⟨0,0,0,-178,0,0,-275,0,69574593⟩ v ∨
    Row.Holds ⟨-129,0,0,-21,15,1,0,13,68927092⟩ v := by
  have hh := r144.omitted v hc h sound144 rfl
  unfold Conflict at hh
  rw [show r144.margin = ⟨157326,0,-140847,-94193,-150862,213290,10584,-24973,27856423643⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r144.floorRow = ⟨129,0,0,21,-15,-2,0,-13,-723482⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r144.lossRow = ⟨0,0,0,-178,0,0,-275,0,69574593⟩ by
        decide +kernel,
      show r144.ceilingRow = ⟨-129,0,0,-21,15,1,0,13,68927092⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r145 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,119,68,36,14,71593,2405,139360,2225,123950,23645,1122524,⟨586094,760144,1408772,1416020,1117003,1257335⟩⟩
theorem sound145 : r145.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r145.by_tests (by decide +kernel)
theorem miss145 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨485336,0,-174050,-135686,-195990,262550,7248,-32013,35399657874⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-605634⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,39733005⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66974250⟩ v := by
  have hh := r145.omitted v hc h sound145 rfl
  unfold Conflict at hh
  rw [show r145.margin = ⟨485336,0,-174050,-135686,-195990,262550,7248,-32013,35399657874⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r145.floorRow = ⟨68,0,0,22,-15,-1,0,-14,-605634⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r145.lossRow = ⟨0,0,0,-30,0,0,-962,0,39733005⟩ by
        decide +kernel,
      show r145.ceilingRow = ⟨-68,0,0,-22,15,0,0,14,66974250⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r146 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,128,36,42,32,60049,2353,133978,2175,118975,24959,540048,⟨699345,763030,1414024,1344966,1331244,1396776⟩⟩
theorem sound146 : r146.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r146.by_tests (by decide +kernel)
theorem miss146 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨358476,0,-63685,66998,-1892,76553,-19140,-11237,8122632535⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-791286⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,85206693⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67422044⟩ v := by
  have hh := r146.omitted v hc h sound146 rfl
  unfold Conflict at hh
  rw [show r146.margin = ⟨358476,0,-63685,66998,-1892,76553,-19140,-11237,8122632535⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r146.floorRow = ⟨36,0,0,26,2,-9,2,-1,-791286⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r146.lossRow = ⟨0,0,0,-66,0,0,-1376,0,85206693⟩ by
        decide +kernel,
      show r146.ceilingRow = ⟨-36,0,0,-26,-2,8,-2,1,67422044⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r147 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,124,75,15,24,51732,2639,164866,2450,147575,25886,1328700,⟨708285,911235,1553662,1639287,1392664,1859852⟩⟩
theorem sound147 : r147.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r147.by_tests (by decide +kernel)
theorem miss147 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨612750,0,-202950,-158560,-220565,301350,7967,-38123,41477473175⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-535809⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,20692000⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65724786⟩ v := by
  have hh := r147.omitted v hc h sound147 rfl
  unfold Conflict at hh
  rw [show r147.margin = ⟨612750,0,-202950,-158560,-220565,301350,7967,-38123,41477473175⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r147.floorRow = ⟨75,0,0,22,0,-1,-3,-11,-535809⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r147.lossRow = ⟨0,0,0,-50,0,0,-368,0,20692000⟩ by
        decide +kernel,
      show r147.ceilingRow = ⟨-75,0,0,-22,0,0,3,11,65724786⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r148 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,108,36,88,53,96489,2275,129025,2100,114400,21000,442296,⟨588496,636772,1232135,1207783,1108822,1159443⟩⟩
theorem sound148 : r148.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r148.by_tests (by decide +kernel)
theorem miss148 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨313704,0,-48276,58989,6340,56700,-24352,-6039,5605510476⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-793444⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,463716522⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67424202⟩ v := by
  have hh := r148.omitted v hc h sound148 rfl
  unfold Conflict at hh
  rw [show r148.margin = ⟨313704,0,-48276,58989,6340,56700,-24352,-6039,5605510476⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r148.floorRow = ⟨36,0,0,30,-2,-9,0,-5,-793444⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r148.lossRow = ⟨0,0,0,-108,0,0,-3026,0,463716522⟩ by
        decide +kernel,
      show r148.ceilingRow = ⟨-36,0,0,-30,2,8,0,5,67424202⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r149 : Round := ⟨⟨102,23,94,8,23,20,10,23,28⟩,false,120,36,87,78,83360,2196,124048,2024,109802,22664,472944,⟨636865,687958,1158488,1257251,1220933,1250743⟩⟩
theorem sound149 : r149.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r149.by_tests (by decide +kernel)
theorem miss149 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨342960,0,-51093,65299,6508,59544,-14557,-9010,5883140554⟩ v ∨
    Row.Holds ⟨36,0,0,28,0,-9,-5,-2,-793444⟩ v ∨
    Row.Holds ⟨0,0,0,-158,0,0,-2376,0,579504816⟩ v ∨
    Row.Holds ⟨-36,0,0,-28,0,8,5,2,67424202⟩ v := by
  have hh := r149.omitted v hc h sound149 rfl
  unfold Conflict at hh
  rw [show r149.margin = ⟨342960,0,-51093,65299,6508,59544,-14557,-9010,5883140554⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r149.floorRow = ⟨36,0,0,28,0,-9,-5,-2,-793444⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r149.lossRow = ⟨0,0,0,-158,0,0,-2376,0,579504816⟩ by
        decide +kernel,
      show r149.ceilingRow = ⟨-36,0,0,-28,0,8,5,2,67424202⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r150 : Round := ⟨⟨102,25,95,8,20,20,7,20,28⟩,false,117,36,38,36,77291,2353,133978,2175,118975,23001,494772,⟨657901,716602,1135116,1302602,1194491,1304100⟩⟩
theorem sound150 : r150.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r150.by_tests (by decide +kernel)
theorem miss150 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨333264,0,-58701,58028,-1498,68292,-16522,-6894,7557989004⟩ v ∨
    Row.Holds ⟨36,0,0,28,0,-9,-8,-5,-612548⟩ v ∨
    Row.Holds ⟨0,0,0,-74,0,0,-936,0,111528027⟩ v ∨
    Row.Holds ⟨-36,0,0,-28,0,8,8,5,67243306⟩ v := by
  have hh := r150.omitted v hc h sound150 rfl
  unfold Conflict at hh
  rw [show r150.margin = ⟨333264,0,-58701,58028,-1498,68292,-16522,-6894,7557989004⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r150.floorRow = ⟨36,0,0,28,0,-9,-8,-5,-612548⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r150.lossRow = ⟨0,0,0,-74,0,0,-936,0,111528027⟩ by
        decide +kernel,
      show r150.ceilingRow = ⟨-36,0,0,-28,0,8,8,5,67243306⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r151 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,147,45,31,7,51560,2052,109720,1886,96623,26288,760242,⟨642514,779410,1389196,1392031,1288897,1437600⟩⟩
theorem sound151 : r151.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r151.by_tests (by decide +kernel)
theorem miss151 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨422718,0,-136896,-60573,-124433,196492,2835,-28306,26077461866⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-594266⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-800,0,13198848⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68011450⟩ v := by
  have hh := r151.omitted v hc h sound151 rfl
  unfold Conflict at hh
  rw [show r151.margin = ⟨422718,0,-136896,-60573,-124433,196492,2835,-28306,26077461866⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r151.floorRow = ⟨45,0,0,21,-3,-4,0,-5,-594266⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r151.lossRow = ⟨0,0,0,-16,0,0,-800,0,13198848⟩ by
        decide +kernel,
      show r151.ceilingRow = ⟨-45,0,0,-21,3,3,0,5,68011450⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r152 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,143,87,11,74,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1707023,1605596,1254795,1665361⟩⟩
theorem sound152 : r152.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r152.by_tests (by decide +kernel)
theorem miss152 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,11105,-43061,40600621153⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1094630⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,28845900⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67332175⟩ v := by
  have hh := r152.omitted v hc h sound152 rfl
  unfold Conflict at hh
  rw [show r152.margin = ⟨590367,0,-202350,-148545,-228563,319500,11105,-43061,40600621153⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r152.floorRow = ⟨87,0,0,21,-6,-1,4,-14,-1094630⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r152.lossRow = ⟨0,0,0,-150,0,0,-348,0,28845900⟩ by
        decide +kernel,
      show r152.ceilingRow = ⟨-87,0,0,-21,6,0,-4,14,67332175⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r153 : Round := ⟨⟨105,25,71,0,26,21,7,26,15⟩,false,147,87,25,74,25676,2431,142090,2250,126475,28857,1906716,⟨681232,889282,1781112,1648188,1288431,1710165⟩⟩
theorem sound153 : r153.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r153.by_tests (by decide +kernel)
theorem miss153 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨603843,0,-208050,-152909,-235119,328500,11361,-44241,41749648344⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-14,-1095079⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-780,0,50064300⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,14,67332624⟩ v := by
  have hh := r153.omitted v hc h sound153 rfl
  unfold Conflict at hh
  rw [show r153.margin = ⟨603843,0,-208050,-152909,-235119,328500,11361,-44241,41749648344⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r153.floorRow = ⟨87,0,0,21,-6,-1,5,-14,-1095079⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r153.lossRow = ⟨0,0,0,-150,0,0,-780,0,50064300⟩ by
        decide +kernel,
      show r153.ceilingRow = ⟨-87,0,0,-21,6,0,-5,14,67332624⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r154 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,150,87,23,97,20894,2431,142090,2250,126475,29400,1943850,⟨694225,906550,1814883,1680132,1403805,1743768⟩⟩
theorem sound154 : r154.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r154.by_tests (by decide +kernel)
theorem miss154 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42604840125⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1095625⟩ v ∨
    Row.Holds ⟨0,0,0,-196,0,0,-720,0,49137984⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67333170⟩ v := by
  have hh := r154.omitted v hc h sound154 rfl
  unfold Conflict at hh
  rw [show r154.margin = ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42604840125⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r154.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1095625⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r154.lossRow = ⟨0,0,0,-196,0,0,-720,0,49137984⟩ by
        decide +kernel,
      show r154.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67333170⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r155 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,143,87,6,68,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1736084,1605596,1340973,1665361⟩⟩
theorem sound155 : r155.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r155.by_tests (by decide +kernel)
theorem miss155 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40606275886⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1094429⟩ v ∨
    Row.Holds ⟨0,0,0,-138,0,0,-210,0,15480633⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67331974⟩ v := by
  have hh := r155.omitted v hc h sound155 rfl
  unfold Conflict at hh
  rw [show r155.margin = ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40606275886⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r155.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1094429⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r155.lossRow = ⟨0,0,0,-138,0,0,-210,0,15480633⟩ by
        decide +kernel,
      show r155.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67331974⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r156 : Round := ⟨⟨118,29,107,9,28,25,8,28,13⟩,false,126,102,28,62,18289,3135,206570,2929,186441,28885,2271465,⟨913240,997955,1741960,1891236,1670405,1320305⟩⟩
theorem sound156 : r156.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r156.by_tests (by decide +kernel)
theorem miss156 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨674805,0,-84715,88809,-35654,106160,-24034,-10249,10847126405⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-6,-8,-1093472⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-928,0,33410349⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,6,8,65627094⟩ v := by
  have hh := r156.omitted v hc h sound156 rfl
  unfold Conflict at hh
  rw [show r156.margin = ⟨674805,0,-84715,88809,-35654,106160,-24034,-10249,10847126405⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r156.floorRow = ⟨102,0,0,34,-21,-10,-6,-8,-1093472⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r156.lossRow = ⟨0,0,0,-126,0,0,-928,0,33410349⟩ by
        decide +kernel,
      show r156.ceilingRow = ⟨-102,0,0,-34,21,9,6,8,65627094⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r157 : Round := ⟨⟨105,25,71,0,27,21,8,27,15⟩,false,146,87,20,74,27270,2431,142090,2250,126475,28676,1894338,⟨676901,883526,1799638,1637540,1308980,1698964⟩⟩
theorem sound157 : r157.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r157.by_tests (by decide +kernel)
theorem miss157 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨600474,0,-206625,-151818,-233480,326250,9958,-44228,41460265953⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,6,-13,-1095043⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-651,0,42947100⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-6,13,67332588⟩ v := by
  have hh := r157.omitted v hc h sound157 rfl
  unfold Conflict at hh
  rw [show r157.margin = ⟨600474,0,-206625,-151818,-233480,326250,9958,-44228,41460265953⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r157.floorRow = ⟨87,0,0,21,-6,-1,6,-13,-1095043⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r157.lossRow = ⟨0,0,0,-150,0,0,-651,0,42947100⟩ by
        decide +kernel,
      show r157.ceilingRow = ⟨-87,0,0,-21,6,0,-6,13,67332588⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r158 : Round := ⟨⟨110,26,75,0,23,21,7,23,20⟩,false,139,10,9,36,25087,2646,161910,2457,144846,28728,131067,⟨719226,936300,1746867,1700317,1343354,1914139⟩⟩
theorem sound158 : r158.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r158.by_tests (by decide +kernel)
theorem miss158 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨156213,0,-217074,-160729,-242550,339066,10906,-45229,43811844038⟩ v ∨
    Row.Holds ⟨10,0,0,21,-1,-1,2,-14,-1035095⟩ v ∨
    Row.Holds ⟨0,0,0,-74,0,0,-270,0,9281450⟩ v ∨
    Row.Holds ⟨-10,0,0,-21,1,0,-2,14,66617285⟩ v := by
  have hh := r158.omitted v hc h sound158 rfl
  unfold Conflict at hh
  rw [show r158.margin = ⟨156213,0,-217074,-160729,-242550,339066,10906,-45229,43811844038⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r158.floorRow = ⟨10,0,0,21,-1,-1,2,-14,-1035095⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r158.lossRow = ⟨0,0,0,-74,0,0,-270,0,9281450⟩ by
        decide +kernel,
      show r158.ceilingRow = ⟨-10,0,0,-21,1,0,-2,14,66617285⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r159 : Round := ⟨⟨108,26,73,0,22,24,9,22,19⟩,false,138,24,30,21,29672,2592,155997,2405,139360,28211,369780,⟨683568,891945,1654311,1723892,1343841,1814424⟩⟩
theorem sound159 : r159.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r159.by_tests (by decide +kernel)
theorem miss159 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨307284,0,-208377,-154883,-231587,329485,13159,-43114,41823834010⟩ v ∨
    Row.Holds ⟨24,0,0,24,-5,-1,-2,-15,-1130000⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-806,0,20234940⟩ v ∨
    Row.Holds ⟨-24,0,0,-24,5,0,2,15,66974332⟩ v := by
  have hh := r159.omitted v hc h sound159 rfl
  unfold Conflict at hh
  rw [show r159.margin = ⟨307284,0,-208377,-154883,-231587,329485,13159,-43114,41823834010⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r159.floorRow = ⟨24,0,0,24,-5,-1,-2,-15,-1130000⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r159.lossRow = ⟨0,0,0,-44,0,0,-806,0,20234940⟩ by
        decide +kernel,
      show r159.ceilingRow = ⟨-24,0,0,-24,5,0,2,15,66974332⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
