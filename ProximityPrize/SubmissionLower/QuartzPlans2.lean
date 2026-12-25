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
def r42 : Round := ⟨⟨118,28,80,0,23,25,12,23,24⟩,false,143,75,47,41,33789,3045,199955,2842,180264,31871,1656294,⟨847354,1103806,2012860,2090750,1731998,2343180⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨734031,0,-256452,-190169,-284301,403564,14148,-55571,51577028435⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1195616⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1296,0,68114592⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,2,13,65729238⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨734031,0,-256452,-190169,-284301,403564,14148,-55571,51577028435⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,25,-1,-1,-2,-13,-1195616⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-84,0,0,-1296,0,68114592⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-25,1,0,2,13,65729238⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,145,75,45,41,30209,3045,199955,2842,180264,32277,1678458,⟨858314,1118378,2103488,2151776,1755044,2374442⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨742317,0,-260064,-194196,-287220,409248,16011,-55146,52313566372⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1195693⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,58359924⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65729315⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨742317,0,-260064,-194196,-287220,409248,16011,-55146,52313566372⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1195693⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,58359924⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65729315⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,135,102,28,52,48108,3045,199955,2842,180264,30247,2364543,⟨958323,1045518,1851660,1980686,1748647,1381690⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨720651,0,-87195,93230,-36191,108605,-22209,-9937,11008910028⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1097417⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,73938922⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65631039⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨720651,0,-87195,93230,-36191,108605,-22209,-9937,11008910028⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1097417⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-106,0,0,-957,0,73938922⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65631039⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,142,102,28,51,35579,3045,199955,2842,180264,31668,2480106,⟨1003802,1096520,1939566,2076992,1834418,1450738⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨750030,0,-92718,96240,-38774,115710,-20914,-10770,11869747474⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1097388⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,53650116⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65631010⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨750030,0,-92718,96240,-38774,115710,-20914,-10770,11869747474⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1097388⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-104,0,0,-957,0,53650116⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65631010⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,142,102,28,49,35579,3045,199955,2842,180264,31668,2480106,⟨1003802,1096520,1972161,2076992,1834418,1450738⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨750030,0,-92718,96240,-38774,115710,-21841,-10770,11870032486⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1097379⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,51586650⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65631001⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨750030,0,-92718,96240,-38774,115710,-21841,-10770,11870032486⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨102,0,0,34,-21,-10,-4,-8,-1097379⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-100,0,0,-986,0,51586650⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-102,0,0,-34,21,9,4,8,65631001⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,140,75,19,31,32856,3135,206570,2929,186441,31769,1666764,⟨843795,1101779,1948458,2120274,1698369,2217554⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨715911,0,-257984,-192501,-287894,407131,12971,-54630,51851271368⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1194643⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,21026560⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65728265⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨715911,0,-257984,-192501,-287894,407131,12971,-54630,51851271368⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-6,-1,-5,-15,-1194643⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-64,0,0,-500,0,21026560⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,6,0,5,15,65728265⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,143,66,60,1000000,27406,3135,206570,2929,186441,32387,1442736,⟨1025202,1257005,1787986,1787986,1787986,2072562⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨694806,0,-231803,-142337,-219802,318757,0,0,45551222187⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-91025⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,1671645671644⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64624647⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨694806,0,-231803,-142337,-219802,318757,0,0,45551222187⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨66,0,0,12,2,-4,0,0,-91025⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,1671645671644⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64624647⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨118,29,107,9,28,25,8,28,13⟩,false,139,102,28,62,34673,3135,206570,2929,186441,31563,2491308,⟨998858,1094363,1905877,2073288,1832736,1451228⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨728118,0,-95505,94217,-40763,120135,-21967,-11952,12426707083⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-6,-8,-1097645⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-928,0,63343917⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,6,8,65631267⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨728118,0,-95505,94217,-40763,120135,-21967,-11952,12426707083⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨102,0,0,34,-21,-10,-6,-8,-1097645⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-126,0,0,-928,0,63343917⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-102,0,0,-34,21,9,6,8,65631267⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,117,75,30,146,80834,3066,206808,2862,186642,26730,1331208,⟨797760,1023264,1245636,2349408,1507494,3470886⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨673542,0,-225504,-230214,-185928,331992,7842,13284,46049561954⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-471185⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,368351424⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64480523⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨673542,0,-225504,-230214,-185928,331992,7842,13284,46049561954⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,41,35,-1,-41,-31,-471185⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-294,0,0,-124,0,368351424⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-41,-35,0,41,31,64480523⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,116,75,36,267,76990,3161,213933,2954,193312,26966,1357080,⟨803764,1033994,1261004,2602498,1553767,2753984⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨665370,0,-230230,-274136,-151486,339710,47126,50989,47050561930⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-470633⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,763413008⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64479971⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨665370,0,-230230,-274136,-151486,339710,47126,50989,47050561930⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,48,0,-1,-48,-37,-470633⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-536,0,0,-148,0,763413008⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-48,0,0,48,37,64479971⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,136,11,60,1000000,26487,3379,231911,3165,210140,32269,164856,⟨1087770,1286975,1989180,1989180,1989180,2237301⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨190103,0,-199205,-56825,-183583,265930,0,0,37344287580⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-189729⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,1615586615585⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64067996⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨190103,0,-199205,-56825,-183583,265930,0,0,37344287580⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨11,0,0,20,2,-6,0,0,-189729⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,1615586615585⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64067996⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r53 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,146,11,93,1000375,12612,3315,228440,3103,206886,34055,171340,⟨1144310,1351925,2089040,2149345,2089040,2348213⟩⟩
theorem sound53 : r53.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r53.by_tests (by decide +kernel)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨203265,0,-207615,-48210,-198868,279660,-7805,-7805,38876405520⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-321526⟩ v ∨
    Row.Holds ⟨0,0,0,-2000752,0,0,-376,0,1185785687840⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64068722⟩ v := by
  have hh := r53.omitted v hc h sound53 rfl
  unfold Conflict at hh
  rw [show r53.margin = ⟨203265,0,-207615,-48210,-198868,279660,-7805,-7805,38876405520⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.floorRow = ⟨11,0,0,22,0,-6,-2,-2,-321526⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.lossRow = ⟨0,0,0,-2000752,0,0,-376,0,1185785687840⟩ by
        decide +kernel,
      show r53.ceilingRow = ⟨-11,0,0,-22,0,5,2,2,64068722⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,133,10,60,200,35480,3345,232190,3132,210395,31461,139062,⟨977315,1260587,1869301,1871785,1916588,2986727⟩⟩
theorem sound54 : r54.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r54.by_tests (by decide +kernel)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨175548,0,-283272,-233666,-296956,413424,2484,-44803,58058271736⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-331565⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,434995758⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63947690⟩ v := by
  have hh := r54.omitted v hc h sound54 rfl
  unfold Conflict at hh
  rw [show r54.margin = ⟨175548,0,-283272,-233666,-296956,413424,2484,-44803,58058271736⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.floorRow = ⟨10,0,0,12,26,-1,0,0,-331565⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.lossRow = ⟨0,0,0,-402,0,0,-976,0,434995758⟩ by
        decide +kernel,
      show r54.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63947690⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,136,75,91,80,23532,3441,239630,3225,217370,32601,1663800,⟨938771,1220246,2170822,2280753,1848708,2558699⟩⟩
theorem sound55 : r55.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r55.by_tests (by decide +kernel)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781275,0,-281475,-212881,-310547,435375,12128,-56970,56947258786⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1044735⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,175345560⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64660860⟩ v := by
  have hh := r55.omitted v hc h sound55 rfl
  unfold Conflict at hh
  rw [show r55.margin = ⟨781275,0,-281475,-212881,-310547,435375,12128,-56970,56947258786⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1044735⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.lossRow = ⟨0,0,0,-162,0,0,-2484,0,175345560⟩ by
        decide +kernel,
      show r55.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64660860⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,122,75,78,63,60697,3277,228375,3066,206808,28808,1423572,⟨857530,1103160,1859522,1865198,1774397,2080696⟩⟩
theorem sound56 : r56.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r56.by_tests (by decide +kernel)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737028,0,-245630,-185878,-273114,370986,5676,-53239,49936742166⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-817598⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,306873920⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64302652⟩ v := by
  have hh := r56.omitted v hc h sound56 rfl
  unfold Conflict at hh
  rw [show r56.margin = ⟨737028,0,-245630,-185878,-273114,370986,5676,-53239,49936742166⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.floorRow = ⟨75,0,0,20,-2,-1,0,-5,-817598⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.lossRow = ⟨0,0,0,-128,0,0,-1896,0,306873920⟩ by
        decide +kernel,
      show r56.ceilingRow = ⟨-75,0,0,-20,2,0,0,5,64302652⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,107,127,11,12,77575,3472,243536,3255,221030,26474,2709896,⟨770096,994286,1713933,1850966,1471386,2068909⟩⟩
theorem sound57 : r57.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r57.by_tests (by decide +kernel)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨652302,0,-224190,-168356,-244417,345030,4663,-44004,45317211290⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-993727⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,12101388⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64478781⟩ v := by
  have hh := r57.omitted v hc h sound57 rfl
  unfold Conflict at hh
  rw [show r57.margin = ⟨652302,0,-224190,-168356,-244417,345030,4663,-44004,45317211290⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.floorRow = ⟨127,0,0,26,-1,-1,-5,-16,-993727⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.lossRow = ⟨0,0,0,-26,0,0,-300,0,12101388⟩ by
        decide +kernel,
      show r57.ceilingRow = ⟨-127,0,0,-26,1,0,5,16,64478781⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,99,127,37,34,92891,3472,243536,3255,221030,24738,2524392,⟨718592,925862,1750532,1749803,1470554,1924325⟩⟩
theorem sound58 : r58.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r58.by_tests (by decide +kernel)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨617334,0,-207270,-156015,-223998,318990,-729,-42345,41786442028⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-995106⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,123542370⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64480160⟩ v := by
  have hh := r58.omitted v hc h sound58 rfl
  unfold Conflict at hh
  rw [show r58.margin = ⟨617334,0,-207270,-156015,-223998,318990,-729,-42345,41786442028⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-995106⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.lossRow = ⟨0,0,0,-70,0,0,-1178,0,123542370⟩ by
        decide +kernel,
      show r58.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64480160⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r59 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,132,75,30,27,29713,3472,243536,3255,221030,31899,1617120,⟨966650,1251575,2360611,2142228,1945412,2614979⟩⟩
theorem sound59 : r59.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r59.by_tests (by decide +kernel)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775305,0,-284925,-220774,-313256,426405,4910,-58376,58259400775⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-637963⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,25789148⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64123017⟩ v := by
  have hh := r59.omitted v hc h sound59 rfl
  unfold Conflict at hh
  rw [show r59.margin = ⟨775305,0,-284925,-220774,-313256,426405,4910,-58376,58259400775⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.floorRow = ⟨75,0,0,21,5,-1,7,-8,-637963⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.lossRow = ⟨0,0,0,-56,0,0,-992,0,25789148⟩ by
        decide +kernel,
      show r59.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64123017⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,127,48,60,200,36490,3534,251441,3315,228440,31128,887712,⟨1003997,1271471,1908773,2028091,1951550,3080454⟩⟩
theorem sound60 : r60.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r60.by_tests (by decide +kernel)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨606432,0,-267474,-196316,-274163,386562,-5194,-47971,54080989903⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-357707⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,447379368⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63580619⟩ v := by
  have hh := r60.omitted v hc h sound60 rfl
  unfold Conflict at hh
  rw [show r60.margin = ⟨606432,0,-267474,-196316,-274163,386562,-5194,-47971,54080989903⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-357707⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.lossRow = ⟨0,0,0,-402,0,0,-1098,0,447379368⟩ by
        decide +kernel,
      show r60.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63580619⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
