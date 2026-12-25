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
def r42 : Round := ⟨⟨118,28,80,0,23,25,12,23,24⟩,false,139,75,47,41,20948,3045,199955,2842,180264,31059,1611966,⟨825434,1074662,1960488,2035718,1685906,2280656⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨717459,0,-249228,-184581,-275997,392196,13112,-53955,50123829103⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1194816⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1296,0,42227136⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,2,13,65728438⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨717459,0,-249228,-184581,-275997,392196,13112,-53955,50123829103⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,25,-1,-1,-2,-13,-1194816⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-84,0,0,-1296,0,42227136⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-25,1,0,2,13,65728438⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,141,75,45,41,17368,3045,199955,2842,180264,31465,1634130,⟨836394,1089234,2049656,2095912,1708952,2311918⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨725745,0,-252840,-188588,-278936,397880,14791,-53550,50860754364⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1194893⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,33551112⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65728515⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨725745,0,-252840,-188588,-278936,397880,14791,-53550,50860754364⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1194893⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,33551112⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65728515⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,131,102,28,52,35267,3045,199955,2842,180264,29435,2298507,⟨932335,1016374,1801428,1925654,1699635,1342234⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703863,0,-84039,91510,-34715,104545,-22949,-9461,10549023150⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1096347⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,54202305⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65629969⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨703863,0,-84039,91510,-34715,104545,-22949,-9461,10549023150⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1096347⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-106,0,0,-957,0,54202305⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65629969⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,138,102,28,51,22738,3045,199955,2842,180264,30856,2414070,⟨977814,1067376,1889334,2021960,1785406,1411282⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733242,0,-89562,94520,-37298,111650,-21654,-10294,11411357518⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1096318⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,34285888⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65629940⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨733242,0,-89562,94520,-37298,111650,-21654,-10294,11411357518⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1096318⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-104,0,0,-957,0,34285888⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65629940⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,138,102,28,49,22738,3045,199955,2842,180264,30856,2414070,⟨977814,1067376,1921205,2021960,1785406,1411282⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733242,0,-89562,94520,-37298,111650,-22669,-10294,11411635222⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1096309⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,32967200⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65629931⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨733242,0,-89562,94520,-37298,111650,-22669,-10294,11411635222⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨102,0,0,34,-21,-10,-4,-8,-1096309⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-100,0,0,-986,0,32967200⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-102,0,0,-34,21,9,4,8,65629931⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,136,75,19,31,20123,3135,206570,2929,186441,30945,1621260,⟨821555,1072115,1896594,2063414,1652249,2157090⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨699615,0,-250560,-186729,-279346,395415,12095,-53010,50357001580⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1193843⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,12877440⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65727465⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨699615,0,-250560,-186729,-279346,395415,12095,-53010,50357001580⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-6,-1,-5,-15,-1193843⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-64,0,0,-500,0,12877440⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,6,0,5,15,65727465⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,139,66,60,1000000,14673,3135,206570,2929,186441,31563,1403964,⟨998858,1223945,1740550,1740550,1740550,2017042⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨679194,0,-225087,-137849,-213366,309513,0,0,44228638993⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-90075⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,894931894931⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64623697⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨679194,0,-225087,-137849,-213366,309513,0,0,44228638993⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨66,0,0,12,2,-4,0,0,-90075⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,894931894931⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64623697⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨118,29,107,9,28,25,8,28,13⟩,false,135,102,28,62,21939,3135,206570,2929,186441,30739,2423664,⟨972514,1064699,1855441,2017272,1782788,1410944⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨711714,0,-92185,92553,-39191,115835,-22603,-11428,11936484649⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-6,-8,-1096575⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-928,0,40078899⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,6,8,65630197⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨711714,0,-92185,92553,-39191,115835,-22603,-11428,11936484649⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨102,0,0,34,-21,-10,-6,-8,-1096575⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-126,0,0,-928,0,40078899⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-102,0,0,-34,21,9,6,8,65630197⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,113,75,30,146,68030,3066,206808,2862,186642,25914,1288056,⟨773052,990780,1205484,2275904,1459106,3361302⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨655494,0,-217728,-222650,-178408,320544,7946,13464,44455975766⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-470315⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,310003596⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64479653⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨655494,0,-217728,-222650,-178408,320544,7946,13464,44455975766⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,41,35,-1,-41,-31,-470315⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-294,0,0,-124,0,310003596⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-41,-35,0,41,31,64479653⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,112,75,36,267,64292,3161,213933,2954,193312,26138,1312752,⟨778708,1000930,1220044,2520978,1503539,2665608⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨647598,0,-222222,-265424,-144630,327894,46310,50333,45407318662⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-469763⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,637499640⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64479101⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨647598,0,-222222,-265424,-144630,327894,46310,50333,45407318662⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,48,0,-1,-48,-37,-469763⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-536,0,0,-148,0,637499640⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-48,0,0,48,37,64479101⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,132,11,60,1000000,14038,3379,231911,3165,210140,31413,160032,⟨1058626,1251575,1934100,1934100,1934100,2174629⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨185511,0,-192949,-54265,-177703,257550,0,0,36155837936⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-188689⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,856196856196⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64066956⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨185511,0,-192949,-54265,-177703,257550,0,0,36155837936⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨11,0,0,20,2,-6,0,0,-188689⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,856196856196⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64066956⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r53 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,132,11,93,1000375,18792,3315,228440,3103,206886,31087,154988,⟨1043636,1230083,1899606,1954619,1899606,2132991⟩⟩
theorem sound53 : r53.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r53.by_tests (by decide +kernel)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨186969,0,-186447,-40622,-178372,251058,-7161,-7161,34791303100⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-320486⟩ v ∨
    Row.Holds ⟨0,0,0,-2000752,0,0,-376,0,1766924113760⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64067682⟩ v := by
  have hh := r53.omitted v hc h sound53 rfl
  unfold Conflict at hh
  rw [show r53.margin = ⟨186969,0,-186447,-40622,-178372,251058,-7161,-7161,34791303100⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.floorRow = ⟨11,0,0,22,0,-6,-2,-2,-320486⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.lossRow = ⟨0,0,0,-2000752,0,0,-376,0,1766924113760⟩ by
        decide +kernel,
      show r53.ceilingRow = ⟨-11,0,0,-22,0,5,2,2,64067682⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,129,10,60,200,22995,3345,232190,3132,210395,30609,134898,⟨950495,1225183,1816609,1818829,1862240,2902211⟩⟩
theorem sound54 : r54.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r54.by_tests (by decide +kernel)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨171192,0,-274688,-226338,-287548,400896,2220,-43411,56298493624⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-330665⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,281917173⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63946790⟩ v := by
  have hh := r54.omitted v hc h sound54 rfl
  unfold Conflict at hh
  rw [show r54.margin = ⟨171192,0,-274688,-226338,-287548,400896,2220,-43411,56298493624⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.floorRow = ⟨10,0,0,12,26,-1,0,0,-330665⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.lossRow = ⟨0,0,0,-402,0,0,-976,0,281917173⟩ by
        decide +kernel,
      show r54.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63946790⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,132,75,91,80,11154,3441,239630,3225,217370,31737,1617120,⟨913487,1186622,2111786,2218085,1797276,2487335⟩⟩
theorem sound55 : r55.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r55.by_tests (by decide +kernel)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨763155,0,-273135,-206301,-300987,422475,11088,-55246,55256882782⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1043875⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,83104704⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64660000⟩ v := by
  have hh := r55.omitted v hc h sound55 rfl
  unfold Conflict at hh
  rw [show r55.margin = ⟨763155,0,-273135,-206301,-300987,422475,11088,-55246,55256882782⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1043875⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.lossRow = ⟨0,0,0,-162,0,0,-2484,0,83104704⟩ by
        decide +kernel,
      show r55.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64660000⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,118,75,78,63,48141,3277,228375,3066,206808,27964,1379244,⟨832010,1069520,1803294,1808210,1719813,2016180⟩⟩
theorem sound56 : r56.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r56.by_tests (by decide +kernel)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨718056,0,-237510,-179410,-263898,358722,4916,-51423,48280117706⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-816718⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,243390784⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64301772⟩ v := by
  have hh := r56.omitted v hc h sound56 rfl
  unfold Conflict at hh
  rw [show r56.margin = ⟨718056,0,-237510,-179410,-263898,358722,4916,-51423,48280117706⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.floorRow = ⟨75,0,0,20,-2,-1,0,-5,-816718⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.lossRow = ⟨0,0,0,-128,0,0,-1896,0,243390784⟩ by
        decide +kernel,
      show r56.ceilingRow = ⟨-75,0,0,-20,2,0,0,5,64301772⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,103,127,11,12,65233,3472,243536,3255,221030,25606,2617144,⟨744344,960074,1655649,1787486,1420114,1996617⟩⟩
theorem sound57 : r57.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r57.by_tests (by decide +kernel)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨634818,0,-215730,-161656,-234737,332010,3807,-42324,43591160730⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-992857⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,10176036⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64477911⟩ v := by
  have hh := r57.omitted v hc h sound57 rfl
  unfold Conflict at hh
  rw [show r57.margin = ⟨634818,0,-215730,-161656,-234737,332010,3807,-42324,43591160730⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.floorRow = ⟨127,0,0,26,-1,-1,-5,-16,-992857⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.lossRow = ⟨0,0,0,-26,0,0,-300,0,10176036⟩ by
        decide +kernel,
      show r57.ceilingRow = ⟨-127,0,0,-26,1,0,5,16,64477911⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,95,127,37,34,80549,3472,243536,3255,221030,23870,2431640,⟨692840,891650,1687568,1685435,1415594,1852033⟩⟩
theorem sound58 : r58.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r58.by_tests (by decide +kernel)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨599850,0,-198810,-149295,-214338,305970,-2133,-40469,40060078120⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-994236⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,107127510⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64479290⟩ v := by
  have hh := r58.omitted v hc h sound58 rfl
  unfold Conflict at hh
  rw [show r58.margin = ⟨599850,0,-198810,-149295,-214338,305970,-2133,-40469,40060078120⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-994236⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.lossRow = ⟨0,0,0,-70,0,0,-1178,0,107127510⟩ by
        decide +kernel,
      show r58.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64479290⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r59 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,128,75,30,27,17371,3472,243536,3255,221030,31031,1570440,⟨939950,1216175,2295287,2081560,1889872,2540083⟩⟩
theorem sound59 : r59.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r59.by_tests (by decide +kernel)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨756885,0,-276225,-213734,-303368,413385,3490,-56560,56478399945⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-637073⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,15076292⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64122127⟩ v := by
  have hh := r59.omitted v hc h sound59 rfl
  unfold Conflict at hh
  rw [show r59.margin = ⟨756885,0,-276225,-213734,-303368,413385,3490,-56560,56478399945⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.floorRow = ⟨75,0,0,21,5,-1,7,-8,-637073⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.lossRow = ⟨0,0,0,-56,0,0,-992,0,15076292⟩ by
        decide +kernel,
      show r59.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64122127⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,123,48,60,200,24220,3534,251441,3315,228440,30252,860688,⟨975353,1234259,1852785,1968459,1893866,2989650⟩⟩
theorem sound60 : r60.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r60.by_tests (by decide +kernel)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨591408,0,-258906,-189664,-264891,374178,-5334,-46415,52342254727⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-356757⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,296936898⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63579669⟩ v := by
  have hh := r60.omitted v hc h sound60 rfl
  unfold Conflict at hh
  rw [show r60.margin = ⟨591408,0,-258906,-189664,-264891,374178,-5334,-46415,52342254727⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-356757⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.lossRow = ⟨0,0,0,-402,0,0,-1098,0,296936898⟩ by
        decide +kernel,
      show r60.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63579669⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
