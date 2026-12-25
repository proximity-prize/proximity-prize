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
def r2 : Round := ⟨⟨84,20,58,0,24,15,6,24,18⟩,false,157,61,22,50,74417,1575,73640,1430,63660,24195,1077267,⟨474497,619577,1301108,1092367,904012,1325835⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨398628,0,-145080,-109865,-160883,223080,9014,-29400,29234706772⟩ v ∨
    Row.Holds ⟨61,0,0,15,3,-1,9,-9,-661592⟩ v ∨
    Row.Holds ⟨0,0,0,-102,0,0,-644,0,87288795⟩ v ∨
    Row.Holds ⟨-61,0,0,-15,-3,0,-9,9,69651628⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨398628,0,-145080,-109865,-160883,223080,9014,-29400,29234706772⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨61,0,0,15,3,-1,9,-9,-661592⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-102,0,0,-644,0,87288795⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-61,0,0,-15,-3,0,-9,9,69651628⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r3 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,124,75,21,85,46062,2727,170982,2535,153270,26343,1367712,⟨719961,929430,1691601,1700022,1368546,1901203⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42789443384⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-537461⟩ v ∨
    Row.Holds ⟨0,0,0,-172,0,0,-594,0,87145520⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65726438⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42789443384⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-537461⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-172,0,0,-594,0,87145520⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65726438⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r4 : Round := ⟨⟨104,25,84,4,0,17,13,0,16⟩,false,113,14,63,18,81104,2405,139360,2225,123950,22565,154490,⟨597413,708789,797173,1214359,1240773,1196645⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨161420,0,-111376,-31705,-95111,158940,-56679,-26414,20451334113⟩ v ∨
    Row.Holds ⟨14,0,0,21,-5,-5,-21,0,-740043⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-256,0,98620032⟩ v ∨
    Row.Holds ⟨-14,0,0,-21,5,4,21,0,67108659⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨161420,0,-111376,-31705,-95111,158940,-56679,-26414,20451334113⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨14,0,0,21,-5,-5,-21,0,-740043⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-38,0,0,-256,0,98620032⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-14,0,0,-21,5,4,21,0,67108659⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r5 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,114,76,52,41,81993,2353,133978,2175,118975,22467,1248564,⟨563464,730139,1261079,1265624,1072128,1382184⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,34012413969⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-344066⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66974824⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,34012413969⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-344066⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66974824⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r6 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,206,65,55,114,44457,1273,53181,1143,45192,27923,1417740,⟨623986,609414,1376761,1309631,1158044,1242398⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10281742161⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-802742⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70972417⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10281742161⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨65,0,0,31,2,-11,2,-5,-802742⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70972417⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r7 : Round := ⟨⟨96,23,76,3,24,21,10,24,26⟩,false,136,45,69,25,67626,2052,109720,1886,96623,24462,704835,⟨597469,723739,1366073,1368308,1196365,1526557⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨395955,0,-126270,-57481,-109325,181224,2235,-23753,23961814587⟩ v ∨
    Row.Holds ⟨45,0,0,24,2,-4,0,-8,-595862⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-1960,0,123075680⟩ v ∨
    Row.Holds ⟨-45,0,0,-24,-2,3,0,8,68013046⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨395955,0,-126270,-57481,-109325,181224,2235,-23753,23961814587⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨45,0,0,24,2,-4,0,-8,-595862⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-52,0,0,-1960,0,123075680⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-45,0,0,-24,-2,3,0,8,68013046⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r8 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,149,129,31,71,69716,1771,88550,1617,77231,24563,3010530,⟨527282,669095,1395847,1228896,1036247,1063235⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28035936816⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-724076⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,160621056⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68927686⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28035936816⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-724076⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-144,0,0,-960,0,160621056⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68927686⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r10 : Round := ⟨⟨82,20,69,4,25,21,5,25,14⟩,false,174,11,64,62,56217,1533,70133,1390,60480,26272,144284,⟨567974,666232,1336560,1345056,1039377,1122914⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨144708,0,-98258,-22024,-66850,135382,8496,-9585,17415423790⟩ v ∨
    Row.Holds ⟨11,0,0,25,-11,-5,0,-12,-535058⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-1885,0,230200425⟩ v ∨
    Row.Holds ⟨-11,0,0,-25,11,4,0,12,69787236⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨144708,0,-98258,-22024,-66850,135382,8496,-9585,17415423790⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨11,0,0,25,-11,-5,0,-12,-535058⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-126,0,0,-1885,0,230200425⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-11,0,0,-25,11,4,0,12,69787236⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r11 : Round := ⟨⟨103,24,76,1,22,21,9,22,11⟩,false,116,35,36,25,82918,2300,131600,2124,116776,22540,458040,⟨575440,726840,1325660,1329314,1108213,1241592⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨330860,0,-151400,-106594,-160218,221720,3654,-26839,30363302880⟩ v ∨
    Row.Holds ⟨35,0,0,22,-11,-2,0,-11,-463739⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-962,0,79765192⟩ v ∨
    Row.Holds ⟨-35,0,0,-22,11,1,0,11,66963426⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨330860,0,-151400,-106594,-160218,221720,3654,-26839,30363302880⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨35,0,0,22,-11,-2,0,-11,-463739⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-52,0,0,-962,0,79765192⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-35,0,0,-22,11,1,0,11,66963426⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r14 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,116,36,63,57,84164,2275,129025,2100,114400,22400,474120,⟨628120,680940,1265191,1222207,1186110,1241243⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6316586020⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-792574⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67423332⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6316586020⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨36,0,0,27,1,-9,1,-2,-792574⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67423332⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r16 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,195,35,84,194,18975,1639,77000,1491,66710,30351,681996,⟨629171,824723,1451850,1466188,1495207,1621840⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39805735804⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-307412⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69297448⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39805735804⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-307412⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69297448⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r17 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,190,64,53,143,62700,1273,53181,1143,45192,25843,1283140,⟨415228,546205,1296168,1104722,850623,1250243⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25372416816⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1091371⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71261046⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25372416816⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1091371⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71261046⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r21 : Round := ⟨⟨103,25,71,0,18,21,6,18,16⟩,false,136,45,37,27,46077,2379,136656,2200,121450,26544,753885,⟨633591,825966,1440658,1529214,1169144,1611253⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨440595,0,-192375,-145824,-214759,297000,8924,-38090,38921398538⟩ v ∨
    Row.Holds ⟨45,0,0,21,-5,-1,-3,-15,-831626⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-836,0,49023800⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,5,0,3,15,67331313⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨440595,0,-192375,-145824,-214759,297000,8924,-38090,38921398538⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨45,0,0,21,-5,-1,-3,-15,-831626⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-56,0,0,-836,0,49023800⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-45,0,0,-21,5,0,3,15,67331313⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r22 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,124,102,28,52,27797,3045,199955,2842,180264,28014,2182944,⟨886856,965372,1713522,1829348,1613864,1273186⟩⟩
theorem sound22 : r22.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r22.by_tests (by decide +kernel)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9774511048⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1093244⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,42720915⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65626866⟩ v := by
  have hh := r22.omitted v hc h sound22 rfl
  unfold Conflict at hh
  rw [show r22.margin = ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9774511048⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1093244⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r22.lossRow = ⟨0,0,0,-106,0,0,-957,0,42720915⟩ by
        decide +kernel,
      show r22.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65626866⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r23 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,143,87,23,99,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1736084,1605596,1340973,1665361⟩⟩
theorem sound23 : r23.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r23.by_tests (by decide +kernel)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40571165902⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1095677⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,76922400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67333222⟩ v := by
  have hh := r23.omitted v hc h sound23 rfl
  unfold Conflict at hh
  rw [show r23.margin = ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40571165902⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1095677⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r23.lossRow = ⟨0,0,0,-200,0,0,-720,0,76922400⟩ by
        decide +kernel,
      show r23.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67333222⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r37 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,116,48,60,200,17746,3534,251441,3315,228440,28719,813396,⟨925226,1169138,1754806,1864103,1792919,2830743⟩⟩
theorem sound37 : r37.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r37.by_tests (by decide +kernel)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49326838714⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-354002⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63576914⟩ v := by
  have hh := r37.omitted v hc h sound37 rfl
  unfold Conflict at hh
  rw [show r37.margin = ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49326838714⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-354002⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r37.lossRow = ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ by
        decide +kernel,
      show r37.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63576914⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r40 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,124,75,11,25,46062,2727,170982,2535,153270,26343,1367712,⟨719961,929430,1691601,1700022,1368546,1901203⟩⟩
theorem sound40 : r40.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r40.by_tests (by decide +kernel)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42831855614⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-535851⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,14370720⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65724828⟩ v := by
  have hh := r40.omitted v hc h sound40 rfl
  unfold Conflict at hh
  rw [show r40.margin = ⟨608013,0,-209469,-164703,-227524,311805,8421,-37326,42831855614⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.floorRow = ⟨75,0,0,23,-1,-1,0,-14,-535851⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r40.lossRow = ⟨0,0,0,-52,0,0,-324,0,14370720⟩ by
        decide +kernel,
      show r40.ceilingRow = ⟨-75,0,0,-23,1,0,0,14,65724828⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r41 : Round := ⟨⟨114,26,79,0,24,19,13,24,24⟩,false,141,75,36,67,15811,2754,174060,2561,156130,29774,1546110,⟨793752,1028532,1909784,1771657,1644703,2179912⟩⟩
theorem sound41 : r41.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r41.by_tests (by decide +kernel)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47736670984⟩ v ∨
    Row.Holds ⟨75,0,0,19,5,-1,5,-6,-847016⟩ v ∨
    Row.Holds ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ v ∨
    Row.Holds ⟨-75,0,0,-19,-5,0,-5,6,65904922⟩ v := by
  have hh := r41.omitted v hc h sound41 rfl
  unfold Conflict at hh
  rw [show r41.margin = ⟨686940,0,-234780,-177419,-259385,358540,10743,-51690,47736670984⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.floorRow = ⟨75,0,0,19,5,-1,5,-6,-847016⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r41.lossRow = ⟨0,0,0,-136,0,0,-1036,0,39775444⟩ by
        decide +kernel,
      show r41.ceilingRow = ⟨-75,0,0,-19,-5,0,-5,6,65904922⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r42 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,121,75,30,27,10772,3472,243536,3255,221030,29512,1488750,⟨893225,1154225,2180970,1975391,1792677,2409015⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53388136272⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-634492⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,9348360⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64119546⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53388136272⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,21,5,-1,7,-8,-634492⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-56,0,0,-992,0,9348360⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64119546⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r34 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,130,17,26,26,48405,2484,144495,2301,128700,26091,231816,⟨618150,807651,1594049,1550559,1197756,1553764⟩⟩
theorem sound34 : r34.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r34.by_tests (by decide +kernel)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38111653436⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-962734⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,35285787⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67331350⟩ v := by
  have hh := r34.omitted v hc h sound34 rfl
  unfold Conflict at hh
  rw [show r34.margin = ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38111653436⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-962734⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r34.lossRow = ⟨0,0,0,-54,0,0,-783,0,35285787⟩ by
        decide +kernel,
      show r34.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67331350⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
