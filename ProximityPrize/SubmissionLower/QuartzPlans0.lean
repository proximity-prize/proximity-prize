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
def r2 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,190,64,53,143,62700,1273,53181,1143,45192,25843,1283140,⟨415228,546205,1296168,1104722,850623,1250243⟩⟩
theorem sound2 : r2.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r2.by_tests (by decide +kernel)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25359753746⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1091861⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71261536⟩ v := by
  have hh := r2.omitted v hc h sound2 rfl
  unfold Conflict at hh
  rw [show r2.margin = ⟨370812,0,-130977,-93343,-145521,216027,15298,-30174,25359753746⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.floorRow = ⟨64,0,0,18,0,-1,8,-11,-1091861⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r2.lossRow = ⟨0,0,0,-288,0,0,-1620,0,487539648⟩ by
        decide +kernel,
      show r2.ceilingRow = ⟨-64,0,0,-18,0,0,-8,11,71261536⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r3 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,220,75,12,104,28494,1273,53181,1143,45192,29743,1837248,⟨646295,630205,1220008,1434301,1371834,894654⟩⟩
theorem sound3 : r3.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r3.by_tests (by decide +kernel)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨393477,0,16090,177423,123245,-47113,6092,2981,-11227348004⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-979505⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,38891580⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71149180⟩ v := by
  have hh := r3.omitted v hc h sound3 rfl
  unfold Conflict at hh
  rw [show r3.margin = ⟨393477,0,16090,177423,123245,-47113,6092,2981,-11227348004⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.floorRow = ⟨75,0,0,33,-14,-11,-7,-2,-979505⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r3.lossRow = ⟨0,0,0,-210,0,0,-390,0,38891580⟩ by
        decide +kernel,
      show r3.ceilingRow = ⟨-75,0,0,-33,14,10,7,2,71149180⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,206,65,55,114,44457,1273,53181,1143,45192,27923,1417740,⟨623986,609414,1376761,1309631,1158044,1242398⟩⟩
theorem sound4 : r4.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r4.by_tests (by decide +kernel)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10304080561⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-803542⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70973217⟩ v := by
  have hh := r4.omitted v hc h sound4 rfl
  unfold Conflict at hh
  rw [show r4.margin = ⟨397255,0,14572,165396,123079,-44915,-11284,11972,-10304080561⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.floorRow = ⟨65,0,0,31,2,-11,2,-5,-803542⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r4.lossRow = ⟨0,0,0,-230,0,0,-2072,0,286290200⟩ by
        decide +kernel,
      show r4.ceilingRow = ⟨-65,0,0,-31,-2,10,-2,5,70973217⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,195,35,84,194,18975,1639,77000,1491,66710,30351,681996,⟨629171,824723,1451850,1466188,1495207,1621840⟩⟩
theorem sound5 : r5.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r5.by_tests (by decide +kernel)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39787525204⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-308012⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69298048⟩ v := by
  have hh := r5.omitted v hc h sound5 rfl
  unfold Conflict at hh
  rw [show r5.margin = ⟨380289,0,-195552,-155849,-216354,289254,14338,-59370,39787525204⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.floorRow = ⟨35,0,0,16,-2,-1,0,-1,-308012⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r5.lossRow = ⟨0,0,0,-390,0,0,-1700,0,314477475⟩ by
        decide +kernel,
      show r5.ceilingRow = ⟨-35,0,0,-16,2,0,0,1,69298048⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r6 : Round := ⟨⟨90,21,65,1,21,20,6,21,6⟩,false,148,129,10,88,71069,1771,88550,1617,77231,24409,2991435,⟨523943,664790,1260988,1271572,979228,1056299⟩⟩
theorem sound6 : r6.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r6.by_tests (by decide +kernel)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨157326,0,-140847,-94193,-150862,213290,10584,-24973,27840557793⟩ v ∨
    Row.Holds ⟨129,0,0,21,-15,-2,0,-13,-724132⟩ v ∨
    Row.Holds ⟨0,0,0,-178,0,0,-275,0,69574593⟩ v ∨
    Row.Holds ⟨-129,0,0,-21,15,1,0,13,68927742⟩ v := by
  have hh := r6.omitted v hc h sound6 rfl
  unfold Conflict at hh
  rw [show r6.margin = ⟨157326,0,-140847,-94193,-150862,213290,10584,-24973,27840557793⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.floorRow = ⟨129,0,0,21,-15,-2,0,-13,-724132⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r6.lossRow = ⟨0,0,0,-178,0,0,-275,0,69574593⟩ by
        decide +kernel,
      show r6.ceilingRow = ⟨-129,0,0,-21,15,1,0,13,68927742⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r7 : Round := ⟨⟨90,21,65,1,26,18,8,26,6⟩,false,149,129,31,71,69716,1771,88550,1617,77231,24563,3010530,⟨527282,669095,1395847,1228896,1036247,1063235⟩⟩
theorem sound7 : r7.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r7.by_tests (by decide +kernel)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28019970866⟩ v ∨
    Row.Holds ⟨129,0,0,19,-13,-2,7,-9,-724726⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-960,0,160621056⟩ v ∨
    Row.Holds ⟨-129,0,0,-19,13,1,-7,9,68928336⟩ v := by
  have hh := r7.omitted v hc h sound7 rfl
  unfold Conflict at hh
  rw [show r7.margin = ⟨158097,0,-141813,-93104,-153658,214753,4990,-28418,28019970866⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.floorRow = ⟨129,0,0,19,-13,-2,7,-9,-724726⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r7.lossRow = ⟨0,0,0,-144,0,0,-960,0,160621056⟩ by
        decide +kernel,
      show r7.ceilingRow = ⟨-129,0,0,-19,13,1,-7,9,68928336⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r8 : Round := ⟨⟨96,23,76,3,21,18,10,21,18⟩,false,147,45,31,7,51560,2052,109720,1886,96623,26288,760242,⟨642514,779410,1389196,1392031,1288897,1437600⟩⟩
theorem sound8 : r8.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r8.by_tests (by decide +kernel)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨422718,0,-136896,-60573,-124433,196492,2835,-28306,26057482986⟩ v ∨
    Row.Holds ⟨45,0,0,21,-3,-4,0,-5,-595026⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-800,0,13198848⟩ v ∨
    Row.Holds ⟨-45,0,0,-21,3,3,0,5,68012210⟩ v := by
  have hh := r8.omitted v hc h sound8 rfl
  unfold Conflict at hh
  rw [show r8.margin = ⟨422718,0,-136896,-60573,-124433,196492,2835,-28306,26057482986⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.floorRow = ⟨45,0,0,21,-3,-4,0,-5,-595026⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r8.lossRow = ⟨0,0,0,-16,0,0,-800,0,13198848⟩ by
        decide +kernel,
      show r8.ceilingRow = ⟨-45,0,0,-21,3,3,0,5,68012210⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r9 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,133,39,65,18,53619,2327,131326,2150,116525,25691,618240,⟨592370,773870,1439459,1502613,1206358,1150905⟩⟩
theorem sound9 : r9.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r9.by_tests (by decide +kernel)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36482642319⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-927684⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67689513⟩ v := by
  have hh := r9.omitted v hc h sound9 rfl
  unfold Conflict at hh
  rw [show r9.margin = ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36482642319⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-927684⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r9.lossRow = ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ by
        decide +kernel,
      show r9.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67689513⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r10 : Round := ⟨⟨102,24,94,8,28,19,9,28,28⟩,false,116,36,63,57,84164,2275,129025,2100,114400,22400,474120,⟨628120,680940,1265191,1222207,1186110,1241243⟩⟩
theorem sound10 : r10.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r10.by_tests (by decide +kernel)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6295530020⟩ v ∨
    Row.Holds ⟨36,0,0,27,1,-9,1,-2,-793514⟩ v ∨
    Row.Holds ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ v ∨
    Row.Holds ⟨-36,0,0,-27,-1,8,-1,2,67424272⟩ v := by
  have hh := r10.omitted v hc h sound10 rfl
  unfold Conflict at hh
  rw [show r10.margin = ⟨332280,0,-52820,63533,3364,62300,-20584,-8703,6295530020⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.floorRow = ⟨36,0,0,27,1,-9,1,-2,-793514⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r10.lossRow = ⟨0,0,0,-116,0,0,-2048,0,312409344⟩ by
        decide +kernel,
      show r10.ceilingRow = ⟨-36,0,0,-27,-1,8,-1,2,67424272⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r11 : Round := ⟨⟨102,24,94,8,30,22,9,30,28⟩,false,108,36,88,53,96489,2275,129025,2100,114400,21000,442296,⟨588496,636772,1232135,1207783,1108822,1159443⟩⟩
theorem sound11 : r11.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r11.by_tests (by decide +kernel)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨313704,0,-48276,58989,6340,56700,-24352,-6039,5585770476⟩ v ∨
    Row.Holds ⟨36,0,0,30,-2,-9,0,-5,-794384⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-3026,0,463716522⟩ v ∨
    Row.Holds ⟨-36,0,0,-30,2,8,0,5,67425142⟩ v := by
  have hh := r11.omitted v hc h sound11 rfl
  unfold Conflict at hh
  rw [show r11.margin = ⟨313704,0,-48276,58989,6340,56700,-24352,-6039,5585770476⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.floorRow = ⟨36,0,0,30,-2,-9,0,-5,-794384⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r11.lossRow = ⟨0,0,0,-108,0,0,-3026,0,463716522⟩ by
        decide +kernel,
      show r11.ceilingRow = ⟨-36,0,0,-30,2,8,0,5,67425142⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,114,76,52,41,81993,2353,133978,2175,118975,22467,1248564,⟨563464,730139,1261079,1265624,1072128,1382184⟩⟩
theorem sound12 : r12.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r12.by_tests (by decide +kernel)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,33996013059⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-344796⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66975554⟩ v := by
  have hh := r12.omitted v hc h sound12 rfl
  unfold Conflict at hh
  rw [show r12.margin = ⟨458928,0,-166675,-131079,-183961,245775,4545,-31174,33996013059⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.floorRow = ⟨76,0,0,18,-3,-1,0,-10,-344796⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r12.lossRow = ⟨0,0,0,-84,0,0,-1166,0,182511966⟩ by
        decide +kernel,
      show r12.ceilingRow = ⟨-76,0,0,-18,3,0,0,10,66975554⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r13 : Round := ⟨⟨102,25,94,8,28,18,9,28,28⟩,false,128,36,42,32,60049,2353,133978,2175,118975,24959,540048,⟨699345,763030,1414024,1344966,1331244,1396776⟩⟩
theorem sound13 : r13.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r13.by_tests (by decide +kernel)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨358476,0,-63685,66998,-1892,76553,-19140,-11237,8099171075⟩ v ∨
    Row.Holds ⟨36,0,0,26,2,-9,2,-1,-792226⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-1376,0,85206693⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-2,8,-2,1,67422984⟩ v := by
  have hh := r13.omitted v hc h sound13 rfl
  unfold Conflict at hh
  rw [show r13.margin = ⟨358476,0,-63685,66998,-1892,76553,-19140,-11237,8099171075⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.floorRow = ⟨36,0,0,26,2,-9,2,-1,-792226⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r13.lossRow = ⟨0,0,0,-66,0,0,-1376,0,85206693⟩ by
        decide +kernel,
      show r13.ceilingRow = ⟨-36,0,0,-26,-2,8,-2,1,67422984⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r14 : Round := ⟨⟨104,25,73,0,22,22,8,22,7⟩,false,119,68,36,14,71593,2405,139360,2225,123950,23645,1122524,⟨586094,760144,1408772,1416020,1117003,1257335⟩⟩
theorem sound14 : r14.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r14.by_tests (by decide +kernel)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨485336,0,-174050,-135686,-195990,262550,7248,-32013,35382397024⟩ v ∨
    Row.Holds ⟨68,0,0,22,-15,-1,0,-14,-606364⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-962,0,39733005⟩ v ∨
    Row.Holds ⟨-68,0,0,-22,15,0,0,14,66974980⟩ v := by
  have hh := r14.omitted v hc h sound14 rfl
  unfold Conflict at hh
  rw [show r14.margin = ⟨485336,0,-174050,-135686,-195990,262550,7248,-32013,35382397024⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.floorRow = ⟨68,0,0,22,-15,-1,0,-14,-606364⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r14.lossRow = ⟨0,0,0,-30,0,0,-962,0,39733005⟩ by
        decide +kernel,
      show r14.ceilingRow = ⟨-68,0,0,-22,15,0,0,14,66974980⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,130,17,26,26,48405,2484,144495,2301,128700,26091,231816,⟨618150,807651,1594049,1550559,1197756,1553764⟩⟩
theorem sound15 : r15.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r15.by_tests (by decide +kernel)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38093128826⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-963444⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,35285787⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67332060⟩ v := by
  have hh := r15.omitted v hc h sound15 rfl
  unfold Conflict at hh
  rw [show r15.margin = ⟨211731,0,-189501,-142815,-211933,296829,8692,-38562,38093128826⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.floorRow = ⟨17,0,0,23,-8,-1,2,-15,-963444⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r15.lossRow = ⟨0,0,0,-54,0,0,-783,0,35285787⟩ by
        decide +kernel,
      show r15.ceilingRow = ⟨-17,0,0,-23,8,0,-2,15,67332060⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r16 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,143,87,11,74,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1707023,1605596,1254795,1665361⟩⟩
theorem sound16 : r16.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r16.by_tests (by decide +kernel)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,11105,-43061,40580646723⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1095340⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,28845900⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67332885⟩ v := by
  have hh := r16.omitted v hc h sound16 rfl
  unfold Conflict at hh
  rw [show r16.margin = ⟨590367,0,-202350,-148545,-228563,319500,11105,-43061,40580646723⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.floorRow = ⟨87,0,0,21,-6,-1,4,-14,-1095340⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r16.lossRow = ⟨0,0,0,-150,0,0,-348,0,28845900⟩ by
        decide +kernel,
      show r16.ceilingRow = ⟨-87,0,0,-21,6,0,-4,14,67332885⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r17 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,143,87,23,99,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1736084,1605596,1340973,1665361⟩⟩
theorem sound17 : r17.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r17.by_tests (by decide +kernel)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40551191472⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1096387⟩ v ∨
    Row.Holds ⟨0,0,0,-200,0,0,-720,0,76922400⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67333932⟩ v := by
  have hh := r17.omitted v hc h sound17 rfl
  unfold Conflict at hh
  rw [show r17.margin = ⟨590367,0,-202350,-148545,-228563,319500,10177,-44840,40551191472⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1096387⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r17.lossRow = ⟨0,0,0,-200,0,0,-720,0,76922400⟩ by
        decide +kernel,
      show r17.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67333932⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r18 : Round := ⟨⟨105,25,71,0,26,21,10,26,15⟩,false,150,87,23,97,20894,2431,142090,2250,126475,29400,1943850,⟨694225,906550,1814883,1680132,1403805,1743768⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42583966125⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-11,-1096335⟩ v ∨
    Row.Holds ⟨0,0,0,-196,0,0,-720,0,49137984⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,11,67333880⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨613950,0,-212325,-156182,-240036,335250,12249,-47073,42583966125⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨87,0,0,21,-6,-1,5,-11,-1096335⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-196,0,0,-720,0,49137984⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-87,0,0,-21,6,0,-5,11,67333880⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r19 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,143,87,6,42,32053,2431,142090,2250,126475,28133,1857204,⟨663908,866258,1736084,1605596,1370214,1665361⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨590367,0,-202350,-148545,-228563,319500,10177,-45948,40605319364⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1094463⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,9647351⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67332008⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨590367,0,-202350,-148545,-228563,319500,10177,-45948,40605319364⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨87,0,0,21,-6,-1,5,-10,-1094463⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-86,0,0,-210,0,9647351⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-87,0,0,-21,6,0,-5,10,67332008⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r20 : Round := ⟨⟨105,25,71,0,27,21,8,27,15⟩,false,146,87,20,74,27270,2431,142090,2250,126475,28676,1894338,⟨676901,883526,1799638,1637540,1308980,1698964⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨600474,0,-206625,-151818,-233480,326250,9958,-44228,41439905993⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,6,-13,-1095753⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-651,0,42947100⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-6,13,67333298⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨600474,0,-206625,-151818,-233480,326250,9958,-44228,41439905993⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨87,0,0,21,-6,-1,6,-13,-1095753⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-150,0,0,-651,0,42947100⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-87,0,0,-21,6,0,-6,13,67333298⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r21 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,122,29,15,28,64221,2457,144846,2275,129025,24479,396695,⟨599672,778147,1493701,1426209,1194110,1695374⟩⟩
theorem sound21 : r21.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r21.by_tests (by decide +kernel)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨313196,0,-178475,-134003,-195728,275275,5945,-37170,36062291207⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-868438⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,29797616⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66974912⟩ v := by
  have hh := r21.omitted v hc h sound21 rfl
  unfold Conflict at hh
  rw [show r21.margin = ⟨313196,0,-178475,-134003,-195728,275275,5945,-37170,36062291207⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.floorRow = ⟨29,0,0,21,3,-1,3,-11,-868438⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r21.lossRow = ⟨0,0,0,-58,0,0,-448,0,29797616⟩ by
        decide +kernel,
      show r21.ceilingRow = ⟨-29,0,0,-21,-3,0,-3,11,66974912⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
