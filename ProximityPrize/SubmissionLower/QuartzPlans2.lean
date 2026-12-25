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
def r42 : Round := ⟨⟨118,28,80,0,23,25,12,23,24⟩,false,132,75,47,41,13478,3045,199955,2842,180264,29638,1534392,⟨787074,1023660,1868837,1939412,1605245,2171239⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨688458,0,-236586,-174802,-261465,372302,11299,-51127,47559821272⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1194016⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1296,0,27167616⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,2,13,65727638⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨688458,0,-236586,-174802,-261465,372302,11299,-51127,47559821272⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,25,-1,-1,-2,-13,-1194016⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-84,0,0,-1296,0,27167616⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-25,1,0,2,13,65727638⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,134,75,45,41,9898,3045,199955,2842,180264,30044,1556556,⟨798034,1038232,1955450,1998150,1628291,2202501⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48297180750⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1194093⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65727715⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48297180750⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1194093⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65727715⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,124,102,28,52,27797,3045,199955,2842,180264,28014,2182944,⟨886856,965372,1713522,1829348,1613864,1273186⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9717558586⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1095277⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,42720915⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65628899⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨674484,0,-78516,88500,-32132,97440,-24244,-8628,9717558586⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1095277⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-106,0,0,-957,0,42720915⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65628899⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,131,102,28,51,15267,3045,199955,2842,180264,29435,2298507,⟨932335,1016374,1801428,1925654,1699635,1342234⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703863,0,-84039,91510,-34715,104545,-22949,-9461,10581372215⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1095248⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,23019620⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65628870⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨703863,0,-84039,91510,-34715,104545,-22949,-9461,10581372215⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1095248⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-104,0,0,-957,0,23019620⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65628870⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,131,102,28,49,15267,3045,199955,2842,180264,29435,2298507,⟨932335,1016374,1832032,1925654,1699635,1342234⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703863,0,-84039,91510,-34715,104545,-24118,-9461,10581637130⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1095239⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,22134250⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65628861⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨703863,0,-84039,91510,-34715,104545,-24118,-9461,10581637130⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨102,0,0,34,-21,-10,-4,-8,-1095239⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-100,0,0,-986,0,22134250⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-102,0,0,-34,21,9,4,8,65628861⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,129,75,19,31,12839,3135,206570,2929,186441,29503,1541628,⟨782635,1020203,1805832,1963909,1571539,2051278⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨671097,0,-237568,-176628,-264387,374912,10562,-50175,47721155251⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1193043⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,8215680⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65726665⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨671097,0,-237568,-176628,-264387,374912,10562,-50175,47721155251⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-6,-1,-5,-15,-1193043⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-64,0,0,-500,0,8215680⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,6,0,5,15,65726665⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,132,66,60,1000000,7389,3135,206570,2929,186441,30121,1336113,⟨952756,1166090,1657537,1657537,1657537,1919882⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨651873,0,-213334,-129995,-202103,293336,0,0,41888889966⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-89125⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64622747⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨651873,0,-213334,-129995,-202103,293336,0,0,41888889966⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨66,0,0,12,2,-4,0,0,-89125⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,450607450607⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64622747⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨118,29,107,9,28,25,8,28,13⟩,false,128,102,28,62,14655,3135,206570,2929,186441,29297,2305287,⟨926412,1012787,1767178,1919244,1695379,1340447⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨683007,0,-86375,89641,-36440,108310,-23716,-10511,11050841462⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-6,-8,-1095505⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-928,0,26771031⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,6,8,65629127⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨683007,0,-86375,89641,-36440,108310,-23716,-10511,11050841462⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨102,0,0,34,-21,-10,-6,-8,-1095505⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-126,0,0,-928,0,26771031⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-102,0,0,-34,21,9,6,8,65629127⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,106,75,30,146,60621,3066,206808,2862,186642,24486,1212540,⟨729813,933933,1135218,2147272,1374427,3169530⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨623910,0,-204120,-209413,-165248,300510,8128,13779,41647806332⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-469445⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,276240783⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64478783⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨623910,0,-204120,-209413,-165248,300510,8128,13779,41647806332⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,41,35,-1,-41,-31,-469445⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-294,0,0,-124,0,276240783⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-41,-35,0,41,31,64478783⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,105,75,36,267,57070,3161,213933,2954,193312,24689,1235178,⟨734860,943068,1148364,2378318,1415640,2510950⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨616497,0,-208208,-250178,-132632,307216,44882,49185,42512066638⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-468893⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,565886288⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64478231⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨616497,0,-208208,-250178,-132632,307216,44882,49185,42512066638⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,48,0,-1,-48,-37,-468893⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-536,0,0,-148,0,565886288⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-48,0,0,48,37,64478231⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,125,11,60,1000000,7253,3379,231911,3165,210140,29915,151590,⟨1007624,1189625,1837710,1837710,1837710,2064953⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨177475,0,-182001,-49785,-167413,242885,0,0,34048433079⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-187649⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64065916⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨177475,0,-182001,-49785,-167413,242885,0,0,34048433079⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨11,0,0,20,2,-6,0,0,-187649⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,442311442311⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64065916⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r53 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,125,11,93,1000375,11882,3315,228440,3103,206886,29603,146812,⟨993299,1169162,1804889,1857256,1804889,2025380⟩⟩
theorem sound53 : r53.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r53.by_tests (by decide +kernel)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨178821,0,-175863,-36828,-168124,236757,-6839,-6839,32761830410⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-319446⟩ v ∨
    Row.Holds ⟨0,0,0,-2000752,0,0,-376,0,1117139886720⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64066642⟩ v := by
  have hh := r53.omitted v hc h sound53 rfl
  unfold Conflict at hh
  rw [show r53.margin = ⟨178821,0,-175863,-36828,-168124,236757,-6839,-6839,32761830410⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.floorRow = ⟨11,0,0,22,0,-6,-2,-2,-319446⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.lossRow = ⟨0,0,0,-2000752,0,0,-376,0,1117139886720⟩ by
        decide +kernel,
      show r53.ceilingRow = ⟨-11,0,0,-22,0,5,2,2,64066642⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,122,10,60,200,16148,3345,232190,3132,210395,29118,127611,⟨903560,1163226,1724398,1726156,1767131,2754308⟩⟩
theorem sound54 : r54.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r54.by_tests (by decide +kernel)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53195537053⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-329765⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,197966106⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63945890⟩ v := by
  have hh := r54.omitted v hc h sound54 rfl
  unfold Conflict at hh
  rw [show r54.margin = ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53195537053⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.floorRow = ⟨10,0,0,12,26,-1,0,0,-329765⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.lossRow = ⟨0,0,0,-402,0,0,-976,0,197966106⟩ by
        decide +kernel,
      show r54.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63945890⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,125,75,91,80,4494,3441,239630,3225,217370,30225,1535430,⟨869240,1127780,2008473,2108416,1707270,2362448⟩⟩
theorem sound55 : r55.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r55.by_tests (by decide +kernel)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52275653770⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1043015⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64659140⟩ v := by
  have hh := r55.omitted v hc h sound55 rfl
  unfold Conflict at hh
  rw [show r55.margin = ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52275653770⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1043015⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.lossRow = ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ by
        decide +kernel,
      show r55.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64659140⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,111,75,78,63,41169,3277,228375,3066,206808,26487,1301670,⟨787350,1010650,1704895,1708481,1624291,1903277⟩⟩
theorem sound56 : r56.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r56.by_tests (by decide +kernel)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684855,0,-223300,-168091,-247770,337260,3586,-48245,45359969141⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-815838⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,208140352⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64300892⟩ v := by
  have hh := r56.omitted v hc h sound56 rfl
  unfold Conflict at hh
  rw [show r56.margin = ⟨684855,0,-223300,-168091,-247770,337260,3586,-48245,45359969141⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.floorRow = ⟨75,0,0,20,-2,-1,0,-5,-815838⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.lossRow = ⟨0,0,0,-128,0,0,-1896,0,208140352⟩ by
        decide +kernel,
      show r56.ceilingRow = ⟨-75,0,0,-20,2,0,0,5,64300892⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,96,127,11,12,58635,3472,243536,3255,221030,24087,2454828,⟨699278,900203,1553652,1676396,1330388,1870106⟩⟩
theorem sound57 : r57.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r57.by_tests (by decide +kernel)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨604221,0,-200925,-149931,-217797,309225,2309,-39384,40551221275⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-991987⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,9146748⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64477041⟩ v := by
  have hh := r57.omitted v hc h sound57 rfl
  unfold Conflict at hh
  rw [show r57.margin = ⟨604221,0,-200925,-149931,-217797,309225,2309,-39384,40551221275⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.floorRow = ⟨127,0,0,26,-1,-1,-5,-16,-991987⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.lossRow = ⟨0,0,0,-26,0,0,-300,0,9146748⟩ by
        decide +kernel,
      show r57.ceilingRow = ⟨-127,0,0,-26,1,0,5,16,64477041⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,88,127,37,34,73951,3472,243536,3255,221030,22351,2269324,⟨647774,831779,1577381,1572791,1319414,1725522⟩⟩
theorem sound58 : r58.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r58.by_tests (by decide +kernel)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37020723046⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-993366⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64478420⟩ v := by
  have hh := r58.omitted v hc h sound58 rfl
  unfold Conflict at hh
  rw [show r58.margin = ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37020723046⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-993366⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.lossRow = ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ by
        decide +kernel,
      show r58.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64478420⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r59 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,121,75,30,27,10772,3472,243536,3255,221030,29512,1488750,⟨893225,1154225,2180970,1975391,1792677,2409015⟩⟩
theorem sound59 : r59.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r59.by_tests (by decide +kernel)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53338231480⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-636183⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,9348360⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64121237⟩ v := by
  have hh := r59.omitted v hc h sound59 rfl
  unfold Conflict at hh
  rw [show r59.margin = ⟨724650,0,-261000,-201414,-286064,390600,1005,-53382,53338231480⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.floorRow = ⟨75,0,0,21,5,-1,7,-8,-636183⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.lossRow = ⟨0,0,0,-56,0,0,-992,0,9348360⟩ by
        decide +kernel,
      show r59.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64121237⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,116,48,60,200,17746,3534,251441,3315,228440,28719,813396,⟨925226,1169138,1754806,1864103,1792919,2830743⟩⟩
theorem sound60 : r60.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r60.by_tests (by decide +kernel)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49275000919⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-355807⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63578719⟩ v := by
  have hh := r60.omitted v hc h sound60 rfl
  unfold Conflict at hh
  rw [show r60.margin = ⟨565116,0,-243912,-178023,-248665,352506,-5579,-43692,49275000919⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-355807⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.lossRow = ⟨0,0,0,-402,0,0,-1098,0,217559184⟩ by
        decide +kernel,
      show r60.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63578719⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r69 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,125,11,46,1000375,11882,3315,228440,3103,206886,29603,146812,⟨993299,1169162,1804889,1857256,1804889,2025380⟩⟩
theorem sound69 : r69.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r69.by_tests (by decide +kernel)
theorem miss69 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨178821,0,-175863,-36828,-168124,236757,-6839,-6839,32792439912⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-318412⟩ v ∨
    Row.Holds ⟨0,0,0,-2000752,0,0,-188,0,558569943360⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64065608⟩ v := by
  have hh := r69.omitted v hc h sound69 rfl
  unfold Conflict at hh
  rw [show r69.margin = ⟨178821,0,-175863,-36828,-168124,236757,-6839,-6839,32792439912⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r69.floorRow = ⟨11,0,0,22,0,-6,-2,-2,-318412⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r69.lossRow = ⟨0,0,0,-2000752,0,0,-188,0,558569943360⟩ by
        decide +kernel,
      show r69.ceilingRow = ⟨-11,0,0,-22,0,5,2,2,64065608⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
