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
def r42 : Round := ⟨⟨118,28,80,0,23,25,12,23,24⟩,false,153,75,47,41,15890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2143790,2228330,1847228,2499490⟩⟩
theorem sound42 : r42.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r42.by_tests (by decide +kernel)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-305061,431984,16738,-59611,55247736045⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,-2,-13,-1196336⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1296,0,32030208⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,2,13,65729958⟩ v := by
  have hh := r42.omitted v hc h sound42 rfl
  unfold Conflict at hh
  rw [show r42.margin = ⟨775461,0,-274512,-204139,-305061,431984,16738,-59611,55247736045⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.floorRow = ⟨75,0,0,25,-1,-1,-2,-13,-1196336⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r42.lossRow = ⟨0,0,0,-84,0,0,-1296,0,32030208⟩ by
        decide +kernel,
      show r42.ceilingRow = ⟨-75,0,0,-25,1,0,2,13,65729958⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,155,75,45,41,12310,3045,199955,2842,180264,34307,1789278,⟨913114,1191238,2238068,2291436,1870274,2530752⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783747,0,-278124,-208216,-307930,437668,19061,-59136,55983825352⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1196413⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,23779056⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65730035⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨783747,0,-278124,-208216,-307930,437668,19061,-59136,55983825352⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1196413⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,23779056⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65730035⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,145,102,28,52,30209,3045,199955,2842,180264,32277,2529633,⟨1023293,1118378,1977240,2118266,1871177,1480330⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762621,0,-95085,97530,-39881,118755,-20359,-11127,12206283097⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1098380⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,46428159⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65632002⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨762621,0,-95085,97530,-39881,118755,-20359,-11127,12206283097⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1098380⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-106,0,0,-957,0,46428159⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65632002⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,152,102,28,51,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2065146,2214572,1956948,1549378⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,13065810990⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1098351⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-957,0,26658424⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65631973⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨792000,0,-100608,100540,-42464,125860,-19064,-11960,13065810990⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨102,0,0,34,-21,-10,-5,-8,-1098351⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-104,0,0,-957,0,26658424⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-102,0,0,-34,21,9,5,8,65631973⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,28,107,9,30,25,8,30,13⟩,false,152,102,28,49,17680,3045,199955,2842,180264,33698,2645196,⟨1068772,1169380,2099551,2214572,1956948,1549378⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,13066114272⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-4,-8,-1098342⟩ v ∨
    Row.Holds ⟨0,0,0,-100,0,0,-986,0,25633100⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,4,8,65631964⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨792000,0,-100608,100540,-42464,125860,-19771,-11960,13066114272⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨102,0,0,34,-21,-10,-4,-8,-1098342⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-100,0,0,-986,0,25633100⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-102,0,0,-34,21,9,4,8,65631964⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,150,75,19,31,14690,3135,206570,2929,186441,33829,1780524,⟨899395,1175939,2078118,2262424,1813669,2368714⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨756651,0,-276544,-206931,-309264,436421,15161,-58680,55624478958⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1195363⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,9400320⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65728985⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨756651,0,-276544,-206931,-309264,436421,15161,-58680,55624478958⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-6,-1,-5,-15,-1195363⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-64,0,0,-500,0,9400320⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,6,0,5,15,65728985⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,153,66,60,1000000,9240,3135,206570,2929,186441,34447,1539666,⟨1091062,1339655,1906576,1906576,1906576,2211362⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨733836,0,-248593,-153557,-235892,341867,0,0,48903190112⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-91880⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,563518563518⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64625502⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨733836,0,-248593,-153557,-235892,341867,0,0,48903190112⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨66,0,0,12,2,-4,0,0,-91880⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,563518563518⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-66,0,0,-12,-2,3,0,0,64625502⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨118,29,107,9,28,25,8,28,13⟩,false,149,102,28,62,16507,3135,206570,2929,186441,33623,2660418,⟨1064718,1168523,2031967,2213328,1957606,1551938⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨769128,0,-103805,98377,-44693,130885,-20377,-13262,13702111044⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-6,-8,-1098608⟩ v ∨
    Row.Holds ⟨0,0,0,-126,0,0,-928,0,30154635⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,6,8,65632230⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨769128,0,-103805,98377,-44693,130885,-20377,-13262,13702111044⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨102,0,0,34,-21,-10,-6,-8,-1098608⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-126,0,0,-928,0,30154635⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-102,0,0,-34,21,9,6,8,65632230⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,127,75,30,146,62846,3066,206808,2862,186642,28770,1439088,⟨859530,1104474,1346016,2533168,1628464,3744846⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨718662,0,-244944,-249124,-204728,360612,7582,12834,50067363464⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-471968⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,286380108⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64481306⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨718662,0,-244944,-249124,-204728,360612,7582,12834,50067363464⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,41,35,-1,-41,-31,-471968⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-294,0,0,-124,0,286380108⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-41,-35,0,41,31,64481306⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r51 : Round := ⟨⟨122,28,87,0,0,48,11,0,48⟩,false,126,75,36,267,58735,3161,213933,2954,193312,29036,1467900,⟨866404,1116654,1363404,2806298,1679337,2974924⟩⟩
theorem sound51 : r51.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r51.by_tests (by decide +kernel)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨709800,0,-250250,-295916,-168626,369250,49166,52629,51192785062⟩ v ∨
    Row.Holds ⟨75,0,0,48,0,-1,-48,-37,-471416⟩ v ∨
    Row.Holds ⟨0,0,0,-536,0,0,-148,0,582396428⟩ v ∨
    Row.Holds ⟨-75,0,0,-48,0,0,48,37,64480754⟩ v := by
  have hh := r51.omitted v hc h sound51 rfl
  unfold Conflict at hh
  rw [show r51.margin = ⟨709800,0,-250250,-295916,-168626,369250,49166,52629,51192785062⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.floorRow = ⟨75,0,0,48,0,-1,-48,-37,-471416⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r51.lossRow = ⟨0,0,0,-536,0,0,-148,0,582396428⟩ by
        decide +kernel,
      show r51.ceilingRow = ⟨-75,0,0,-48,0,0,48,37,64480754⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r52 : Round := ⟨⟨123,30,104,5,0,0,0,20,22⟩,true,146,11,60,1000000,7609,3379,231911,3165,210140,34409,176916,⟨1160630,1375475,2126880,2126880,2126880,2393981⟩⟩
theorem sound52 : r52.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r52.by_tests (by decide +kernel)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨201583,0,-214845,-63225,-198283,286880,0,0,40364878666⟩ v ∨
    Row.Holds ⟨11,0,0,20,2,-6,0,0,-190665⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-244,0,464027464027⟩ v ∨
    Row.Holds ⟨-11,0,0,-20,-2,5,0,0,64068932⟩ v := by
  have hh := r52.omitted v hc h sound52 rfl
  unfold Conflict at hh
  rw [show r52.margin = ⟨201583,0,-214845,-63225,-198283,286880,0,0,40364878666⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.floorRow = ⟨11,0,0,20,2,-6,0,0,-190665⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r52.lossRow = ⟨0,0,0,-2000002,0,0,-244,0,464027464027⟩ by
        decide +kernel,
      show r52.ceilingRow = ⟨-11,0,0,-20,-2,5,0,0,64068932⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r53 : Round := ⟨⟨124,29,104,5,0,2,0,20,22⟩,true,152,11,93,1000375,1392,3315,228440,3103,206886,35327,178348,⟨1187456,1404143,2170226,2232799,2170226,2440451⟩⟩
theorem sound53 : r53.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r53.by_tests (by decide +kernel)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨210249,0,-216687,-51462,-207652,291918,-8081,-8081,40607953548⟩ v ∨
    Row.Holds ⟨11,0,0,22,0,-6,-2,-2,-322462⟩ v ∨
    Row.Holds ⟨0,0,0,-2000752,0,0,-376,0,130709128160⟩ v ∨
    Row.Holds ⟨-11,0,0,-22,0,5,2,2,64069658⟩ v := by
  have hh := r53.omitted v hc h sound53 rfl
  unfold Conflict at hh
  rw [show r53.margin = ⟨210249,0,-216687,-51462,-207652,291918,-8081,-8081,40607953548⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.floorRow = ⟨11,0,0,22,0,-6,-2,-2,-322462⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r53.lossRow = ⟨0,0,0,-2000752,0,0,-376,0,130709128160⟩ by
        decide +kernel,
      show r53.ceilingRow = ⟨-11,0,0,-22,0,5,2,2,64069658⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,143,10,60,200,16691,3345,232190,3132,210395,33591,149472,⟨1044365,1349097,2001031,2004175,2052458,3198017⟩⟩
theorem sound54 : r54.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r54.by_tests (by decide +kernel)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62499378556⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-332375⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,204623829⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63948500⟩ v := by
  have hh := r54.omitted v hc h sound54 rfl
  unfold Conflict at hh
  rw [show r54.margin = ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62499378556⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.floorRow = ⟨10,0,0,12,26,-1,0,0,-332375⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r54.lossRow = ⟨0,0,0,-402,0,0,-976,0,204623829⟩ by
        decide +kernel,
      show r54.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63948500⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r55 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,91,80,4476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound55 : r55.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r55.by_tests (by decide +kernel)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61214528332⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1045509⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33340248⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64661634⟩ v := by
  have hh := r55.omitted v hc h sound55 rfl
  unfold Conflict at hh
  rw [show r55.margin = ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61214528332⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1045509⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r55.lossRow = ⟨0,0,0,-162,0,0,-2484,0,33340248⟩ by
        decide +kernel,
      show r55.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64661634⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r56 : Round := ⟨⟨126,28,88,0,20,20,15,20,18⟩,false,132,75,78,63,42086,3277,228375,3066,206808,30918,1534392,⟨921330,1187260,2000092,2007668,1910857,2241986⟩⟩
theorem sound56 : r56.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r56.by_tests (by decide +kernel)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨784458,0,-265930,-202048,-296154,401646,7576,-57779,54115337060⟩ v ∨
    Row.Holds ⟨75,0,0,20,-2,-1,0,-5,-818390⟩ v ∨
    Row.Holds ⟨0,0,0,-128,0,0,-1896,0,212776704⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,2,0,0,5,64303444⟩ v := by
  have hh := r56.omitted v hc h sound56 rfl
  unfold Conflict at hh
  rw [show r56.margin = ⟨784458,0,-265930,-202048,-296154,401646,7576,-57779,54115337060⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.floorRow = ⟨75,0,0,20,-2,-1,0,-5,-818390⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r56.lossRow = ⟨0,0,0,-128,0,0,-1896,0,212776704⟩ by
        decide +kernel,
      show r56.ceilingRow = ⟨-75,0,0,-20,2,0,0,5,64303444⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,117,127,11,12,58430,3472,243536,3255,221030,28644,2941776,⟨834476,1079816,1859643,2009666,1599566,2249639⟩⟩
theorem sound57 : r57.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r57.by_tests (by decide +kernel)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49665602488⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-994510⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,9114768⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64479564⟩ v := by
  have hh := r57.omitted v hc h sound57 rfl
  unfold Conflict at hh
  rw [show r57.margin = ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49665602488⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.floorRow = ⟨127,0,0,26,-1,-1,-5,-16,-994510⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r57.lossRow = ⟨0,0,0,-26,0,0,-300,0,9114768⟩ by
        decide +kernel,
      show r57.ceilingRow = ⟨-127,0,0,-26,1,0,5,16,64479564⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r58 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,73746,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound58 : r58.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r58.by_tests (by decide +kernel)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46133200084⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-995889⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98079520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64480943⟩ v := by
  have hh := r58.omitted v hc h sound58 rfl
  unfold Conflict at hh
  rw [show r58.margin = ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46133200084⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-995889⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r58.lossRow = ⟨0,0,0,-70,0,0,-1178,0,98079520⟩ by
        decide +kernel,
      show r58.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64480943⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r59 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,142,75,30,27,10568,3472,243536,3255,221030,34069,1733820,⟨1033400,1340075,2523921,2293898,2084262,2802219⟩⟩
theorem sound59 : r59.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r59.by_tests (by decide +kernel)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨821355,0,-306675,-238374,-337976,458955,8460,-62916,62753657556⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-638764⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-992,0,9171288⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64123818⟩ v := by
  have hh := r59.omitted v hc h sound59 rfl
  unfold Conflict at hh
  rw [show r59.margin = ⟨821355,0,-306675,-238374,-337976,458955,8460,-62916,62753657556⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.floorRow = ⟨75,0,0,21,5,-1,7,-8,-638764⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r59.lossRow = ⟨0,0,0,-56,0,0,-992,0,9171288⟩ by
        decide +kernel,
      show r59.ceilingRow = ⟨-75,0,0,-21,-5,0,-7,8,64123818⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r60 : Round := ⟨⟨128,30,95,1,14,17,12,14,43⟩,false,137,48,60,200,17167,3534,251441,3315,228440,33318,955272,⟨1075607,1364501,2048743,2177171,2095760,3307464⟩⟩
theorem sound60 : r60.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r60.by_tests (by decide +kernel)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨643992,0,-288894,-212946,-297343,417522,-4844,-51861,58471189453⟩ v ∨
    Row.Holds ⟨48,0,0,18,25,-2,-4,-4,-358562⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-1098,0,210460065⟩ v ∨
    Row.Holds ⟨-48,0,0,-18,-25,1,4,4,63581474⟩ v := by
  have hh := r60.omitted v hc h sound60 rfl
  unfold Conflict at hh
  rw [show r60.margin = ⟨643992,0,-288894,-212946,-297343,417522,-4844,-51861,58471189453⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.floorRow = ⟨48,0,0,18,25,-2,-4,-4,-358562⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r60.lossRow = ⟨0,0,0,-402,0,0,-1098,0,210460065⟩ by
        decide +kernel,
      show r60.ceilingRow = ⟨-48,0,0,-18,-25,1,4,4,63581474⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
