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
def r18 : Round := ⟨⟨104,26,73,0,23,21,7,23,7⟩,false,109,68,62,28,82255,2484,144495,2301,128700,22248,1063638,⟨550197,714465,1349859,1308381,1028224,1183400⟩⟩
theorem sound18 : r18.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r18.by_tests (by decide +kernel)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨449226,0,-164268,-126708,-186491,248508,3018,-31315,33304351139⟩ v ∨
    Row.Holds ⟨68,0,0,21,-14,-1,2,-14,-606604⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1701,0,150276231⟩ v ∨
    Row.Holds ⟨-68,0,0,-21,14,0,-2,14,66975220⟩ v := by
  have hh := r18.omitted v hc h sound18 rfl
  unfold Conflict at hh
  rw [show r18.margin = ⟨449226,0,-164268,-126708,-186491,248508,3018,-31315,33304351139⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.floorRow = ⟨68,0,0,21,-14,-1,2,-14,-606604⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r18.lossRow = ⟨0,0,0,-58,0,0,-1701,0,150276231⟩ by
        decide +kernel,
      show r18.ceilingRow = ⟨-68,0,0,-21,14,0,-2,14,66975220⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r19 : Round := ⟨⟨110,26,75,0,24,23,10,24,24⟩,false,137,10,33,61,28418,2646,161910,2457,144846,28350,129189,⟨709626,923554,1752170,1735268,1411436,1999546⟩⟩
theorem sound19 : r19.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r19.by_tests (by decide +kernel)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨154311,0,-213928,-159664,-235928,334152,11448,-44718,43132004330⟩ v ∨
    Row.Holds ⟨10,0,0,23,1,-1,1,-13,-1036316⟩ v ∨
    Row.Holds ⟨0,0,0,-124,0,0,-952,0,59900928⟩ v ∨
    Row.Holds ⟨-10,0,0,-23,-1,0,-1,13,66618506⟩ v := by
  have hh := r19.omitted v hc h sound19 rfl
  unfold Conflict at hh
  rw [show r19.margin = ⟨154311,0,-213928,-159664,-235928,334152,11448,-44718,43132004330⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.floorRow = ⟨10,0,0,23,1,-1,1,-13,-1036316⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r19.lossRow = ⟨0,0,0,-124,0,0,-952,0,59900928⟩ by
        decide +kernel,
      show r19.ceilingRow = ⟨-10,0,0,-23,-1,0,-1,13,66618506⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r20 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,112,29,23,48,74963,2538,150192,2353,133978,23073,377490,⟨563994,732825,1434079,1391409,1125775,1598097⟩⟩
theorem sound20 : r20.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r20.by_tests (by decide +kernel)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34031608145⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-868451⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,88154136⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66974925⟩ v := by
  have hh := r20.omitted v hc h sound20 rfl
  unfold Conflict at hh
  rw [show r20.margin = ⟨291627,0,-168831,-127905,-183615,261183,3476,-34315,34031608145⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.floorRow = ⟨29,0,0,23,1,-1,2,-13,-868451⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r20.lossRow = ⟨0,0,0,-98,0,0,-696,0,88154136⟩ by
        decide +kernel,
      show r20.ceilingRow = ⟨-29,0,0,-23,-1,0,-2,13,66974925⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r24 : Round := ⟨⟨112,27,82,2,27,25,9,27,27⟩,false,127,112,64,18,36552,2786,173908,2592,155997,27230,2478196,⟨717276,894880,1728297,1730492,1382917,1903986⟩⟩
theorem sound24 : r24.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r24.by_tests (by decide +kernel)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨571564,0,-177604,-100402,-173494,272132,2195,-33645,34443940250⟩ v ∨
    Row.Holds ⟨112,0,0,27,0,-3,0,-14,-1097834⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-2015,0,45139250⟩ v ∨
    Row.Holds ⟨-112,0,0,-27,0,2,0,14,66417882⟩ v := by
  have hh := r24.omitted v hc h sound24 rfl
  unfold Conflict at hh
  rw [show r24.margin = ⟨571564,0,-177604,-100402,-173494,272132,2195,-33645,34443940250⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.floorRow = ⟨112,0,0,27,0,-3,0,-14,-1097834⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r24.lossRow = ⟨0,0,0,-38,0,0,-2015,0,45139250⟩ by
        decide +kernel,
      show r24.ceilingRow = ⟨-112,0,0,-27,0,2,0,14,66417882⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r25 : Round := ⟨⟨116,28,79,0,24,24,10,24,19⟩,false,122,15,28,22,34047,2987,193140,2786,173908,27308,200952,⟨717292,932430,1739448,1747032,1409970,1850426⟩⟩
theorem sound25 : r25.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r25.by_tests (by decide +kernel)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43320906804⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,0,-14,-1107886⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-812,0,22708015⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,0,14,65903650⟩ v := by
  have hh := r25.omitted v hc h sound25 rfl
  unfold Conflict at hh
  rw [show r25.margin = ⟨208668,0,-215138,-159210,-239934,337106,7584,-45250,43320906804⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.floorRow = ⟨15,0,0,24,-5,-1,0,-14,-1107886⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r25.lossRow = ⟨0,0,0,-46,0,0,-812,0,22708015⟩ by
        decide +kernel,
      show r25.ceilingRow = ⟨-15,0,0,-24,5,0,0,14,65903650⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r26 : Round := ⟨⟨110,26,75,0,23,23,13,23,14⟩,false,127,65,33,18,45071,2646,161910,2457,144846,26460,1160289,⟨661626,859824,1606599,1615848,1396023,1600376⟩⟩
theorem sound26 : r26.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r26.by_tests (by decide +kernel)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨559611,0,-198198,-147444,-222668,309582,9249,-44775,39936846410⟩ v ∨
    Row.Holds ⟨65,0,0,23,-9,-1,0,-10,-1035233⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-918,0,29114574⟩ v ∨
    Row.Holds ⟨-65,0,0,-23,9,0,0,10,66617423⟩ v := by
  have hh := r26.omitted v hc h sound26 rfl
  unfold Conflict at hh
  rw [show r26.margin = ⟨559611,0,-198198,-147444,-222668,309582,9249,-44775,39936846410⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.floorRow = ⟨65,0,0,23,-9,-1,0,-10,-1035233⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r26.lossRow = ⟨0,0,0,-38,0,0,-918,0,29114574⟩ by
        decide +kernel,
      show r26.ceilingRow = ⟨-65,0,0,-23,9,0,0,10,66617423⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r27 : Round := ⟨⟨101,25,69,0,21,23,10,21,1⟩,false,133,39,65,18,53619,2327,131326,2150,116525,25691,618240,⟨592370,773870,1439459,1502613,1206358,1150905⟩⟩
theorem sound27 : r27.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r27.by_tests (by decide +kernel)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36500369109⟩ v ∨
    Row.Holds ⟨39,0,0,23,-22,-1,-2,-13,-926994⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ v ∨
    Row.Holds ⟨-39,0,0,-23,22,0,2,13,67688823⟩ v := by
  have hh := r27.omitted v hc h sound27 rfl
  unfold Conflict at hh
  rw [show r27.margin = ⟨383709,0,-181500,-137850,-213494,283800,11772,-37728,36500369109⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.floorRow = ⟨39,0,0,23,-22,-1,-2,-13,-926994⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r27.lossRow = ⟨0,0,0,-38,0,0,-1650,0,67235718⟩ by
        decide +kernel,
      show r27.ceilingRow = ⟨-39,0,0,-23,22,0,2,13,67688823⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r30 : Round := ⟨⟨108,26,73,0,21,25,9,21,19⟩,false,139,24,34,18,28024,2592,155997,2405,139360,28398,372420,⟨688167,898065,1637350,1765399,1353139,1827016⟩⟩
theorem sound30 : r30.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r30.by_tests (by decide +kernel)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42133002155⟩ v ∨
    Row.Holds ⟨24,0,0,25,-6,-1,-4,-16,-1130046⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-875,0,18634630⟩ v ∨
    Row.Holds ⟨-24,0,0,-25,6,0,4,16,66974378⟩ v := by
  have hh := r30.omitted v hc h sound30 rfl
  unfold Conflict at hh
  rw [show r30.margin = ⟨309132,0,-209898,-157384,-232005,331890,14457,-42108,42133002155⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.floorRow = ⟨24,0,0,25,-6,-1,-4,-16,-1130046⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r30.lossRow = ⟨0,0,0,-38,0,0,-875,0,18634630⟩ by
        decide +kernel,
      show r30.ceilingRow = ⟨-24,0,0,-25,6,0,4,16,66974378⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r31 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,88,127,37,34,73951,3472,243536,3255,221030,22351,2269324,⟨647774,831779,1577381,1572791,1319414,1725522⟩⟩
theorem sound31 : r31.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r31.by_tests (by decide +kernel)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37057669249⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-991713⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64476767⟩ v := by
  have hh := r31.omitted v hc h sound31 rfl
  unfold Conflict at hh
  rw [show r31.margin = ⟨569253,0,-184005,-137535,-197433,283185,-4590,-37186,37057669249⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.floorRow = ⟨127,0,0,27,-2,-1,0,-13,-991713⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r31.lossRow = ⟨0,0,0,-70,0,0,-1178,0,98352170⟩ by
        decide +kernel,
      show r31.ceilingRow = ⟨-127,0,0,-27,2,0,0,13,64476767⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r33 : Round := ⟨⟨117,28,80,0,20,25,11,20,25⟩,false,108,110,29,18,57646,3016,196533,2814,177072,24630,2130544,⟨655554,848796,1479627,1608300,1303124,1818730⟩⟩
theorem sound33 : r33.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r33.by_tests (by decide +kernel)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨578756,0,-193242,-143754,-210430,301098,5523,-39644,38909013446⟩ v ∨
    Row.Holds ⟨110,0,0,25,0,-1,-5,-14,-1060392⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-720,0,32857080⟩ v ∨
    Row.Holds ⟨-110,0,0,-25,0,0,5,14,65725085⟩ v := by
  have hh := r33.omitted v hc h sound33 rfl
  unfold Conflict at hh
  rw [show r33.margin = ⟨578756,0,-193242,-143754,-210430,301098,5523,-39644,38909013446⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.floorRow = ⟨110,0,0,25,0,-1,-5,-14,-1060392⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r33.lossRow = ⟨0,0,0,-38,0,0,-720,0,32857080⟩ by
        decide +kernel,
      show r33.ceilingRow = ⟨-110,0,0,-25,0,0,5,14,65725085⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r35 : Round := ⟨⟨92,23,63,0,21,21,6,21,21⟩,false,155,24,44,24,46212,1956,100648,1794,88297,26904,372180,⟨568930,746030,1431477,1446618,1077498,1641470⟩⟩
theorem sound35 : r35.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r35.by_tests (by decide +kernel)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨273516,0,-177100,-135604,-194852,276276,15141,-34440,35634112110⟩ v ∨
    Row.Holds ⟨24,0,0,21,0,-1,0,-15,-817610⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-1125,0,51986250⟩ v ∨
    Row.Holds ⟨-24,0,0,-21,0,0,0,15,68759078⟩ v := by
  have hh := r35.omitted v hc h sound35 rfl
  unfold Conflict at hh
  rw [show r35.margin = ⟨273516,0,-177100,-135604,-194852,276276,15141,-34440,35634112110⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.floorRow = ⟨24,0,0,21,0,-1,0,-15,-817610⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r35.lossRow = ⟨0,0,0,-50,0,0,-1125,0,51986250⟩ by
        decide +kernel,
      show r35.ceilingRow = ⟨-24,0,0,-21,0,0,0,15,68759078⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r43 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,134,75,45,41,9898,3045,199955,2842,180264,30044,1556556,⟨798034,1038232,1955450,1998150,1628291,2202501⟩⟩
theorem sound43 : r43.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r43.by_tests (by decide +kernel)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48342847630⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1192573⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65726195⟩ v := by
  have hh := r43.omitted v hc h sound43 rfl
  unfold Conflict at hh
  rw [show r43.margin = ⟨696744,0,-240198,-178774,-264439,377986,12656,-50757,48342847630⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.floorRow = ⟨75,0,0,26,-2,-1,-1,-14,-1192573⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r43.lossRow = ⟨0,0,0,-84,0,0,-1334,0,19119072⟩ by
        decide +kernel,
      show r43.ceilingRow = ⟨-75,0,0,-26,2,0,1,14,65726195⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r44 : Round := ⟨⟨116,28,79,0,23,24,14,23,7⟩,false,137,75,42,29,7465,2987,193140,2786,173908,30323,1589802,⟨797872,1039680,1905242,1947372,1700274,1711519⟩⟩
theorem sound44 : r44.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r44.by_tests (by decide +kernel)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48781901389⟩ v ∨
    Row.Holds ⟨75,0,0,24,-17,-1,-1,-10,-1108361⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,17,0,1,10,65904125⟩ v := by
  have hh := r44.omitted v hc h sound44 rfl
  unfold Conflict at hh
  rw [show r44.margin = ⟨684423,0,-241808,-179940,-279638,378896,11807,-56132,48781901389⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.floorRow = ⟨75,0,0,24,-17,-1,-1,-10,-1108361⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r44.lossRow = ⟨0,0,0,-60,0,0,-1161,0,9627270⟩ by
        decide +kernel,
      show r44.ceilingRow = ⟨-75,0,0,-24,17,0,1,10,65904125⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r45 : Round := ⟨⟨115,28,81,1,24,26,8,24,15⟩,false,138,75,38,28,7170,2958,189776,2758,170772,30358,1600884,⟨803244,1026450,1893485,1995616,1522514,1871237⟩⟩
theorem sound45 : r45.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r45.by_tests (by decide +kernel)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44248678668⟩ v ∨
    Row.Holds ⟨75,0,0,27,-12,-2,-3,-17,-1144697⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,12,1,3,17,66071532⟩ v := by
  have hh := r45.omitted v hc h sound45 rfl
  unfold Conflict at hh
  rw [show r45.margin = ⟨675966,0,-223206,-149500,-239917,347488,11057,-42984,44248678668⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.floorRow = ⟨75,0,0,27,-12,-2,-3,-17,-1144697⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r45.lossRow = ⟨0,0,0,-58,0,0,-1092,0,8107008⟩ by
        decide +kernel,
      show r45.ceilingRow = ⟨-75,0,0,-27,12,1,3,17,66071532⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r46 : Round := ⟨⟨118,29,80,0,27,27,11,27,20⟩,false,131,75,17,6,9206,3135,206570,2929,186441,29915,1564380,⟨793755,1035035,2012468,2023619,1594599,2081510⟩⟩
theorem sound46 : r46.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r46.by_tests (by decide +kernel)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨679245,0,-241280,-180879,-267296,380770,11151,-49620,48542473605⟩ v ∨
    Row.Holds ⟨75,0,0,27,-7,-1,0,-16,-1190999⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-558,0,1159704⟩ v ∨
    Row.Holds ⟨-75,0,0,-27,7,0,0,16,65724621⟩ v := by
  have hh := r46.omitted v hc h sound46 rfl
  unfold Conflict at hh
  rw [show r46.margin = ⟨679245,0,-241280,-180879,-267296,380770,11151,-49620,48542473605⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.floorRow = ⟨75,0,0,27,-7,-1,0,-16,-1190999⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r46.lossRow = ⟨0,0,0,-14,0,0,-558,0,1159704⟩ by
        decide +kernel,
      show r46.ceilingRow = ⟨-75,0,0,-27,7,0,0,16,65724621⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r47 : Round := ⟨⟨118,28,80,0,22,26,18,22,14⟩,false,134,75,18,13,9898,3045,199955,2842,180264,30044,1556556,⟨798034,1038232,1865209,1998150,1819968,1907961⟩⟩
theorem sound47 : r47.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r47.by_tests (by decide +kernel)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696744,0,-240198,-178774,-270339,377986,12765,-62170,48386141034⟩ v ∨
    Row.Holds ⟨75,0,0,26,-12,-1,-4,-8,-1191132⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-494,0,2632336⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,12,0,4,8,65724754⟩ v := by
  have hh := r47.omitted v hc h sound47 rfl
  unfold Conflict at hh
  rw [show r47.margin = ⟨696744,0,-240198,-178774,-270339,377986,12765,-62170,48386141034⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.floorRow = ⟨75,0,0,26,-12,-1,-4,-8,-1191132⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r47.lossRow = ⟨0,0,0,-28,0,0,-494,0,2632336⟩ by
        decide +kernel,
      show r47.ceilingRow = ⟨-75,0,0,-26,12,0,4,8,65724754⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r48 : Round := ⟨⟨117,28,80,0,22,26,7,22,18⟩,false,135,75,22,18,9559,3016,196533,2814,177072,30084,1567638,⟨803514,1045518,1877252,2010972,1486064,2038805⟩⟩
theorem sound48 : r48.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r48.by_tests (by decide +kernel)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨688662,0,-242004,-183270,-268505,377076,13384,-46688,48944279459⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-19,-1060275⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-598,0,4176409⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,19,65724968⟩ v := by
  have hh := r48.omitted v hc h sound48 rfl
  unfold Conflict at hh
  rw [show r48.margin = ⟨688662,0,-242004,-183270,-268505,377076,13384,-46688,48944279459⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.floorRow = ⟨75,0,0,26,-8,-1,-4,-19,-1060275⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r48.lossRow = ⟨0,0,0,-38,0,0,-598,0,4176409⟩ by
        decide +kernel,
      show r48.ceilingRow = ⟨-75,0,0,-26,8,0,4,19,65724968⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r49 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,125,75,91,80,4494,3441,239630,3225,217370,30225,1535430,⟨869240,1127780,2008473,2108416,1707270,2362448⟩⟩
theorem sound49 : r49.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r49.by_tests (by decide +kernel)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52325041420⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1041381⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64657506⟩ v := by
  have hh := r49.omitted v hc h sound49 rfl
  unfold Conflict at hh
  rw [show r49.margin = ⟨731445,0,-258540,-194786,-284257,399900,9268,-52229,52325041420⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.floorRow = ⟨75,0,0,26,-1,-1,-3,-15,-1041381⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r49.lossRow = ⟨0,0,0,-162,0,0,-2484,0,33474384⟩ by
        decide +kernel,
      show r49.ceilingRow = ⟨-75,0,0,-26,1,0,3,15,64657506⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r50 : Round := ⟨⟨75,18,79,10,31,20,7,31,19⟩,false,230,75,28,77,17092,1273,53181,1143,45192,31043,1918668,⟨674635,658205,1431581,1396231,1295563,934764⟩⟩
theorem sound50 : r50.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r50.by_tests (by decide +kernel)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨409557,0,16430,193264,119994,-48683,-4307,7539,-11609426729⟩ v ∨
    Row.Holds ⟨75,0,0,30,-11,-11,1,-3,-978870⟩ v ∨
    Row.Holds ⟨0,0,0,-156,0,0,-1015,0,38657580⟩ v ∨
    Row.Holds ⟨-75,0,0,-30,11,10,-1,3,71148545⟩ v := by
  have hh := r50.omitted v hc h sound50 rfl
  unfold Conflict at hh
  rw [show r50.margin = ⟨409557,0,16430,193264,119994,-48683,-4307,7539,-11609426729⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.floorRow = ⟨75,0,0,30,-11,-11,1,-3,-978870⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r50.lossRow = ⟨0,0,0,-156,0,0,-1015,0,38657580⟩ by
        decide +kernel,
      show r50.ceilingRow = ⟨-75,0,0,-30,11,10,-1,3,71148545⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
def r36 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,122,10,60,200,16148,3345,232190,3132,210395,29118,127611,⟨903560,1163226,1724398,1726156,1767131,2754308⟩⟩
theorem sound36 : r36.Sound := by
  refine ⟨?_,?_,?_⟩
  · simp only [Safe,gain,charge_eq]; decide +kernel
  · unfold Match; decide +kernel
  · exact r36.by_tests (by decide +kernel)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53245328833⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-328055⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,197966106⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63944180⟩ v := by
  have hh := r36.omitted v hc h sound36 rfl
  unfold Conflict at hh
  rw [show r36.margin = ⟨163569,0,-259666,-213514,-271084,378972,1758,-40975,53245328833⟩ by
        simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.floorRow = ⟨10,0,0,12,26,-1,0,0,-328055⟩ by
        simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel,
      show r36.lossRow = ⟨0,0,0,-402,0,0,-976,0,197966106⟩ by
        decide +kernel,
      show r36.ceilingRow = ⟨-10,0,0,-12,-26,0,0,0,63944180⟩ by
        simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel] at hh
  exact hh
end Round
end Adjust
end Deck
end Pressure
end Quartz71
end
end
