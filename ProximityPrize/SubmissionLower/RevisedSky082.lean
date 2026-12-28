import ProximityPrize.SubmissionLower.RevisedSky081
import ProximityPrize.SubmissionLower.RevisedQuartzPlans0
import ProximityPrize.SubmissionLower.RevisedQuartzPlans1
set_option linter.all false
set_option Elab.async false

section AgMerge_RevisedQuartzPlans2
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
private theorem confirm {p : Round}
    (safe : p.Safe := by simp only [Safe,gain,charge_eq]; decide +kernel)
    (eq : p.Match := by unfold Match; decide +kernel)
    (ht : p.tests := by decide +kernel) : p.Sound :=
  ⟨safe,eq,p.by_tests ht⟩

private theorem deriveRows {p : Round} {v : Profile} {a b c d : Row}
    (h : p.Conflict v)
    (ha : p.margin = a := by simp only [margin,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hb : p.floorRow = b := by simp only [floorRow,yieldRow,limit,gain,charge_eq]; decide +kernel)
    (hc : p.lossRow = c := by decide +kernel)
    (hd : p.ceilingRow = d := by simp only [ceilingRow,yieldRow,limit,gain,charge_eq]; decide +kernel) :
    a.Holds v ∨ b.Holds v ∨ c.Holds v ∨ d.Holds v := by
  unfold Conflict at h
  rw [ha,hb,hc,hd] at h
  exact h

def r2 : Round := ⟨⟨75,18,79,10,26,23,11,26,19⟩,false,241,75,12,104,96550,1273,53181,1143,45192,32473,2008230,⟨705809,689005,1330657,1567441,1499745,978885⟩⟩
theorem sound2 : r2.Sound := confirm (p := r2)
theorem miss2 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨427245,0,16804,193173,133934,-50410,9473,2750,-12294296096⟩ v ∨
    Row.Holds ⟨75,0,0,33,-14,-11,-7,-2,-986378⟩ v ∨
    Row.Holds ⟨0,0,0,-210,0,0,-390,0,131788020⟩ v ∨
    Row.Holds ⟨-75,0,0,-33,14,10,7,2,71156053⟩ v :=
  deriveRows (r2.omitted v hc h sound2 rfl)
def r5 : Round := ⟨⟨126,29,87,0,27,26,15,27,25⟩,false,142,127,23,51,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2364398,2058229,2650143⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨818157,0,-290319,-220764,-319294,445701,13386,-62870,58807134340⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,1,-11,-1000233⟩ v ∨
    Row.Holds ⟨0,0,0,-104,0,0,-744,0,86169408⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,-1,11,64485287⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r8 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,184,36,13,15,71396,2275,129025,2100,114400,34300,744624,⟨964924,1056368,1869252,1860978,1879660,1869024⟩⟩
theorem sound8 : r8.Sound := confirm (p := r8)
theorem miss8 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨490176,0,-91444,87190,-8046,109900,-8274,-18682,11982963344⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-799060⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-420,0,15992256⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67429818⟩ v :=
  deriveRows (r8.omitted v hc h sound8 rfl)
def r11 : Round := ⟨⟨102,24,94,8,26,18,10,26,27⟩,false,182,36,10,10,74477,2275,129025,2100,114400,33950,736668,⟨955018,1045326,1850090,1841526,1859960,1882672⟩⟩
theorem sound11 : r11.Sound := confirm (p := r11)
theorem miss11 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨485532,0,-90308,86500,-7196,108500,-8564,-18434,11818754158⟩ v ∨
    Row.Holds ⟨36,0,0,26,1,-9,0,0,-798862⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-330,0,9011475⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,-1,8,0,0,67429620⟩ v :=
  deriveRows (r11.omitted v hc h sound11 rfl)
def r14 : Round := ⟨⟨126,29,89,0,24,21,14,24,24⟩,false,139,75,1,1,74711,3375,235970,3161,213933,32907,1655388,⟨998858,1291004,2296952,2208630,2039184,2629358⟩⟩
theorem sound14 : r14.Sound := confirm (p := r14)
theorem miss14 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨812637,0,-292146,-226579,-322007,436218,10399,-60903,59671811647⟩ v ∨
    Row.Holds ⟨75,0,0,21,3,-1,3,-7,-641577⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-56,0,298836⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-3,0,-3,7,64126631⟩ v :=
  deriveRows (r14.omitted v hc h sound14 rfl)
def r17 : Round := ⟨⟨116,28,79,0,22,24,10,22,19⟩,false,148,15,28,20,79972,2987,193140,2786,173908,32534,243384,⟨856964,1118330,2015101,2094288,1693890,2224722⟩⟩
theorem sound17 : r17.Sound := confirm (p := r17)
theorem miss17 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨244626,0,-261366,-195142,-293104,409542,14119,-55078,52565151638⟩ v ∨
    Row.Holds ⟨15,0,0,24,-5,-1,-2,-14,-1115461⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-754,0,48701730⟩ v ∨
    Row.Holds ⟨-15,0,0,-24,5,0,2,14,65911225⟩ v :=
  deriveRows (r17.omitted v hc h sound17 rfl)
def r23 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,80187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53173090319⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1067351⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3848880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732044⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r29 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,5,4,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16856609868⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101445⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-192,0,692700⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635067⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r38 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,158,83,2,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2502186,2339364,2017409,2489642⟩⟩
theorem sound38 : r38.Sound := confirm (p := r38)
theorem miss38 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,14563,-68292,58557573749⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1198288⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-102,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65731910⟩ v :=
  deriveRows (r38.omitted v hc h sound38 rfl)
def r41 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,162,83,3,1,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2304187,2433004,1877397,2550106⟩⟩
theorem sound41 : r41.Sound := confirm (p := r41)
theorem miss41 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,19914,-61510,60075374806⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198239⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-108,0,359112⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731861⟩ v :=
  deriveRows (r41.omitted v hc h sound41 rfl)
def r47 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,3,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17115033450⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101485⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-256,0,622624⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635107⟩ v :=
  deriveRows (r47.omitted v hc h sound47 rfl)
def r50 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,162,83,2,3,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2304187,2433004,1877397,2550106⟩⟩
theorem sound50 : r50.Sound := confirm (p := r50)
theorem miss50 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,19914,-61510,60074648786⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198259⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-81,0,538668⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731881⟩ v :=
  deriveRows (r50.omitted v hc h sound50 rfl)
def r59 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,158,83,3,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2428771,2339364,2017409,2489642⟩⟩
theorem sound59 : r59.Sound := confirm (p := r59)
theorem miss59 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17024,-68292,58557928519⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1198278⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-128,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65731900⟩ v :=
  deriveRows (r59.omitted v hc h sound59 rfl)
def r62 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,158,83,4,1,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2539361,2339364,2017409,2489642⟩⟩
theorem sound62 : r62.Sound := confirm (p := r62)
theorem miss62 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,12865,-68292,58557396364⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1198293⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-175,0,521550⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65731915⟩ v :=
  deriveRows (r62.omitted v hc h sound62 rfl)
def r65 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,158,83,3,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1797016,2489642⟩⟩
theorem sound65 : r65.Sound := confirm (p := r65)
theorem miss65 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59458,58557467318⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1198291⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,834480⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65731913⟩ v :=
  deriveRows (r65.omitted v hc h sound65 rfl)
def r71 : Round := ⟨⟨118,29,80,0,25,26,10,25,20⟩,false,158,83,2,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1869351,2489642⟩⟩
theorem sound71 : r71.Sound := confirm (p := r71)
theorem miss71 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-60839,58558389720⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-16,-1198265⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-87,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,16,65731887⟩ v :=
  deriveRows (r71.omitted v hc h sound71 rfl)
def r74 : Round := ⟨⟨118,29,80,0,24,26,11,24,20⟩,false,162,83,2,0,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2339918,2433004,1952029,2550106⟩⟩
theorem sound74 : r74.Sound := confirm (p := r74)
theorem miss74 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,20484,-63540,60077153555⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-15,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-84,0,134667⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,15,65731812⟩ v :=
  deriveRows (r74.omitted v hc h sound74 rfl)
def r80 : Round := ⟨⟨118,29,80,0,25,26,7,25,20⟩,false,158,83,3,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1761397,2489642⟩⟩
theorem sound80 : r80.Sound := confirm (p := r80)
theorem miss80 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59316,58556580393⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-19,-1198316⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,19,65731938⟩ v :=
  deriveRows (r80.omitted v hc h sound80 rfl)
def r83 : Round := ⟨⟨118,29,80,0,25,26,11,25,20⟩,false,158,83,2,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1905909,2489642⟩⟩
theorem sound83 : r83.Sound := confirm (p := r83)
theorem miss83 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-61920,58557502795⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-15,-1198290⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-87,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,15,65731912⟩ v :=
  deriveRows (r83.omitted v hc h sound83 rfl)
def r86 : Round := ⟨⟨118,28,80,0,27,25,13,27,20⟩,false,161,83,4,4,53570,3045,199955,2842,180264,35525,2119334,⟨945994,1234954,2390343,2338394,1976645,2484509⟩⟩
theorem sound86 : r86.Sound := confirm (p := r86)
theorem miss86 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨829241,0,-288960,-215315,-323740,454720,19101,-64551,58130970379⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1198354⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-155,0,1339200⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65731976⟩ v :=
  deriveRows (r86.omitted v hc h sound86 rfl)
def r89 : Round := ⟨⟨118,28,80,0,27,25,11,27,20⟩,false,154,75,17,21,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2293568,2242088,1823400,2380776⟩⟩
theorem sound89 : r89.Sound := confirm (p := r89)
theorem miss89 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-309208,434826,16728,-58768,55520655406⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,2,-14,-1199164⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-558,0,26174808⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-2,14,65732786⟩ v :=
  deriveRows (r89.omitted v hc h sound89 rfl)
def r92 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,158,83,4,5,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1942816,2489642⟩⟩
theorem sound92 : r92.Sound := confirm (p := r92)
theorem miss92 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-64653,58554274388⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1198381⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-155,0,1564650⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65732003⟩ v :=
  deriveRows (r92.omitted v hc h sound92 rfl)
def r101 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,150,83,10,8,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2314667,2227332,1919881,2435244⟩⟩
theorem sound101 : r101.Sound := confirm (p := r101)
theorem miss101 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,14152,-64668,55513553667⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1198642⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-352,0,6602112⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65732264⟩ v :=
  deriveRows (r101.omitted v hc h sound101 rfl)
def r107 : Round := ⟨⟨118,29,80,0,25,26,14,25,26⟩,false,158,83,2,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,2017409,2699395⟩⟩
theorem sound107 : r107.Sound := confirm (p := r107)
theorem miss107 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-323251,459853,19606,-66989,58557502795⟩ v ∨
    Row.Holds ⟨83,0,0,26,0,-1,-1,-12,-1198290⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-87,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,12,65731912⟩ v :=
  deriveRows (r107.omitted v hc h sound107 rfl)
def r113 : Round := ⟨⟨118,29,80,0,23,27,12,23,25⟩,false,153,65,17,17,61240,3135,206570,2929,186441,34447,1510022,⟨916075,1198187,2184181,2341013,1884071,2583650⟩⟩
theorem sound113 : r113.Sound := confirm (p := r113)
theorem miss113 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨729033,0,-282112,-212757,-311531,445208,19044,-59763,56638432964⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-4,-15,-1198988⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-486,0,19841112⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,4,15,65732610⟩ v :=
  deriveRows (r113.omitted v hc h sound113 rfl)
def r116 : Round := ⟨⟨118,29,80,0,25,26,14,25,26⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,2017409,2699395⟩⟩
theorem sound116 : r116.Sound := confirm (p := r116)
theorem miss116 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-323251,459853,19606,-66989,58557431841⟩ v ∨
    Row.Holds ⟨83,0,0,26,0,-1,-1,-12,-1198292⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-145,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,12,65731914⟩ v :=
  deriveRows (r116.omitted v hc h sound116 rfl)
def r122 : Round := ⟨⟨117,28,80,0,23,25,8,23,18⟩,false,155,83,14,20,65939,3016,196533,2814,177072,34124,2043650,⟨913114,1191238,2168826,2254550,1729648,2326905⟩⟩
theorem sound122 : r122.Sound := confirm (p := r122)
theorem miss122 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨788642,0,-278124,-210212,-311223,433356,17476,-55206,56116264591⟩ v ∨
    Row.Holds ⟨83,0,0,25,-7,-1,-2,-17,-1067877⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-405,0,20770155⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,7,0,2,17,65732570⟩ v :=
  deriveRows (r122.omitted v hc h sound122 rfl)
def r134 : Round := ⟨⟨118,28,80,0,26,24,10,26,20⟩,false,153,83,18,43,67890,3045,199955,2842,180264,33901,2018422,⟨902154,1176666,2245253,2193374,1777142,2365957⟩⟩
theorem sound134 : r134.Sound := confirm (p := r134)
theorem miss134 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795361,0,-274512,-203084,-308187,431984,15923,-58382,55132879457⟩ v ∨
    Row.Holds ⟨83,0,0,24,-4,-1,2,-14,-1199724⟩ v ∨
    Row.Holds ⟨0,0,0,-88,0,0,-570,0,56754368⟩ v ∨
    Row.Holds ⟨-83,0,0,-24,4,0,-2,14,65733346⟩ v :=
  deriveRows (r134.omitted v hc h sound134 rfl)
def r140 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,157,83,12,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1786133,2474526⟩⟩
theorem sound140 : r140.Sound := confirm (p := r140)
theorem miss140 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60380,58167669433⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1198597⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-403,0,4209816⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65732219⟩ v :=
  deriveRows (r140.omitted v hc h sound140 rfl)
def r143 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,158,83,5,5,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1905909,2489642⟩⟩
theorem sound143 : r143.Sound := confirm (p := r143)
theorem miss143 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-63223,58553316509⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198408⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-186,0,1877580⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65732030⟩ v :=
  deriveRows (r143.omitted v hc h sound143 rfl)
def r146 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,158,83,6,5,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1905909,2489642⟩⟩
theorem sound146 : r146.Sound := confirm (p := r146)
theorem miss146 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-63223,58552358630⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198435⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-217,0,2190510⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65732057⟩ v :=
  deriveRows (r146.omitted v hc h sound146 rfl)
def r149 : Round := ⟨⟨118,29,80,0,25,26,10,25,26⟩,false,158,83,3,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1869351,2699395⟩⟩
theorem sound149 : r149.Sound := confirm (p := r149)
theorem miss149 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-323251,459853,19606,-60839,58556580393⟩ v ∨
    Row.Holds ⟨83,0,0,26,0,-1,-1,-16,-1198316⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,16,65731938⟩ v :=
  deriveRows (r149.omitted v hc h sound149 rfl)
def r152 : Round := ⟨⟨118,29,80,0,30,25,14,30,26⟩,false,158,83,3,1,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2502186,2339364,2017409,2699395⟩⟩
theorem sound152 : r152.Sound := confirm (p := r152)
theorem miss152 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-324554,459853,14563,-68292,58558638059⟩ v ∨
    Row.Holds ⟨83,0,0,25,1,-1,5,-11,-1198258⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-136,0,417240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,-1,0,-5,11,65731880⟩ v :=
  deriveRows (r152.omitted v hc h sound152 rfl)
def r161 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,157,83,7,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1858038,2474526⟩⟩
theorem sound161 : r161.Sound := confirm (p := r161)
theorem miss161 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-61743,58172431018⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1198462⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-248,0,2590656⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65732084⟩ v :=
  deriveRows (r161.omitted v hc h sound161 rfl)
def r173 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,162,76,3,2,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1876988,2602783⟩⟩
theorem sound173 : r173.Sound := confirm (p := r173)
theorem miss173 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨801564,0,-290766,-220110,-323059,453054,19903,-59258,58730847416⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1067192⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-116,0,641640⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65731885⟩ v :=
  deriveRows (r173.omitted v hc h sound173 rfl)
def r179 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,159,76,1,0,58815,3016,196533,2814,177072,34932,1865514,⟨935034,1220382,2290547,2309550,1879781,2556538⟩⟩
theorem sound179 : r179.Sound := confirm (p := r179)
theorem miss179 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789318,0,-285348,-215868,-316852,444612,19003,-59279,57623822951⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1067092⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-58,0,117626⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65731785⟩ v :=
  deriveRows (r179.omitted v hc h sound179 rfl)
def r185 : Round := ⟨⟨118,29,107,9,29,25,7,29,25⟩,false,152,94,3,4,63057,3135,206570,2929,186441,34241,2428395,⟨1084476,1190771,2104369,2255340,1959711,1964141⟩⟩
theorem sound185 : r185.Sound := confirm (p := r185)
theorem miss185 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨790259,0,-106295,99625,-16970,134110,-20234,-12540,13998900490⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-5,-9,-1101381⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-132,0,1261100⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,5,9,65635003⟩ v :=
  deriveRows (r185.omitted v hc h sound185 rfl)
def r188 : Round := ⟨⟨118,28,80,0,25,24,8,25,25⟩,false,154,75,5,9,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2206925,1718976,2548763⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-204477,-307734,434826,16419,-57715,55543709710⟩ v ∨
    Row.Holds ⟨75,0,0,24,1,-1,1,-16,-1198488⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-174,0,3965880⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,-1,0,-1,16,65732110⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r194 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,150,94,9,8,66690,3135,206570,2929,186441,33829,2398005,⟨1071304,1175939,2113254,2227332,1970093,1939259⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781921,0,-104635,98793,-16388,131960,-21238,-13393,13727787228⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1101709⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,6001920⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65635331⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r212 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,5,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound212 : r212.Sound := confirm (p := r212)
theorem miss212 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17111506800⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101575⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-288,0,1050678⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635197⟩ v :=
  deriveRows (r212.omitted v hc h sound212 rfl)
def r251 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,143,10,60,200,68691,3345,232190,3132,210395,33591,149472,⟨1044365,1349097,2001031,2004175,2052458,3198017⟩⟩
theorem sound251 : r251.Sound := confirm (p := r251)
theorem miss251 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62351242246⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-336785⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,842195829⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63952910⟩ v :=
  deriveRows (r251.omitted v hc h sound251 rfl)
def r254 : Round := ⟨⟨124,30,104,5,0,1,1,20,21⟩,true,147,11,17,2000000,56146,3410,235755,3195,213740,34800,178122,⟨1167770,1384325,2141410,2172087,2176467,2376643⟩⟩
theorem sound254 : r254.Sound := confirm (p := r254)
theorem miss254 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨204678,0,-216555,-56962,-204556,292470,-4123,-4380,40507455505⟩ v ∨
    Row.Holds ⟨11,0,0,21,0,-6,-1,0,-325869⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-72,0,2021185010592⟩ v ∨
    Row.Holds ⟨-11,0,0,-21,0,5,1,0,64073065⟩ v :=
  deriveRows (r254.omitted v hc h sound254 rfl)
def r257 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,10,1000000,59424,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound257 : r257.Sound := confirm (p := r257)
theorem miss257 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨737739,0,-250272,-154679,-237501,344178,0,0,49104103378⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-95835⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,653642653642⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64629457⟩ v :=
  deriveRows (r257.omitted v hc h sound257 rfl)
def r260 : Round := ⟨⟨123,29,96,3,20,8,2,32,14⟩,true,147,74,16,71,64308,3285,224720,3074,203406,34091,1716260,⟨1071185,1313410,2495009,2108188,1933151,2162776⟩⟩
theorem sound260 : r260.Sound := confirm (p := r260)
theorem miss260 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨806474,0,-242225,-112958,-259134,346531,22271,-29509,47184578116⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,12,-6,-574629⟩ v ∨
    Row.Holds ⟨0,0,0,-144,0,0,-408,0,78710544⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-12,6,64452896⟩ v :=
  deriveRows (r260.omitted v hc h sound260 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
end AgMerge_RevisedQuartzPlans2

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72.Pressure.Deck.Adjust.Round
theorem pay1 {v : Profile} {r1 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ)
    (ok : (r1.times k1).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.mul h1 k1) ok

theorem pay2 {v : Profile} {r1 r2 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ)
    (ok : (Row.add (r1.times k1) (r2.times k2)).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) ok

theorem pay3 {v : Profile} {r1 r2 r3 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ)
    (ok : (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) ok

theorem pay4 {v : Profile} {r1 r2 r3 r4 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) ok

theorem pay5 {v : Profile} {r1 r2 r3 r4 r5 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (Row.add (r4.times k4) (r5.times k5)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)))) ok

theorem pay6 {v : Profile} {r1 r2 r3 r4 r5 r6 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (r4.times k4) (Row.add (r5.times k5) (r6.times k6)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.mul h4 k4) (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)))) ok

theorem pay7 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ)
    (ok : (Row.add (Row.add (r1.times k1) (Row.add (r2.times k2) (r3.times k3))) (Row.add (Row.add (r4.times k4) (r5.times k5)) (Row.add (r6.times k6) (r7.times k7)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.mul h1 k1) (Row.sum (Row.mul h2 k2) (Row.mul h3 k3))) (Row.sum (Row.sum (Row.mul h4 k4) (Row.mul h5 k5)) (Row.sum (Row.mul h6 k6) (Row.mul h7 k7)))) ok

theorem pay8 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (r8.times k8)))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.mul h8 k8)))) ok

theorem pay9 {v : Profile} {r1 r2 r3 r4 r5 r6 r7 r8 r9 : Row} (hc : v.Condition)
    (h1 : r1.Holds v) (k1 : ℕ) (h2 : r2.Holds v) (k2 : ℕ) (h3 : r3.Holds v) (k3 : ℕ) (h4 : r4.Holds v) (k4 : ℕ) (h5 : r5.Holds v) (k5 : ℕ) (h6 : r6.Holds v) (k6 : ℕ) (h7 : r7.Holds v) (k7 : ℕ) (h8 : r8.Holds v) (k8 : ℕ) (h9 : r9.Holds v) (k9 : ℕ)
    (ok : (Row.add (Row.add (Row.add (r1.times k1) (r2.times k2)) (Row.add (r3.times k3) (r4.times k4))) (Row.add (Row.add (r5.times k5) (r6.times k6)) (Row.add (r7.times k7) (Row.add (r8.times k8) (r9.times k9))))).check = true := by decide +kernel) : False :=
  Row.reject (Row.bounded hc) (Row.sum (Row.sum (Row.sum (Row.mul h1 k1) (Row.mul h2 k2)) (Row.sum (Row.mul h3 k3) (Row.mul h4 k4))) (Row.sum (Row.sum (Row.mul h5 k5) (Row.mul h6 k6)) (Row.sum (Row.mul h7 k7) (Row.sum (Row.mul h8 k8) (Row.mul h9 k9))))) ok
end Quartz72.Pressure.Deck.Adjust.Round
end
