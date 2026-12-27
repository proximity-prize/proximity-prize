import ProximityPrize.SubmissionLower.RevisedSky081
set_option linter.all false
set_option Elab.async false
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
def r20 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,119,127,3,0,100682,3568,251072,3348,228098,29528,3055516,⟨859710,1115770,2101678,2107537,1808888,2328824⟩⟩
theorem sound20 : r20.Sound := confirm (p := r20)
theorem miss20 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨694540,0,-256060,-194511,-280343,395064,5859,-55687,51699140292⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-998316⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-124,0,402720⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64483370⟩ v :=
  deriveRows (r20.omitted v hc h sound20 rfl)
def r23 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,80187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53173090319⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1067351⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,3848880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65732044⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r26 : Round := ⟨⟨118,28,80,0,26,25,9,26,20⟩,false,154,75,19,27,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2258894,2242088,1753436,2380776⟩⟩
theorem sound26 : r26.Sound := confirm (p := r26)
theorem miss26 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-309208,434826,17298,-57012,55514857726⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-16,-1199334⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-600,0,37014880⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,16,65732956⟩ v :=
  deriveRows (r26.omitted v hc h sound26 rfl)
def r29 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,5,4,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound29 : r29.Sound := confirm (p := r29)
theorem miss29 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16856609868⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101445⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-192,0,692700⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635067⟩ v :=
  deriveRows (r29.omitted v hc h sound29 rfl)
def r32 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,5,0,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound32 : r32.Sound := confirm (p := r32)
theorem miss32 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16860952444⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101333⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-192,0,138540⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634955⟩ v :=
  deriveRows (r32.omitted v hc h sound32 rfl)
def r35 : Round := ⟨⟨118,29,80,0,28,25,14,28,20⟩,false,158,83,2,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2428771,2339364,2017409,2489642⟩⟩
theorem sound35 : r35.Sound := confirm (p := r35)
theorem miss35 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17024,-68292,58557928519⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-11,-1198278⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-96,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,11,65731900⟩ v :=
  deriveRows (r35.omitted v hc h sound35 rfl)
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
def r44 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,5,0,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17120989570⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101333⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-192,0,116742⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634955⟩ v :=
  deriveRows (r44.omitted v hc h sound44 rfl)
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
def r53 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,6,0,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound53 : r53.Sound := confirm (p := r53)
theorem miss53 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17119657280⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101367⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-224,0,136199⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634989⟩ v :=
  deriveRows (r53.omitted v hc h sound53 rfl)
def r56 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,154,83,2,4,59424,3135,206570,2929,186441,34653,2084400,⟨921635,1205603,2301111,2283348,1968645,2429178⟩⟩
theorem sound56 : r56.Sound := confirm (p := r56)
theorem miss56 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨791799,0,-283968,-211420,-319095,448137,16890,-66480,57041343523⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-90,0,891330⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65731916⟩ v :=
  deriveRows (r56.omitted v hc h sound56 rfl)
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
def r68 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,160,83,2,0,48524,3135,206570,2929,186441,35889,2162040,⟨954995,1250099,2277519,2404574,1855203,2519874⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨816747,0,-295104,-221361,-330634,465711,19388,-60742,59319102025⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-81,0,145566⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731812⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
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
def r77 : Round := ⟨⟨118,28,80,0,26,25,10,26,20⟩,false,154,75,20,22,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2258894,2242088,1788236,2380776⟩⟩
theorem sound77 : r77.Sound := confirm (p := r77)
theorem miss77 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-309208,434826,17298,-57708,55518404542⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-15,-1199230⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-630,0,31925334⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,15,65732852⟩ v :=
  deriveRows (r77.omitted v hc h sound77 rfl)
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
def r95 : Round := ⟨⟨118,29,80,0,24,26,9,24,20⟩,false,152,83,7,3,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2204728,2290854,1766427,2398946⟩⟩
theorem sound95 : r95.Sound := confirm (p := r95)
theorem miss95 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-209817,-313538,442279,17644,-57670,56279979223⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-17,-1198392⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,2017760⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,17,65732014⟩ v :=
  deriveRows (r95.omitted v hc h sound95 rfl)
def r98 : Round := ⟨⟨118,29,80,0,27,26,11,27,24⟩,false,155,75,1,0,57607,3135,206570,2929,186441,34859,1837404,⟨927195,1213019,2350292,2333499,1871319,2581567⟩⟩
theorem sound98 : r98.Sound := confirm (p := r98)
theorem miss98 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨777021,0,-285824,-214146,-317786,451066,18066,-60705,57424844675⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-15,-1198165⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-62,0,115210⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,15,65731787⟩ v :=
  deriveRows (r98.omitted v hc h sound98 rfl)
def r101 : Round := ⟨⟨118,29,80,0,28,25,14,28,22⟩,false,150,83,10,8,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2314667,2227332,1919881,2435244⟩⟩
theorem sound101 : r101.Sound := confirm (p := r101)
theorem miss101 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,14152,-64668,55513553667⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,3,-11,-1198642⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-352,0,6602112⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-3,11,65732264⟩ v :=
  deriveRows (r101.omitted v hc h sound101 rfl)
def r104 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,162,76,1,0,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1913702,2602783⟩⟩
theorem sound104 : r104.Sound := confirm (p := r104)
theorem miss104 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨801564,0,-290766,-220110,-323059,453054,19903,-60434,58734401216⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1067092⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-58,0,106940⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65731785⟩ v :=
  deriveRows (r104.omitted v hc h sound104 rfl)
def r107 : Round := ⟨⟨118,29,80,0,25,26,14,25,26⟩,false,158,83,2,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,2017409,2699395⟩⟩
theorem sound107 : r107.Sound := confirm (p := r107)
theorem miss107 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-323251,459853,19606,-66989,58557502795⟩ v ∨
    Row.Holds ⟨83,0,0,26,0,-1,-1,-12,-1198290⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-87,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,0,0,1,12,65731912⟩ v :=
  deriveRows (r107.omitted v hc h sound107 rfl)
def r110 : Round := ⟨⟨118,28,80,0,26,26,13,26,20⟩,false,159,83,2,3,57150,3045,199955,2842,180264,35119,2094106,⟨935034,1220382,2327099,2347300,1953165,2454871⟩⟩
theorem sound110 : r110.Sound := confirm (p := r110)
theorem miss110 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨820771,0,-285348,-213824,-318285,449036,20201,-62412,57396078975⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,0,-13,-1198268⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-90,0,685776⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,0,13,65731890⟩ v :=
  deriveRows (r110.omitted v hc h sound110 rfl)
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
def r119 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,157,76,3,0,62377,3016,196533,2814,177072,34528,1842974,⟨924074,1205810,2263647,2282050,1821518,2525708⟩⟩
theorem sound119 : r119.Sound := confirm (p := r119)
theorem miss119 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781154,0,-281736,-213040,-312714,438984,18403,-57388,56881711041⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1067142⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-116,0,249500⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65731835⟩ v :=
  deriveRows (r119.omitted v hc h sound119 rfl)
def r122 : Round := ⟨⟨117,28,80,0,23,25,8,23,18⟩,false,155,83,14,20,65939,3016,196533,2814,177072,34124,2043650,⟨913114,1191238,2168826,2254550,1729648,2326905⟩⟩
theorem sound122 : r122.Sound := confirm (p := r122)
theorem miss122 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨788642,0,-278124,-210212,-311223,433356,17476,-55206,56116264591⟩ v ∨
    Row.Holds ⟨83,0,0,25,-7,-1,-2,-17,-1067877⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-405,0,20770155⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,7,0,2,17,65732570⟩ v :=
  deriveRows (r122.omitted v hc h sound122 rfl)
def r125 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,150,83,11,6,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2349672,2227332,1919881,2435244⟩⟩
theorem sound125 : r125.Sound := confirm (p := r125)
theorem miss125 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,12976,-64668,55513925786⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1198631⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-396,0,5601792⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65732253⟩ v :=
  deriveRows (r125.omitted v hc h sound125 rfl)
def r128 : Round := ⟨⟨118,29,80,0,25,25,14,25,20⟩,false,158,83,5,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2339364,2017409,2489642⟩⟩
theorem sound128 : r128.Sound := confirm (p := r128)
theorem miss128 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18303,-68292,58556686824⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,0,-11,-1198313⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-174,0,938790⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,0,11,65731935⟩ v :=
  deriveRows (r128.omitted v hc h sound128 rfl)
def r131 : Round := ⟨⟨118,29,80,0,30,25,14,30,22⟩,false,150,83,11,6,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2385082,2227332,1919881,2435244⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,11395,-64668,55513350693⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,5,-11,-1198648⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-408,0,5601792⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-5,11,65732270⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r134 : Round := ⟨⟨118,28,80,0,26,24,10,26,20⟩,false,153,83,18,43,67890,3045,199955,2842,180264,33901,2018422,⟨902154,1176666,2245253,2193374,1777142,2365957⟩⟩
theorem sound134 : r134.Sound := confirm (p := r134)
theorem miss134 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795361,0,-274512,-203084,-308187,431984,15923,-58382,55132879457⟩ v ∨
    Row.Holds ⟨83,0,0,24,-4,-1,2,-14,-1199724⟩ v ∨
    Row.Holds ⟨0,0,0,-88,0,0,-570,0,56754368⟩ v ∨
    Row.Holds ⟨-83,0,0,-24,4,0,-2,14,65733346⟩ v :=
  deriveRows (r134.omitted v hc h sound134 rfl)
def r137 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,159,75,9,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1737200,2454871⟩⟩
theorem sound137 : r137.Sound := confirm (p := r137)
theorem miss137 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58464,57386948035⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1198528⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-300,0,4000360⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65732150⟩ v :=
  deriveRows (r137.omitted v hc h sound137 rfl)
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
def r155 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,161,75,6,10,53570,3045,199955,2842,180264,35525,1855770,⟨945994,1234954,2318816,2338394,1758128,2484509⟩⟩
theorem sound155 : r155.Sound := confirm (p := r155)
theorem miss155 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808605,0,-288960,-215315,-323740,454720,19578,-59184,58124433779⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198538⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-203,0,4124736⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732160⟩ v :=
  deriveRows (r155.omitted v hc h sound155 rfl)
def r158 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,157,83,5,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1821912,2474526⟩⟩
theorem sound158 : r158.Sound := confirm (p := r158)
theorem miss158 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60888,58174335652⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1198408⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-186,0,1942992⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65732030⟩ v :=
  deriveRows (r158.omitted v hc h sound158 rfl)
def r161 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,157,83,7,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1858038,2474526⟩⟩
theorem sound161 : r161.Sound := confirm (p := r161)
theorem miss161 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-61743,58172431018⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1198462⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-248,0,2590656⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65732084⟩ v :=
  deriveRows (r161.omitted v hc h sound161 rfl)
def r164 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,157,83,12,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1750726,2474526⟩⟩
theorem sound164 : r164.Sound := confirm (p := r164)
theorem miss164 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60244,58167669433⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1198597⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-403,0,4209816⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65732219⟩ v :=
  deriveRows (r164.omitted v hc h sound164 rfl)
def r167 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,157,83,7,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1786133,2474526⟩⟩
theorem sound167 : r167.Sound := confirm (p := r167)
theorem miss167 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60380,58172431018⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1198462⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-248,0,2590656⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65732084⟩ v :=
  deriveRows (r167.omitted v hc h sound167 rfl)
def r170 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,158,83,3,1,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2465272,2339364,2017409,2489642⟩⟩
theorem sound170 : r170.Sound := confirm (p := r170)
theorem miss170 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,16000,-68292,58558779967⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1198254⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-132,0,417240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65731876⟩ v :=
  deriveRows (r170.omitted v hc h sound170 rfl)
def r173 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,162,76,3,2,53472,3016,196533,2814,177072,35538,1899324,⟨951474,1242240,2330897,2350800,1876988,2602783⟩⟩
theorem sound173 : r173.Sound := confirm (p := r173)
theorem miss173 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨801564,0,-290766,-220110,-323059,453054,19903,-59258,58730847416⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1067192⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-116,0,641640⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65731885⟩ v :=
  deriveRows (r173.omitted v hc h sound173 rfl)
def r176 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,152,83,14,14,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2273331,2255340,1944263,2398946⟩⟩
theorem sound176 : r176.Sound := confirm (p := r176)
theorem miss176 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-208544,-314811,442279,16250,-65574,56263748989⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1198866⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-450,0,14187375⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65732488⟩ v :=
  deriveRows (r176.omitted v hc h sound176 rfl)
def r179 : Round := ⟨⟨117,28,80,0,25,25,11,25,23⟩,false,159,76,1,0,58815,3016,196533,2814,177072,34932,1865514,⟨935034,1220382,2290547,2309550,1879781,2556538⟩⟩
theorem sound179 : r179.Sound := confirm (p := r179)
theorem miss179 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789318,0,-285348,-215868,-316852,444612,19003,-59279,57623822951⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-14,-1067092⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-58,0,117626⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,14,65731785⟩ v :=
  deriveRows (r179.omitted v hc h sound179 rfl)
def r182 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,166,94,2,1,37625,3135,206570,2929,186441,37125,2641125,⟨1176680,1294595,2246320,2451396,2208665,2464621⟩⟩
theorem sound182 : r182.Sound := confirm (p := r182)
theorem miss182 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨848625,0,-117915,105449,-13225,149160,-17674,-17144,15823551190⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101259⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-96,0,225738⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634881⟩ v :=
  deriveRows (r182.omitted v hc h sound182 rfl)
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
def r191 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,157,94,7,3,53974,3135,206570,2929,186441,35271,2504370,⟨1117406,1227851,2132839,2325360,2021061,1826078⟩⟩
theorem sound191 : r191.Sound := confirm (p := r191)
theorem miss191 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811104,0,-110445,101705,-29783,139485,-19105,-13140,14645275681⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101485⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-256,0,1727104⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635107⟩ v :=
  deriveRows (r191.omitted v hc h sound191 rfl)
def r194 : Round := ⟨⟨118,29,107,9,30,25,8,30,25⟩,false,150,94,9,8,66690,3135,206570,2929,186441,33829,2398005,⟨1071304,1175939,2113254,2227332,1970093,1939259⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781921,0,-104635,98793,-16388,131960,-21238,-13393,13727787228⟩ v ∨
    Row.Holds ⟨94,0,0,34,-9,-10,-4,-8,-1101709⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-340,0,6001920⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,9,9,4,8,65635331⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r197 : Round := ⟨⟨118,29,80,0,26,25,11,26,20⟩,false,158,83,4,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2356671,2339364,1905909,2489642⟩⟩
theorem sound197 : r197.Sound := confirm (p := r197)
theorem miss197 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18170,-63223,58556438485⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-14,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-150,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,14,65731942⟩ v :=
  deriveRows (r197.omitted v hc h sound197 rfl)
def r200 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,156,94,4,3,55791,3135,206570,2929,186441,35065,2489175,⟨1110820,1220435,2120230,2311356,2008791,1814840⟩⟩
theorem sound200 : r200.Sound := confirm (p := r200)
theorem miss200 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨806935,0,-109615,101289,-29459,138410,-19264,-13020,14518865060⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101383⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-160,0,1115780⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635005⟩ v :=
  deriveRows (r200.omitted v hc h sound200 rfl)
def r203 : Round := ⟨⟨118,29,80,0,31,25,14,31,22⟩,false,150,83,10,6,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2420753,2227332,1919881,2435244⟩⟩
theorem sound203 : r203.Sound := confirm (p := r203)
theorem miss203 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,9553,-64668,55513824299⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,6,-11,-1198634⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-385,0,5134976⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-6,11,65732256⟩ v :=
  deriveRows (r203.omitted v hc h sound203 rfl)
def r206 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1979938,2489642⟩⟩
theorem sound206 : r206.Sound := confirm (p := r206)
theorem miss206 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-66298,58557148025⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1198300⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-155,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65731922⟩ v :=
  deriveRows (r206.omitted v hc h sound206 rfl)
def r209 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound209 : r209.Sound := confirm (p := r209)
theorem miss209 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17109077330⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101637⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-320,0,1361990⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635259⟩ v :=
  deriveRows (r209.omitted v hc h sound209 rfl)
def r212 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,5,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound212 : r212.Sound := confirm (p := r212)
theorem miss212 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17111506800⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101575⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-288,0,1050678⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635197⟩ v :=
  deriveRows (r212.omitted v hc h sound212 rfl)
def r215 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,10,13,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound215 : r215.Sound := confirm (p := r215)
theorem miss215 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17359881898⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101867⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-352,0,2436742⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635489⟩ v :=
  deriveRows (r215.omitted v hc h sound215 rfl)
def r218 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,160,75,14,6,55360,3045,199955,2842,180264,35322,1844688,⟨940514,1227668,2305358,2324636,1747664,2469690⟩⟩
theorem sound218 : r218.Sound := confirm (p := r218)
theorem miss218 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804462,0,-287154,-213918,-321664,451878,19278,-58824,57751983112⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198638⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-435,0,5812590⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732260⟩ v :=
  deriveRows (r218.omitted v hc h sound218 rfl)
def r221 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,160,75,18,6,55360,3045,199955,2842,180264,35322,1844688,⟨940514,1227668,2305358,2324636,1747664,2469690⟩⟩
theorem sound221 : r221.Sound := confirm (p := r221)
theorem miss221 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804462,0,-287154,-213918,-321664,451878,19278,-58824,57748450912⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198738⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-551,0,7362614⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732360⟩ v :=
  deriveRows (r221.omitted v hc h sound221 rfl)
def r224 : Round := ⟨⟨118,29,80,0,26,25,12,26,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2356671,2339364,1942816,2489642⟩⟩
theorem sound224 : r224.Sound := confirm (p := r224)
theorem miss224 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18170,-64653,58557360887⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-13,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-150,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,13,65731916⟩ v :=
  deriveRows (r224.omitted v hc h sound224 rfl)
def r227 : Round := ⟨⟨118,28,107,9,29,25,7,29,13⟩,false,155,94,1,8,64310,3045,199955,2842,180264,34307,2412535,⟨1088263,1191238,2102820,2255846,1958230,1578970⟩⟩
theorem sound227 : r227.Sound := confirm (p := r227)
theorem miss227 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨812323,0,-102975,101830,-43571,128905,-18509,-11147,13328181984⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-9,-1101429⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-66,0,1157544⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,9,65635051⟩ v :=
  deriveRows (r227.omitted v hc h sound227 rfl)
def r230 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,10,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound230 : r230.Sound := confirm (p := r230)
theorem miss230 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17104688610⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101749⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-320,0,2140270⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635371⟩ v :=
  deriveRows (r230.omitted v hc h sound230 rfl)
def r233 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,10,9,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound233 : r233.Sound := confirm (p := r233)
theorem miss233 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17104453500⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101755⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-352,0,2140270⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635377⟩ v :=
  deriveRows (r233.omitted v hc h sound233 rfl)
def r236 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,15,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound236 : r236.Sound := confirm (p := r236)
theorem miss236 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17356318168⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101957⟩ v ∨
    Row.Holds ⟨0,0,0,-32,0,0,-384,0,3038016⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635579⟩ v :=
  deriveRows (r236.omitted v hc h sound236 rfl)
def r239 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,13,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound239 : r239.Sound := confirm (p := r239)
theorem miss239 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17357189302⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101935⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-416,0,2879786⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635557⟩ v :=
  deriveRows (r239.omitted v hc h sound239 rfl)
def r242 : Round := ⟨⟨105,25,71,0,26,21,11,26,15⟩,false,164,87,6,42,90577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1972481,1829204,1562742,1900582⟩⟩
theorem sound242 : r242.Sound := confirm (p := r242)
theorem miss242 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16393,-52878,46509113729⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,5,-10,-1100640⟩ v ∨
    Row.Holds ⟨0,0,0,-86,0,0,-210,0,27263075⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-5,10,67338185⟩ v :=
  deriveRows (r242.omitted v hc h sound242 rfl)
def r245 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,8,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound245 : r245.Sound := confirm (p := r245)
theorem miss245 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17106882970⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101693⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-320,0,1751130⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635315⟩ v :=
  deriveRows (r245.omitted v hc h sound245 rfl)
def r248 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,121,127,2,1,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2133696,2140257,1837342,2365636⟩⟩
theorem sound248 : r248.Sound := confirm (p := r248)
theorem miss248 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,6561,-56701,52593633648⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-998316⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-93,0,580782⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64483370⟩ v :=
  deriveRows (r248.omitted v hc h sound248 rfl)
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
