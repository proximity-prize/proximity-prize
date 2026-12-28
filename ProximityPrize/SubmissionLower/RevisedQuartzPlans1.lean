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

def r1 : Round := ⟨⟨75,18,49,0,26,18,7,26,18⟩,false,211,64,53,143,130756,1273,53181,1143,45192,28573,1421320,⟨459475,605005,1431597,1223288,942561,1385399⟩⟩
theorem sound1 : r1.Sound := confirm (p := r1)
theorem miss1 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨407352,0,-145530,-103969,-162111,240030,20275,-33576,28089606452⟩ v ∨
    Row.Holds ⟨64,0,0,18,0,-1,8,-11,-1096124⟩ v ∨
    Row.Holds ⟨0,0,0,-288,0,0,-1620,0,1016743104⟩ v ∨
    Row.Holds ⟨-64,0,0,-18,0,0,-8,11,71265799⟩ v :=
  deriveRows (r1.omitted v hc h sound1 rfl)
def r4 : Round := ⟨⟨75,18,80,10,33,21,6,33,33⟩,false,227,65,55,114,112513,1273,53181,1143,45192,30653,1558797,⟨685180,670020,1507297,1439327,1273292,1366634⟩⟩
theorem sound4 : r4.Sound := confirm (p := r4)
theorem miss4 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨433648,0,15160,180936,133999,-48212,-6664,12770,-11321209534⟩ v ∨
    Row.Holds ⟨65,0,0,31,2,-11,2,-5,-810502⟩ v ∨
    Row.Holds ⟨0,0,0,-230,0,0,-2072,0,724570840⟩ v ∨
    Row.Holds ⟨-65,0,0,-31,-2,10,-2,5,70980177⟩ v :=
  deriveRows (r4.omitted v hc h sound4 rfl)
def r7 : Round := ⟨⟨102,24,94,8,26,18,10,26,26⟩,false,184,36,15,18,71396,2275,129025,2100,114400,34300,744624,⟨964924,1056368,1869252,1860978,1879660,1869024⟩⟩
theorem sound7 : r7.Sound := confirm (p := r7)
theorem miss7 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨490176,0,-91444,87190,-8046,109900,-8274,-18682,11978504344⟩ v ∨
    Row.Holds ⟨36,0,0,26,0,-9,0,0,-799190⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-480,0,21703776⟩ v ∨
    Row.Holds ⟨-36,0,0,-26,0,8,0,0,67429948⟩ v :=
  deriveRows (r7.omitted v hc h sound7 rfl)
def r10 : Round := ⟨⟨126,29,89,0,25,21,11,25,25⟩,false,140,75,25,34,72823,3375,235970,3161,213933,33121,1666764,⟨1005444,1299707,2345637,2223537,1949166,2679967⟩⟩
theorem sound10 : r10.Sound := confirm (p := r10)
theorem miss10 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨817311,0,-294263,-228289,-323946,439379,10384,-56839,60063818659⟩ v ∨
    Row.Holds ⟨75,0,0,21,4,-1,4,-10,-643004⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-754,0,66267110⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-4,0,-4,10,64128058⟩ v :=
  deriveRows (r10.omitted v hc h sound10 rfl)
def r13 : Round := ⟨⟨125,30,90,0,19,20,9,19,39⟩,false,143,18,11,11,62193,3441,239630,3225,217370,34113,310743,⟨1059440,1372550,2262031,2304256,1985120,3291506⟩⟩
theorem sound13 : r13.Sound := confirm (p := r13)
theorem miss13 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨303291,0,-313110,-249446,-339103,457950,8112,-56107,64207795306⟩ v ∨
    Row.Holds ⟨18,0,0,20,19,-1,-1,-11,-332743⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-276,0,8955504⟩ v ∨
    Row.Holds ⟨-18,0,0,-20,-19,0,1,11,63948868⟩ v :=
  deriveRows (r13.omitted v hc h sound13 rfl)
def r16 : Round := ⟨⟨125,29,90,0,17,10,10,17,30⟩,false,147,18,13,12,61175,3345,232190,3132,210395,34443,309540,⟨1071185,1384501,2213749,1993500,2035067,3008983⟩⟩
theorem sound16 : r16.Sound := confirm (p := r16)
theorem miss16 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨310434,0,-313316,-264569,-326623,457272,20852,-41567,64274855116⟩ v ∨
    Row.Holds ⟨18,0,0,10,20,-1,7,0,-332699⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-294,0,11133486⟩ v ∨
    Row.Holds ⟨-18,0,0,-10,-20,0,-7,0,63948824⟩ v :=
  deriveRows (r16.omitted v hc h sound16 rfl)
def r19 : Round := ⟨⟨113,26,80,0,23,23,9,23,22⟩,false,145,75,11,25,102530,2727,170982,2535,153270,30375,1588086,⟨831681,1076913,1955550,1969284,1587891,2206690⟩⟩
theorem sound19 : r19.Sound := confirm (p := r19)
theorem miss19 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨690039,0,-245232,-193746,-267781,365040,13734,-43857,50025049586⟩ v ∨
    Row.Holds ⟨75,0,0,23,-1,-1,0,-14,-543611⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-324,0,31988736⟩ v ∨
    Row.Holds ⟨-75,0,0,-23,1,0,0,14,65732588⟩ v :=
  deriveRows (r19.omitted v hc h sound19 rfl)
def r22 : Round := ⟨⟨125,30,86,0,23,26,11,23,25⟩,false,146,75,91,80,56476,3441,239630,3225,217370,34761,1780500,⟨1001981,1304306,2318412,2437423,1977288,2737109⟩⟩
theorem sound22 : r22.Sound := confirm (p := r22)
theorem miss22 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨826575,0,-302325,-229331,-334447,467625,14728,-61280,61068045478⟩ v ∨
    Row.Holds ⟨75,0,0,26,-1,-1,-3,-15,-1049723⟩ v ∨
    Row.Holds ⟨0,0,0,-162,0,0,-2484,0,420844248⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,1,0,3,15,64665848⟩ v :=
  deriveRows (r22.omitted v hc h sound22 rfl)
def r25 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,150,83,12,8,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2279912,2227332,1919881,2435244⟩⟩
theorem sound25 : r25.Sound := confirm (p := r25)
theorem miss25 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,15078,-64668,55512335823⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1198678⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-403,0,7802496⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65732300⟩ v :=
  deriveRows (r25.omitted v hc h sound25 rfl)
def r28 : Round := ⟨⟨118,28,80,0,26,25,13,26,20⟩,false,160,83,3,4,55360,3045,199955,2842,180264,35322,2106720,⟨940514,1227668,2340740,2324636,1964905,2469690⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825006,0,-287154,-213918,-321664,451878,19218,-64133,57763215508⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-120,0,1107160⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65731942⟩ v :=
  deriveRows (r28.omitted v hc h sound28 rfl)
def r31 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,5,1,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16859866800⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101361⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-192,0,277080⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634983⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r34 : Round := ⟨⟨118,28,80,0,25,25,14,25,20⟩,false,161,83,3,4,53570,3045,199955,2842,180264,35525,2119334,⟨945994,1234954,2318816,2338394,2014072,2484509⟩⟩
theorem sound34 : r34.Sound := confirm (p := r34)
theorem miss34 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨829241,0,-288960,-215315,-323740,454720,19578,-66453,58132426904⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,0,-11,-1198313⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1071360⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,0,11,65731935⟩ v :=
  deriveRows (r34.omitted v hc h sound34 rfl)
def r37 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,6,3,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16856377230⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101451⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,646520⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635073⟩ v :=
  deriveRows (r37.omitted v hc h sound37 rfl)
def r40 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,6,4,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound40 : r40.Sound := confirm (p := r40)
theorem miss40 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16855291586⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101479⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-224,0,808150⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635101⟩ v :=
  deriveRows (r40.omitted v hc h sound40 rfl)
def r43 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,162,83,2,0,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2304187,2433004,1877397,2550106⟩⟩
theorem sound43 : r43.Sound := confirm (p := r43)
theorem miss43 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,19914,-61510,60077153555⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-81,0,134667⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731812⟩ v :=
  deriveRows (r43.omitted v hc h sound43 rfl)
def r46 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,162,83,2,1,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2304187,2433004,1877397,2550106⟩⟩
theorem sound46 : r46.Sound := confirm (p := r46)
theorem miss46 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,19914,-61510,60076318632⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198213⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-81,0,269334⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731835⟩ v :=
  deriveRows (r46.omitted v hc h sound46 rfl)
def r49 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,2,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound49 : r49.Sound := confirm (p := r49)
theorem miss49 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17116130630⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101457⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-256,0,466968⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635079⟩ v :=
  deriveRows (r49.omitted v hc h sound49 rfl)
def r52 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,5,1,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound52 : r52.Sound := confirm (p := r52)
theorem miss52 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17119892390⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101361⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-192,0,233484⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634983⟩ v :=
  deriveRows (r52.omitted v hc h sound52 rfl)
def r55 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,6,1,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound55 : r55.Sound := confirm (p := r55)
theorem miss55 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17118560100⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101395⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-224,0,272398⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635017⟩ v :=
  deriveRows (r55.omitted v hc h sound55 rfl)
def r58 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,160,83,3,2,48524,3135,206570,2929,186441,35889,2162040,⟨954995,1250099,2277519,2404574,1855203,2519874⟩⟩
theorem sound58 : r58.Sound := confirm (p := r58)
theorem miss58 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨816747,0,-295104,-221361,-330634,465711,19388,-60742,59316518017⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198262⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-108,0,582264⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731884⟩ v :=
  deriveRows (r58.omitted v hc h sound58 rfl)
def r61 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,158,83,3,1,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2539361,2339364,2017409,2489642⟩⟩
theorem sound61 : r61.Sound := confirm (p := r61)
theorem miss61 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,12865,-68292,58558496151⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1198262⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-140,0,417240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65731884⟩ v :=
  deriveRows (r61.omitted v hc h sound61 rfl)
def r64 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,160,83,2,0,48524,3135,206570,2929,186441,35889,2162040,⟨954995,1250099,2348469,2404574,1855203,2519874⟩⟩
theorem sound64 : r64.Sound := confirm (p := r64)
theorem miss64 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨816747,0,-295104,-221361,-330634,465711,20216,-60742,59319102025⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-87,0,145566⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731812⟩ v :=
  deriveRows (r64.omitted v hc h sound64 rfl)
def r67 : Round := ⟨⟨118,29,80,0,24,26,9,24,20⟩,false,160,83,2,0,48524,3135,206570,2929,186441,35889,2162040,⟨954995,1250099,2312880,2404574,1855203,2519874⟩⟩
theorem sound67 : r67.Sound := confirm (p := r67)
theorem miss67 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨816747,0,-295104,-221361,-330634,465711,19916,-60742,59319102025⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-17,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-84,0,145566⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,17,65731812⟩ v :=
  deriveRows (r67.omitted v hc h sound67 rfl)
def r70 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,158,83,2,1,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1833009,2489642⟩⟩
theorem sound70 : r70.Sound := confirm (p := r70)
theorem miss70 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59974,58560163570⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198215⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-87,0,312930⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731837⟩ v :=
  deriveRows (r70.omitted v hc h sound70 rfl)
def r73 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,158,75,2,1,52157,3135,206570,2929,186441,35477,1871532,⟨943875,1235267,2392520,2376144,1833009,2629387⟩⟩
theorem sound73 : r73.Sound := confirm (p := r73)
theorem miss73 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789243,0,-291392,-218475,-324197,459853,19101,-59974,58560021662⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1198219⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-93,0,312930⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65731841⟩ v :=
  deriveRows (r73.omitted v hc h sound73 rfl)
def r76 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,158,83,3,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1833009,2489642⟩⟩
theorem sound76 : r76.Sound := confirm (p := r76)
theorem miss76 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59974,58557467318⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198291⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,834480⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731913⟩ v :=
  deriveRows (r76.omitted v hc h sound76 rfl)
def r79 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,157,83,4,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1894379,2474526⟩⟩
theorem sound79 : r79.Sound := confirm (p := r79)
theorem miss79 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-62813,58175287969⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198381⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-155,0,1619160⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65732003⟩ v :=
  deriveRows (r79.omitted v hc h sound79 rfl)
def r82 : Round := ⟨⟨118,29,80,0,26,26,10,26,24⟩,false,157,75,2,2,53974,3135,206570,2929,186441,35271,1860156,⟨938315,1227851,2342781,2361929,1858038,2613447⟩⟩
theorem sound82 : r82.Sound := confirm (p := r82)
theorem miss82 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨785169,0,-289536,-217032,-322060,456924,19148,-60445,58180190638⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-16,-1198242⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-90,0,485748⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,16,65731864⟩ v :=
  deriveRows (r82.omitted v hc h sound82 rfl)
def r85 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,157,83,5,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1858038,2474526⟩⟩
theorem sound85 : r85.Sound := confirm (p := r85)
theorem miss85 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-61743,58174335652⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1198408⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-186,0,1942992⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65732030⟩ v :=
  deriveRows (r85.omitted v hc h sound85 rfl)
def r88 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,158,83,3,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1797016,2489642⟩⟩
theorem sound88 : r88.Sound := confirm (p := r88)
theorem miss88 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59458,58556580393⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1198316⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65731938⟩ v :=
  deriveRows (r88.omitted v hc h sound88 rfl)
def r91 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,156,83,3,5,55791,3135,206570,2929,186441,35065,2110280,⟨932755,1220435,2364368,2311356,1882849,2459410⟩⟩
theorem sound91 : r91.Sound := confirm (p := r91)
theorem miss91 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800115,0,-287680,-214296,-323379,453995,17118,-62403,57797248305⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198354⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-124,0,1338936⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65731976⟩ v :=
  deriveRows (r91.omitted v hc h sound91 rfl)
def r94 : Round := ⟨⟨118,29,80,0,25,26,10,25,20⟩,false,158,83,3,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1869351,2489642⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-60839,58557467318⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-16,-1198291⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,834480⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,16,65731913⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r97 : Round := ⟨⟨118,29,80,0,25,26,11,25,24⟩,false,157,75,2,2,53974,3135,206570,2929,186441,35271,1860156,⟨938315,1227851,2307357,2361929,1894379,2613447⟩⟩
theorem sound97 : r97.Sound := confirm (p := r97)
theorem miss97 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨785169,0,-289536,-217032,-322060,456924,19301,-61515,58180261180⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-15,-1198240⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-87,0,485748⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,15,65731862⟩ v :=
  deriveRows (r97.omitted v hc h sound97 rfl)
def r100 : Round := ⟨⟨118,29,80,0,25,26,12,25,24⟩,false,158,75,2,0,52157,3135,206570,2929,186441,35477,1871532,⟨943875,1235267,2321061,2376144,1942816,2629387⟩⟩
theorem sound100 : r100.Sound := confirm (p := r100)
theorem miss100 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789243,0,-291392,-218475,-324197,459853,19606,-63350,58561050495⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-87,0,156465⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65731812⟩ v :=
  deriveRows (r100.omitted v hc h sound100 rfl)
def r103 : Round := ⟨⟨118,29,80,0,25,26,13,25,20⟩,false,158,83,3,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1979938,2489642⟩⟩
theorem sound103 : r103.Sound := confirm (p := r103)
theorem miss103 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-64995,58556580393⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-13,-1198316⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,13,65731938⟩ v :=
  deriveRows (r103.omitted v hc h sound103 rfl)
def r106 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,158,65,2,3,52157,3135,206570,2929,186441,35477,1557577,⟨943875,1235267,2321061,2413148,1869351,2664380⟩⟩
theorem sound106 : r106.Sound := confirm (p := r106)
theorem miss106 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨748428,0,-291392,-220002,-322186,459853,21133,-59312,58558318766⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1198267⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-87,0,625860⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65731889⟩ v :=
  deriveRows (r106.omitted v hc h sound106 rfl)
def r109 : Round := ⟨⟨118,29,80,0,25,26,13,25,20⟩,false,158,83,2,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1979938,2489642⟩⟩
theorem sound109 : r109.Sound := confirm (p := r109)
theorem miss109 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-64995,58557502795⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-13,-1198290⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-87,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,13,65731912⟩ v :=
  deriveRows (r109.omitted v hc h sound109 rfl)
def r112 : Round := ⟨⟨118,29,80,0,25,27,11,25,25⟩,false,158,65,2,1,52157,3135,206570,2929,186441,35477,1557577,⟨943875,1235267,2321061,2413148,1905909,2664380⟩⟩
theorem sound112 : r112.Sound := confirm (p := r112)
theorem miss112 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨748428,0,-291392,-220002,-322186,459853,21133,-60393,58560092616⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-16,-1198217⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-87,0,312930⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,16,65731839⟩ v :=
  deriveRows (r112.omitted v hc h sound112 rfl)
def r115 : Round := ⟨⟨118,28,80,0,24,26,15,24,14⟩,false,154,83,15,20,66100,3045,199955,2842,180264,34104,2031036,⟨907634,1183952,2190557,2277470,1966629,2179981⟩⟩
theorem sound115 : r115.Sound := confirm (p := r115)
theorem miss115 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799596,0,-276318,-206814,-311759,434826,18705,-64303,55525975630⟩ v ∨
    Row.Holds ⟨83,0,0,26,-12,-1,-2,-11,-1199008⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-448,0,22208928⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,12,0,2,11,65732630⟩ v :=
  deriveRows (r115.omitted v hc h sound115 rfl)
def r118 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,152,83,12,10,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2486870,2255340,1944263,2466300⟩⟩
theorem sound118 : r118.Sound := confirm (p := r118)
theorem miss118 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-208544,-313683,442279,8157,-65574,56264570773⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1198842⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-468,0,9016865⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65732464⟩ v :=
  deriveRows (r118.omitted v hc h sound118 rfl)
def r121 : Round := ⟨⟨117,28,80,0,25,25,10,25,23⟩,false,160,76,2,2,57034,3016,196533,2814,177072,35134,1876784,⟨940514,1227668,2303997,2323300,1854800,2571953⟩⟩
theorem sound121 : r121.Sound := confirm (p := r121)
theorem miss121 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨793400,0,-287154,-217282,-318921,447426,19303,-58510,57991380656⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,0,-15,-1067167⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-87,0,513288⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,0,15,65731860⟩ v :=
  deriveRows (r121.omitted v hc h sound121 rfl)
def r124 : Round := ⟨⟨118,29,80,0,26,25,14,26,20⟩,false,157,83,4,2,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2342781,2325360,2005218,2474526⟩⟩
theorem sound124 : r124.Sound := confirm (p := r124)
theorem miss124 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17850,-67839,58178356546⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-150,0,809580⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65731916⟩ v :=
  deriveRows (r124.omitted v hc h sound124 rfl)
def r127 : Round := ⟨⟨118,29,80,0,24,26,10,24,20⟩,false,151,75,8,4,64874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2191209,2276639,1790160,2383830⟩⟩
theorem sound127 : r127.Sound := confirm (p := r127)
theorem miss127 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,17360,-58081,55899293320⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-2,-16,-1198442⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-252,0,2919240⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,2,16,65732064⟩ v :=
  deriveRows (r127.omitted v hc h sound127 rfl)
def r130 : Round := ⟨⟨118,29,80,0,27,25,13,27,20⟩,false,158,83,2,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1979938,2489642⟩⟩
theorem sound130 : r130.Sound := confirm (p := r130)
theorem miss130 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-66298,58559063783⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-12,-1198246⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-93,0,469395⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,12,65731868⟩ v :=
  deriveRows (r130.omitted v hc h sound130 rfl)
def r133 : Round := ⟨⟨118,29,80,0,31,25,14,31,22⟩,false,152,83,14,9,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2450405,2255340,1944263,2466300⟩⟩
theorem sound133 : r133.Sound := confirm (p := r133)
theorem miss133 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-208544,-313683,442279,10381,-65574,56264262604⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,6,-11,-1198851⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-525,0,9458250⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-6,11,65732473⟩ v :=
  deriveRows (r133.omitted v hc h sound133 rfl)
def r136 : Round := ⟨⟨118,28,80,0,25,25,8,25,20⟩,false,161,75,4,10,53570,3045,199955,2842,180264,35525,1855770,⟨945994,1234954,2318816,2338394,1793680,2484509⟩⟩
theorem sound136 : r136.Sound := confirm (p := r136)
theorem miss136 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808605,0,-288960,-215315,-323740,454720,19578,-59211,58126210029⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-17,-1198488⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-145,0,2946240⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,17,65732110⟩ v :=
  deriveRows (r136.omitted v hc h sound136 rfl)
def r139 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,157,83,15,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1750726,2474526⟩⟩
theorem sound139 : r139.Sound := confirm (p := r139)
theorem miss139 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60244,58164812482⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1198678⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-496,0,5181312⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65732300⟩ v :=
  deriveRows (r139.omitted v hc h sound139 rfl)
def r142 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,157,83,6,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1858038,2474526⟩⟩
theorem sound142 : r142.Sound := confirm (p := r142)
theorem miss142 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-61743,58173383335⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1198435⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-217,0,2266824⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65732057⟩ v :=
  deriveRows (r142.omitted v hc h sound142 rfl)
def r145 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,157,83,10,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1786133,2474526⟩⟩
theorem sound145 : r145.Sound := confirm (p := r145)
theorem miss145 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60380,58169574067⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1198543⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-341,0,3562152⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65732165⟩ v :=
  deriveRows (r145.omitted v hc h sound145 rfl)
def r148 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,158,83,4,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1833009,2489642⟩⟩
theorem sound148 : r148.Sound := confirm (p := r148)
theorem miss148 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59974,58555657991⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198342⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-145,0,1303875⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731964⟩ v :=
  deriveRows (r148.omitted v hc h sound148 rfl)
def r151 : Round := ⟨⟨105,25,71,0,25,21,6,25,15⟩,false,170,87,1,32,81012,2431,142090,2250,126475,33020,2191410,⟨780845,1021670,2006507,1893092,1448760,1967788⟩⟩
theorem sound151 : r151.Sound := confirm (p := r151)
theorem miss151 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨681330,0,-240825,-178002,-272816,380250,18665,-50968,48259530305⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-15,-1100217⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-58,0,5346660⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,15,67337762⟩ v :=
  deriveRows (r151.omitted v hc h sound151 rfl)
def r154 : Round := ⟨⟨105,25,71,0,25,21,8,25,15⟩,false,166,87,2,9,87388,2431,142090,2250,126475,32296,2141898,⟨763521,998646,1962139,1850500,1480900,1922984⟩⟩
theorem sound154 : r154.Sound := confirm (p := r154)
theorem miss154 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨667854,0,-235125,-173638,-266260,371250,17545,-50248,47119354109⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-13,-1099667⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-87,0,2621580⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,13,67337212⟩ v :=
  deriveRows (r154.omitted v hc h sound154 rfl)
def r157 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,157,83,6,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1786133,2474526⟩⟩
theorem sound157 : r157.Sound := confirm (p := r157)
theorem miss157 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60380,58173383335⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1198435⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-217,0,2266824⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65732057⟩ v :=
  deriveRows (r157.omitted v hc h sound157 rfl)
def r160 : Round := ⟨⟨118,28,80,0,28,25,12,28,20⟩,false,161,83,3,3,53570,3045,199955,2842,180264,35525,2119334,⟨945994,1234954,2426547,2338394,1939412,2484509⟩⟩
theorem sound160 : r160.Sound := confirm (p := r160)
theorem miss160 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨829241,0,-288960,-215315,-323740,454720,18422,-62843,58132675579⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1198306⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-128,0,857088⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65731928⟩ v :=
  deriveRows (r160.omitted v hc h sound160 rfl)
def r163 : Round := ⟨⟨118,29,80,0,27,25,8,27,20⟩,false,157,83,8,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1786133,2474526⟩⟩
theorem sound163 : r163.Sound := confirm (p := r163)
theorem miss163 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60380,58171478701⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-17,-1198489⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-279,0,2914488⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,17,65732111⟩ v :=
  deriveRows (r163.omitted v hc h sound163 rfl)
def r166 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,159,75,11,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1737200,2454871⟩⟩
theorem sound166 : r166.Sound := confirm (p := r166)
theorem miss166 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58464,57385121847⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1198580⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-360,0,4800432⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65732202⟩ v :=
  deriveRows (r166.omitted v hc h sound166 rfl)
def r169 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,159,75,7,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1737200,2454871⟩⟩
theorem sound169 : r169.Sound := confirm (p := r169)
theorem miss169 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58464,57388774223⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1198476⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-240,0,3200288⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65732098⟩ v :=
  deriveRows (r169.omitted v hc h sound169 rfl)
def r172 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,155,65,3,3,57607,3135,206570,2929,186441,34859,1529044,⟨927195,1213019,2279949,2369867,1907569,2615942⟩⟩
theorem sound172 : r172.Sound := confirm (p := r172)
theorem miss172 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨736791,0,-285824,-215655,-315793,451066,20200,-60587,57420347864⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,921680⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65731916⟩ v :=
  deriveRows (r172.omitted v hc h sound172 rfl)
def r175 : Round := ⟨⟨117,28,80,0,21,24,14,21,23⟩,false,154,68,14,19,67720,3016,196533,2814,177072,33922,1566516,⟨907634,1183952,2089368,2205798,1930054,2479463⟩⟩
theorem sound175 : r175.Sound := confirm (p := r175)
theorem miss175 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨740180,0,-276318,-207718,-307587,430542,14664,-63476,55748774556⟩ v ∨
    Row.Holds ⟨68,0,0,24,-1,-1,-3,-10,-1067802⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-375,0,20315400⟩ v ∨
    Row.Holds ⟨-68,0,0,-24,1,0,3,10,65732495⟩ v :=
  deriveRows (r175.omitted v hc h sound175 rfl)
def r178 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,154,94,13,16,66100,3045,199955,2842,180264,34104,2397710,⟨1081766,1183952,2090262,2242088,1981454,1569106⟩⟩
theorem sound178 : r178.Sound := confirm (p := r178)
theorem miss178 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808066,0,-102186,101400,-43202,127890,-18694,-12198,13184324278⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1102069⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-462,0,15731324⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65635691⟩ v :=
  deriveRows (r178.omitted v hc h sound178 rfl)
def r181 : Round := ⟨⟨118,29,80,0,27,25,14,27,22⟩,false,150,83,10,10,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2279912,2227332,1919881,2435244⟩⟩
theorem sound181 : r181.Sound := confirm (p := r181)
theorem miss181 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,15078,-64668,55512335823⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,2,-11,-1198678⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-341,0,8069248⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-2,11,65732300⟩ v :=
  deriveRows (r181.omitted v hc h sound181 rfl)
def r184 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,13,13,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound184 : r184.Sound := confirm (p := r184)
theorem miss184 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17355843004⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101969⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-448,0,3101308⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635591⟩ v :=
  deriveRows (r184.omitted v hc h sound184 rfl)
def r187 : Round := ⟨⟨118,28,80,0,25,24,9,25,25⟩,false,154,75,3,11,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2206925,1753436,2548763⟩⟩
theorem sound187 : r187.Sound := confirm (p := r187)
theorem miss187 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-204477,-307734,434826,16419,-58071,55543709710⟩ v ∨
    Row.Holds ⟨75,0,0,24,1,-1,1,-15,-1198488⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-116,0,3172704⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,-1,0,-1,15,65732110⟩ v :=
  deriveRows (r187.omitted v hc h sound187 rfl)
def r190 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,157,94,6,3,53974,3135,206570,2929,186441,35271,2504370,⟨1117406,1227851,2132839,2325360,2021061,1826078⟩⟩
theorem sound190 : r190.Sound := confirm (p := r190)
theorem miss190 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811104,0,-110445,101705,-29783,139485,-19105,-13140,14646474895⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101451⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,1511216⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635073⟩ v :=
  deriveRows (r190.omitted v hc h sound190 rfl)
def r193 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,16,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17355209452⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101985⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-384,0,3227892⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635607⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
def r196 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,158,83,4,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1905909,2489642⟩⟩
theorem sound196 : r196.Sound := confirm (p := r196)
theorem miss196 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-63223,58556190146⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198327⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-155,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65731949⟩ v :=
  deriveRows (r196.omitted v hc h sound196 rfl)
def r199 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,154,94,3,3,59424,3135,206570,2929,186441,34653,2458785,⟨1097648,1205603,2095012,2283348,1984251,1792364⟩⟩
theorem sound199 : r199.Sound := confirm (p := r199)
theorem miss199 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798597,0,-107955,100457,-28811,136260,-19582,-12780,14260026736⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101349⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-128,0,950752⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65634971⟩ v :=
  deriveRows (r199.omitted v hc h sound199 rfl)
def r202 : Round := ⟨⟨118,29,107,9,29,25,8,29,19⟩,false,150,94,11,9,66690,3135,206570,2929,186441,33829,2398005,⟨1071304,1175939,2078785,2227332,1970093,1747412⟩⟩
theorem sound202 : r202.Sound := confirm (p := r202)
theorem miss202 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781921,0,-104635,98793,-27515,131960,-20598,-13393,13724776447⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-5,-8,-1101798⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-396,0,8002560⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,5,8,65635420⟩ v :=
  deriveRows (r202.omitted v hc h sound202 rfl)
def r205 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,12,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound205 : r205.Sound := confirm (p := r205)
theorem miss205 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17359644316⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101873⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-384,0,2468388⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635495⟩ v :=
  deriveRows (r205.omitted v hc h sound205 rfl)
def r208 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound208 : r208.Sound := confirm (p := r208)
theorem miss208 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17110409620⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101603⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-288,0,1225791⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635225⟩ v :=
  deriveRows (r208.omitted v hc h sound208 rfl)
def r211 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,10,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound211 : r211.Sound := confirm (p := r211)
theorem miss211 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17360515450⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101851⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-416,0,2262689⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635473⟩ v :=
  deriveRows (r211.omitted v hc h sound211 rfl)
def r214 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound214 : r214.Sound := confirm (p := r214)
theorem miss214 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17109312440⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101631⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-288,0,1400904⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635253⟩ v :=
  deriveRows (r214.omitted v hc h sound214 rfl)
def r217 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,158,75,4,6,58940,3045,199955,2842,180264,34916,1822524,⟨929554,1213096,2313458,2297120,1761664,2440052⟩⟩
theorem sound217 : r217.Sound := confirm (p := r217)
theorem miss217 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨796176,0,-283542,-211124,-317512,446194,18578,-58116,57022566618⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1198398⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-150,0,2062830⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65732020⟩ v :=
  deriveRows (r217.omitted v hc h sound217 rfl)
def r220 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,8,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound220 : r220.Sound := confirm (p := r220)
theorem miss220 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17108215260⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101659⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-288,0,1576017⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635281⟩ v :=
  deriveRows (r220.omitted v hc h sound220 rfl)
def r223 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,11,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound223 : r223.Sound := confirm (p := r223)
theorem miss223 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17359406734⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101879⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-416,0,2468388⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635501⟩ v :=
  deriveRows (r223.omitted v hc h sound223 rfl)
def r226 : Round := ⟨⟨118,29,80,0,24,26,8,24,20⟩,false,152,83,7,2,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2204728,2290854,1731718,2398946⟩⟩
theorem sound226 : r226.Sound := confirm (p := r226)
theorem miss226 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-209817,-313538,442279,17644,-57202,56280801007⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-18,-1198368⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-224,0,1513320⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,18,65731990⟩ v :=
  deriveRows (r226.omitted v hc h sound226 rfl)
def r229 : Round := ⟨⟨118,28,107,9,28,25,7,28,13⟩,false,155,94,1,8,64310,3045,199955,2842,180264,34307,2412535,⟨1088263,1191238,2068284,2255846,1958230,1578970⟩⟩
theorem sound229 : r229.Sound := confirm (p := r229)
theorem miss229 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨812323,0,-102975,101830,-43571,128905,-18280,-11147,13328456440⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-6,-9,-1101421⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-64,0,1157544⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,6,9,65635043⟩ v :=
  deriveRows (r229.omitted v hc h sound229 rfl)
def r232 : Round := ⟨⟨118,28,107,9,28,25,7,28,13⟩,false,157,94,3,2,60730,3045,199955,2842,180264,34713,2442185,⟨1101257,1205810,2093040,2283362,1982308,1598698⟩⟩
theorem sound232 : r232.Sound := confirm (p := r232)
theorem miss232 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨820837,0,-104553,102690,-44309,130935,-17956,-11363,13575993280⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-6,-9,-1101321⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-128,0,728736⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,6,9,65634943⟩ v :=
  deriveRows (r232.omitted v hc h sound232 rfl)
def r235 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,14,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound235 : r235.Sound := confirm (p := r235)
theorem miss235 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17357426884⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101929⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-384,0,2848140⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635551⟩ v :=
  deriveRows (r235.omitted v hc h sound235 rfl)
def r238 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,11,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound238 : r238.Sound := confirm (p := r238)
theorem miss238 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17103591430⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101777⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-320,0,2334840⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635399⟩ v :=
  deriveRows (r238.omitted v hc h sound238 rfl)
def r241 : Round := ⟨⟨118,29,107,9,25,25,9,25,19⟩,false,151,94,10,2,64874,3135,206570,2929,186441,34035,2413200,⟨1077890,1183355,1956116,2241336,2018075,1758650⟩⟩
theorem sound241 : r241.Sound := confirm (p := r241)
theorem miss241 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨786090,0,-105465,99209,-27839,133035,-21095,-14984,13863037795⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-9,-7,-1101553⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-319,0,2140776⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,9,7,65635175⟩ v :=
  deriveRows (r241.omitted v hc h sound241 rfl)
def r244 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,125746,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound244 : r244.Sound := confirm (p := r244)
theorem miss244 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46018491280⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-1000152⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,167239520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64485206⟩ v :=
  deriveRows (r244.omitted v hc h sound244 rfl)
def r247 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,121,127,1,1,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2133696,2140257,1837342,2365636⟩⟩
theorem sound247 : r247.Sound := confirm (p := r247)
theorem miss247 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,6561,-56701,52594442784⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-998289⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-62,0,387188⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64483343⟩ v :=
  deriveRows (r247.omitted v hc h sound247 rfl)
def r250 : Round := ⟨⟨126,31,87,0,28,27,15,28,25⟩,false,121,127,1,3,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2164961,2140257,1837342,2365636⟩⟩
theorem sound250 : r250.Sound := confirm (p := r250)
theorem miss250 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,5264,-56701,52592704640⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,1,-12,-998347⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-64,0,774376⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,-1,12,64483401⟩ v :=
  deriveRows (r250.omitted v hc h sound250 rfl)
def r253 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,144,10,6,1,66812,3345,232190,3132,210395,33804,150513,⟨1051070,1357948,2014204,2017414,2066045,3219146⟩⟩
theorem sound253 : r253.Sound := confirm (p := r253)
theorem miss253 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨187527,0,-306878,-253818,-322828,447876,3210,-48631,62947051699⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-332345⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-112,0,935340⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63948470⟩ v :=
  deriveRows (r253.omitted v hc h sound253 rfl)
def r256 : Round := ⟨⟨122,29,97,3,15,8,4,27,14⟩,true,153,74,1,17,54761,3255,221030,3045,199955,35175,1783370,⟨1131950,1388267,2448595,2219721,2109117,2281592⟩⟩
theorem sound256 : r256.Sound := confirm (p := r256)
theorem miss256 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨819580,0,-256317,-127954,-272921,357315,17351,-30096,50282229955⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,7,-4,-263555⟩ v ∨
    Row.Holds ⟨0,0,0,-36,0,0,-38,0,1971324⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-7,4,64272893⟩ v :=
  deriveRows (r256.omitted v hc h sound256 rfl)
def r259 : Round := ⟨⟨124,30,104,5,0,15,0,20,22⟩,true,146,11,12,2000000,58042,3410,235755,3195,213740,34585,176916,⟨1160485,1375475,2127635,2613232,2127635,2395012⟩⟩
theorem sound259 : r259.Sound := confirm (p := r259)
theorem miss259 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨203519,0,-214990,-27282,-231385,290350,-33178,-33178,40201145350⟩ v ∨
    Row.Holds ⟨11,0,0,35,-13,-6,-15,-15,-325932⟩ v ∨
    Row.Holds ⟨0,0,0,-4000002,0,0,-52,0,1509040754520⟩ v ∨
    Row.Holds ⟨-11,0,0,-35,13,5,15,15,64073128⟩ v :=
  deriveRows (r259.omitted v hc h sound259 rfl)
def r262 : Round := ⟨⟨122,29,96,3,20,8,2,32,14⟩,true,148,74,16,59,64022,3255,221030,3045,199955,34125,1727445,⟨1077890,1321820,2509060,2120985,1945328,2176729⟩⟩
theorem sound262 : r262.Sound := confirm (p := r262)
theorem miss262 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨797805,0,-243930,-116665,-260494,345240,21425,-29093,47635242595⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,12,-6,-443318⟩ v ∨
    Row.Holds ⟨0,0,0,-120,0,0,-408,0,65300400⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-12,6,64452656⟩ v :=
  deriveRows (r262.omitted v hc h sound262 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
