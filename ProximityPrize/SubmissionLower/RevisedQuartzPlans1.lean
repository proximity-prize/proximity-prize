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
def r28 : Round := ⟨⟨118,28,80,0,26,25,13,26,20⟩,false,160,83,3,4,55360,3045,199955,2842,180264,35322,2106720,⟨940514,1227668,2340740,2324636,1964905,2469690⟩⟩
theorem sound28 : r28.Sound := confirm (p := r28)
theorem miss28 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825006,0,-287154,-213918,-321664,451878,19218,-64133,57763215508⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-120,0,1107160⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65731942⟩ v :=
  deriveRows (r28.omitted v hc h sound28 rfl)
def r37 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,6,3,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound37 : r37.Sound := confirm (p := r37)
theorem miss37 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16856377230⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101451⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,646520⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635073⟩ v :=
  deriveRows (r37.omitted v hc h sound37 rfl)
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
def r73 : Round := ⟨⟨118,29,80,0,27,26,9,27,24⟩,false,158,75,2,1,52157,3135,206570,2929,186441,35477,1871532,⟨943875,1235267,2392520,2376144,1833009,2629387⟩⟩
theorem sound73 : r73.Sound := confirm (p := r73)
theorem miss73 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789243,0,-291392,-218475,-324197,459853,19101,-59974,58560021662⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,1,-17,-1198219⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-93,0,312930⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-1,17,65731841⟩ v :=
  deriveRows (r73.omitted v hc h sound73 rfl)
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
def r94 : Round := ⟨⟨118,29,80,0,25,26,10,25,20⟩,false,158,83,3,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1869351,2489642⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-60839,58557467318⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-16,-1198291⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,834480⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,16,65731913⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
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
def r115 : Round := ⟨⟨118,28,80,0,24,26,15,24,14⟩,false,154,83,15,20,66100,3045,199955,2842,180264,34104,2031036,⟨907634,1183952,2190557,2277470,1966629,2179981⟩⟩
theorem sound115 : r115.Sound := confirm (p := r115)
theorem miss115 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799596,0,-276318,-206814,-311759,434826,18705,-64303,55525975630⟩ v ∨
    Row.Holds ⟨83,0,0,26,-12,-1,-2,-11,-1199008⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-448,0,22208928⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,12,0,2,11,65732630⟩ v :=
  deriveRows (r115.omitted v hc h sound115 rfl)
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
def r166 : Round := ⟨⟨118,28,80,0,26,25,7,26,20⟩,false,159,75,11,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1737200,2454871⟩⟩
theorem sound166 : r166.Sound := confirm (p := r166)
theorem miss166 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58464,57385121847⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-18,-1198580⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-360,0,4800432⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,18,65732202⟩ v :=
  deriveRows (r166.omitted v hc h sound166 rfl)
def r172 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,155,65,3,3,57607,3135,206570,2929,186441,34859,1529044,⟨927195,1213019,2279949,2369867,1907569,2615942⟩⟩
theorem sound172 : r172.Sound := confirm (p := r172)
theorem miss172 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨736791,0,-285824,-215655,-315793,451066,20200,-60587,57420347864⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-116,0,921680⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65731916⟩ v :=
  deriveRows (r172.omitted v hc h sound172 rfl)
def r178 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,154,94,13,16,66100,3045,199955,2842,180264,34104,2397710,⟨1081766,1183952,2090262,2242088,1981454,1569106⟩⟩
theorem sound178 : r178.Sound := confirm (p := r178)
theorem miss178 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808066,0,-102186,101400,-43202,127890,-18694,-12198,13184324278⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1102069⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-462,0,15731324⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65635691⟩ v :=
  deriveRows (r178.omitted v hc h sound178 rfl)
def r187 : Round := ⟨⟨118,28,80,0,25,24,9,25,25⟩,false,154,75,3,11,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2206925,1753436,2548763⟩⟩
theorem sound187 : r187.Sound := confirm (p := r187)
theorem miss187 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-204477,-307734,434826,16419,-58071,55543709710⟩ v ∨
    Row.Holds ⟨75,0,0,24,1,-1,1,-15,-1198488⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-116,0,3172704⟩ v ∨
    Row.Holds ⟨-75,0,0,-24,-1,0,-1,15,65732110⟩ v :=
  deriveRows (r187.omitted v hc h sound187 rfl)
def r193 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,16,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound193 : r193.Sound := confirm (p := r193)
theorem miss193 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17355209452⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101985⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-384,0,3227892⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635607⟩ v :=
  deriveRows (r193.omitted v hc h sound193 rfl)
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
def r220 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,8,8,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound220 : r220.Sound := confirm (p := r220)
theorem miss220 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17108215260⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101659⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-288,0,1576017⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635281⟩ v :=
  deriveRows (r220.omitted v hc h sound220 rfl)
def r238 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,11,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound238 : r238.Sound := confirm (p := r238)
theorem miss238 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17103591430⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101777⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-320,0,2334840⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635399⟩ v :=
  deriveRows (r238.omitted v hc h sound238 rfl)
def r244 : Round := ⟨⟨126,30,87,0,27,27,14,27,25⟩,false,109,127,37,34,125746,3472,243536,3255,221030,26908,2756272,⟨782972,1011392,1907942,1910723,1607954,2105055⟩⟩
theorem sound244 : r244.Sound := confirm (p := r244)
theorem miss244 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661044,0,-228420,-172815,-248148,351540,2781,-47035,46018491280⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-13,-1000152⟩ v ∨
    Row.Holds ⟨0,0,0,-70,0,0,-1178,0,167239520⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,13,64485206⟩ v :=
  deriveRows (r244.omitted v hc h sound244 rfl)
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
