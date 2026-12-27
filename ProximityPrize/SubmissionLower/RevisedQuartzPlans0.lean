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

def r0 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,135,76,52,41,141078,2353,133978,2175,118975,26205,1466460,⟨658510,856160,1476434,1484192,1259091,1624440⟩⟩
theorem sound0 : r0.Sound := confirm (p := r0)
theorem miss0 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40250274855⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-351147⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,314035176⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66981905⟩ v :=
  deriveRows (r0.omitted v hc h sound0 rfl)
def r3 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,106555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound3 : r3.Sound := confirm (p := r3)
theorem miss3 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44216336099⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-969621⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,77677137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67338237⟩ v :=
  deriveRows (r3.omitted v hc h sound3 rfl)
def r6 : Round := ⟨⟨106,25,73,0,24,21,10,24,24⟩,false,143,29,15,28,122558,2457,144846,2275,129025,28301,463580,⟨694718,904168,1730224,1656768,1389200,1972742⟩⟩
theorem sound6 : r6.Sound := confirm (p := r6)
theorem miss6 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨357149,0,-209450,-158279,-231071,323050,11447,-43743,42249207257⟩ v ∨
    Row.Holds ⟨29,0,0,21,3,-1,3,-11,-874789⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-448,0,56865984⟩ v ∨
    Row.Holds ⟨-29,0,0,-21,-3,0,-3,11,66981263⟩ v :=
  deriveRows (r6.omitted v hc h sound6 rfl)
def r9 : Round := ⟨⟨126,30,88,0,23,20,14,23,23⟩,false,135,75,36,22,75969,3472,243536,3255,221030,32550,1652130,⟨968435,1255865,2214747,2126646,1993208,2542932⟩⟩
theorem sound9 : r9.Sound := confirm (p := r9)
theorem miss9 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789120,0,-287430,-219781,-318636,436170,9549,-61862,58432486000⟩ v ∨
    Row.Holds ⟨75,0,0,20,3,-1,3,-6,-821216⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-999,0,64647917⟩ v ∨
    Row.Holds ⟨-75,0,0,-20,-3,0,-3,6,64306270⟩ v :=
  deriveRows (r9.omitted v hc h sound9 rfl)
def r12 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,15,28,68311,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨807540,0,-300150,-233094,-330560,449190,7395,-61554,61265079150⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-642733⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,31695376⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64127787⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,83667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,43956735814⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-313232⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,1386747375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69303268⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r18 : Round := ⟨⟨110,26,75,0,23,22,9,23,20⟩,false,165,10,62,41,73789,2646,161910,2457,144846,33642,155481,⟨844026,1101998,2050781,2035135,1651666,2256715⟩⟩
theorem sound18 : r18.Sound := confirm (p := r18)
theorem miss18 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨180939,0,-257972,-193013,-288864,402948,17996,-53877,51910136714⟩ v ∨
    Row.Holds ⟨10,0,0,22,-2,-1,1,-13,-1043704⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1701,0,195240402⟩ v ∨
    Row.Holds ⟨-10,0,0,-22,2,0,-1,13,66625894⟩ v :=
  deriveRows (r18.omitted v hc h sound18 rfl)
def r21 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,117,127,11,12,110430,3472,243536,3255,221030,28644,2941776,⟨834476,1079816,1859643,2009666,1599566,2249639⟩⟩
theorem sound21 : r21.Sound := confirm (p := r21)
theorem miss21 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49543493116⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-998773⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,17226768⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64483827⟩ v :=
  deriveRows (r21.omitted v hc h sound21 rfl)
def r24 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,170,94,3,0,30358,3135,206570,2929,186441,37949,2701905,⟨1203024,1324259,2296756,2507412,2259489,2521789⟩⟩
theorem sound24 : r24.Sound := confirm (p := r24)
theorem miss24 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨865301,0,-121235,107113,-14377,153460,-17038,-17720,16343458724⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101265⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-128,0,121424⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634887⟩ v :=
  deriveRows (r24.omitted v hc h sound24 rfl)
def r27 : Round := ⟨⟨118,28,80,0,27,25,12,27,20⟩,false,160,83,3,5,55360,3045,199955,2842,180264,35322,2106720,⟨940514,1227668,2376518,2324636,1927889,2469690⟩⟩
theorem sound27 : r27.Sound := confirm (p := r27)
theorem miss27 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825006,0,-287154,-213918,-321664,451878,18762,-62439,57762014560⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1198354⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-124,0,1328592⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65731976⟩ v :=
  deriveRows (r27.omitted v hc h sound27 rfl)
def r30 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,5,2,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound30 : r30.Sound := confirm (p := r30)
theorem miss30 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16858781156⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101389⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-192,0,415620⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635011⟩ v :=
  deriveRows (r30.omitted v hc h sound30 rfl)
def r33 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,174,94,4,0,23092,3135,206570,2929,186441,38773,2762685,⟨1229368,1353923,2347192,2563428,2310313,2578957⟩⟩
theorem sound33 : r33.Sound := confirm (p := r33)
theorem miss33 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨881977,0,-124555,108777,-15529,157760,-16402,-18296,16862270726⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101299⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-160,0,115450⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634921⟩ v :=
  deriveRows (r33.omitted v hc h sound33 rfl)
def r36 : Round := ⟨⟨118,29,80,0,29,25,14,29,20⟩,false,158,83,2,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2465272,2339364,2017409,2489642⟩⟩
theorem sound36 : r36.Sound := confirm (p := r36)
theorem miss36 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,16000,-68292,58557751134⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,4,-11,-1198283⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-99,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-4,11,65731905⟩ v :=
  deriveRows (r36.omitted v hc h sound36 rfl)
def r39 : Round := ⟨⟨118,29,80,0,30,25,14,30,20⟩,false,158,83,2,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2502186,2339364,2017409,2489642⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,14563,-68292,58558638059⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,5,-11,-1198258⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-102,0,469395⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-5,11,65731880⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r42 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,6,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound42 : r42.Sound := confirm (p := r42)
theorem miss42 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17111741910⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101569⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-256,0,1089592⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635191⟩ v :=
  deriveRows (r42.omitted v hc h sound42 rfl)
def r45 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,6,2,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound45 : r45.Sound := confirm (p := r45)
theorem miss45 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17117462920⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101423⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-224,0,408597⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635045⟩ v :=
  deriveRows (r45.omitted v hc h sound45 rfl)
def r48 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,6,3,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound48 : r48.Sound := confirm (p := r48)
theorem miss48 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17116365740⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101451⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-224,0,544796⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635073⟩ v :=
  deriveRows (r48.omitted v hc h sound48 rfl)
def r51 : Round := ⟨⟨118,29,80,0,31,25,14,31,20⟩,false,158,83,2,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2539361,2339364,2017409,2489642⟩⟩
theorem sound51 : r51.Sound := confirm (p := r51)
theorem miss51 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,12865,-68292,58558496151⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,6,-11,-1198262⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-105,0,469395⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-6,11,65731884⟩ v :=
  deriveRows (r51.omitted v hc h sound51 rfl)
def r54 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,5,2,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17118795210⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101389⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-192,0,350226⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635011⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r57 : Round := ⟨⟨118,29,80,0,27,25,14,27,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,2017409,2489642⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-68292,58557148025⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-11,-1198300⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-155,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,11,65731922⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r60 : Round := ⟨⟨118,29,80,0,23,26,9,23,20⟩,false,160,83,2,3,48524,3135,206570,2929,186441,35889,2162040,⟨954995,1250099,2277519,2404574,1855203,2519874⟩⟩
theorem sound60 : r60.Sound := confirm (p := r60)
theorem miss60 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨816747,0,-295104,-221361,-330634,465711,19388,-60742,59316625684⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-3,-17,-1198259⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-81,0,582264⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,3,17,65731881⟩ v :=
  deriveRows (r60.omitted v hc h sound60 rfl)
def r63 : Round := ⟨⟨118,29,80,0,24,26,10,24,20⟩,false,162,83,2,0,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2339918,2433004,1914603,2550106⟩⟩
theorem sound63 : r63.Sound := confirm (p := r63)
theorem miss63 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,20484,-62415,60077153555⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-16,-1198190⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-84,0,134667⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,16,65731812⟩ v :=
  deriveRows (r63.omitted v hc h sound63 rfl)
def r66 : Round := ⟨⟨118,29,80,0,24,26,10,24,20⟩,false,162,83,2,1,44891,3135,206570,2929,186441,36301,2187920,⟨966115,1264931,2339918,2433004,1914603,2550106⟩⟩
theorem sound66 : r66.Sound := confirm (p := r66)
theorem miss66 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨825063,0,-298816,-224247,-334908,471569,20484,-62415,60076282331⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-2,-16,-1198214⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-84,0,269334⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,2,16,65731836⟩ v :=
  deriveRows (r66.omitted v hc h sound66 rfl)
def r69 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,158,83,2,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1833009,2489642⟩⟩
theorem sound69 : r69.Sound := confirm (p := r69)
theorem miss69 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59974,58558389720⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198265⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-87,0,625860⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731887⟩ v :=
  deriveRows (r69.omitted v hc h sound69 rfl)
def r72 : Round := ⟨⟨118,29,80,0,26,26,9,26,24⟩,false,158,75,2,1,52157,3135,206570,2929,186441,35477,1871532,⟨943875,1235267,2356671,2376144,1833009,2629387⟩⟩
theorem sound72 : r72.Sound := confirm (p := r72)
theorem miss72 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨789243,0,-291392,-218475,-324197,459853,19473,-59974,58560128093⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,0,-17,-1198216⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-90,0,312930⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,0,17,65731838⟩ v :=
  deriveRows (r72.omitted v hc h sound72 rfl)
def r75 : Round := ⟨⟨118,28,80,0,25,25,11,25,24⟩,false,153,75,14,19,67890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2211152,2228330,1812092,2499490⟩⟩
theorem sound75 : r75.Sound := confirm (p := r75)
theorem miss75 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-305061,431984,17178,-58376,55158678118⟩ v ∨
    Row.Holds ⟨75,0,0,25,-1,-1,0,-14,-1198963⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-435,0,20366400⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,1,0,0,14,65732585⟩ v :=
  deriveRows (r75.omitted v hc h sound75 rfl)
def r78 : Round := ⟨⟨118,28,80,0,26,25,11,26,20⟩,false,153,75,17,19,67890,3045,199955,2842,180264,33901,1767114,⟨902154,1176666,2245253,2228330,1812092,2365957⟩⟩
theorem sound78 : r78.Sound := confirm (p := r78)
theorem miss78 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775461,0,-274512,-204139,-307132,431984,16978,-58376,55154915107⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-14,-1199074⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-540,0,24439680⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,14,65732696⟩ v :=
  deriveRows (r78.omitted v hc h sound78 rfl)
def r81 : Round := ⟨⟨118,29,80,0,25,25,15,25,20⟩,false,158,83,5,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2339364,2055094,2489642⟩⟩
theorem sound81 : r81.Sound := confirm (p := r81)
theorem miss81 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18303,-70500,58556686824⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,0,-10,-1198313⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-174,0,938790⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,0,10,65731935⟩ v :=
  deriveRows (r81.omitted v hc h sound81 rfl)
def r84 : Round := ⟨⟨118,28,80,0,26,25,12,26,20⟩,false,154,83,15,21,66100,3045,199955,2842,180264,34104,2031036,⟨907634,1183952,2258894,2242088,1858751,2380776⟩⟩
theorem sound84 : r84.Sound := confirm (p := r84)
theorem miss84 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799596,0,-276318,-205536,-309208,434826,17298,-60015,55523724766⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-13,-1199074⟩ v ∨
    Row.Holds ⟨0,0,0,-44,0,0,-480,0,23266496⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,13,65732696⟩ v :=
  deriveRows (r84.omitted v hc h sound84 rfl)
def r87 : Round := ⟨⟨118,28,80,0,26,25,14,26,20⟩,false,161,83,3,4,53570,3045,199955,2842,180264,35525,2119334,⟨945994,1234954,2354381,2338394,2014072,2484509⟩⟩
theorem sound87 : r87.Sound := confirm (p := r87)
theorem miss87 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨829241,0,-288960,-215315,-323740,454720,19538,-66453,58132178229⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-120,0,1071360⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65731942⟩ v :=
  deriveRows (r87.omitted v hc h sound87 rfl)
def r90 : Round := ⟨⟨118,28,80,0,26,25,13,26,20⟩,false,153,83,11,12,67890,3045,199955,2842,180264,33901,2018422,⟨902154,1176666,2245253,2228330,1882725,2365957⟩⟩
theorem sound90 : r90.Sound := confirm (p := r90)
theorem miss90 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨795361,0,-274512,-204139,-307132,431984,16978,-61207,55166373645⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1198736⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-360,0,10590528⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65732358⟩ v :=
  deriveRows (r90.omitted v hc h sound90 rfl)
def r93 : Round := ⟨⟨118,29,80,0,25,26,8,25,20⟩,false,152,83,8,3,63057,3135,206570,2929,186441,34241,2058520,⟨910515,1190771,2238837,2290854,1731718,2398946⟩⟩
theorem sound93 : r93.Sound := confirm (p := r93)
theorem miss93 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783483,0,-280256,-209817,-313538,442279,17776,-57202,56278986234⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-18,-1198421⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-261,0,2269980⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,18,65732043⟩ v :=
  deriveRows (r93.omitted v hc h sound93 rfl)
def r96 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,158,83,3,4,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1833009,2489642⟩⟩
theorem sound96 : r96.Sound := confirm (p := r96)
theorem miss96 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-59974,58556580393⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-17,-1198316⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-116,0,1043100⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,17,65731938⟩ v :=
  deriveRows (r96.omitted v hc h sound96 rfl)
def r99 : Round := ⟨⟨118,29,80,0,31,26,11,31,24⟩,false,156,75,1,0,55791,3135,206570,2929,186441,35065,1848780,⟨932755,1220435,2509709,2347714,1882849,2597507⟩⟩
theorem sound99 : r99.Sound := confirm (p := r99)
theorem miss99 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨781095,0,-287680,-215589,-319923,453995,13330,-61110,57803735330⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,5,-15,-1198169⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-70,0,111578⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,-5,15,65731791⟩ v :=
  deriveRows (r99.omitted v hc h sound99 rfl)
def r102 : Round := ⟨⟨118,29,80,0,29,25,14,29,22⟩,false,150,83,11,7,66690,3135,206570,2929,186441,33829,2032640,⟨899395,1175939,2349672,2227332,1919881,2435244⟩⟩
theorem sound102 : r102.Sound := confirm (p := r102)
theorem miss102 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨775167,0,-276544,-205668,-309399,436421,12976,-64668,55512944745⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,4,-11,-1198660⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-396,0,6402048⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-4,11,65732282⟩ v :=
  deriveRows (r102.omitted v hc h sound102 rfl)
def r105 : Round := ⟨⟨118,29,80,0,24,27,13,24,25⟩,false,156,65,1,3,55791,3135,206570,2929,186441,35065,1538555,⟨932755,1220435,2258804,2384294,1956000,2632088⟩⟩
theorem sound105 : r105.Sound := confirm (p := r105)
theorem miss105 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨740670,0,-287680,-217104,-317924,453995,20295,-62616,57801350910⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-3,-14,-1198237⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-56,0,446312⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,3,14,65731859⟩ v :=
  deriveRows (r105.omitted v hc h sound105 rfl)
def r108 : Round := ⟨⟨118,29,80,0,25,26,13,25,20⟩,false,158,83,4,0,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2321061,2376144,1979938,2489642⟩⟩
theorem sound108 : r108.Sound := confirm (p := r108)
theorem miss108 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-218475,-326360,459853,19606,-64995,58559205691⟩ v ∨
    Row.Holds ⟨83,0,0,26,-6,-1,-1,-13,-1198242⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-145,0,260775⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,6,0,1,13,65731864⟩ v :=
  deriveRows (r108.omitted v hc h sound108 rfl)
def r111 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,156,75,15,6,62520,3045,199955,2842,180264,34510,1800360,⟨918594,1198524,2251526,2305402,1881797,2546383⟩⟩
theorem sound111 : r111.Sound := confirm (p := r111)
theorem miss111 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨787890,0,-279930,-209618,-310001,440510,19366,-59535,56275010044⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1198678⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-464,0,7002016⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65732300⟩ v :=
  deriveRows (r111.omitted v hc h sound111 rfl)
def r114 : Round := ⟨⟨118,29,80,0,25,27,10,25,25⟩,false,158,65,3,2,52157,3135,206570,2929,186441,35477,1557577,⟨943875,1235267,2321061,2413148,1869351,2664380⟩⟩
theorem sound114 : r114.Sound := confirm (p := r114)
theorem miss114 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨748428,0,-291392,-220002,-322186,459853,21133,-59312,58558247812⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-17,-1198269⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-116,0,625860⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,17,65731891⟩ v :=
  deriveRows (r114.omitted v hc h sound114 rfl)
def r117 : Round := ⟨⟨118,28,80,0,24,26,14,24,14⟩,false,154,83,14,20,66100,3045,199955,2842,180264,34104,2031036,⟨907634,1183952,2190557,2277470,1930366,2179981⟩⟩
theorem sound117 : r117.Sound := confirm (p := r117)
theorem miss117 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799596,0,-276318,-206814,-311759,434826,18705,-62144,55526862334⟩ v ∨
    Row.Holds ⟨83,0,0,26,-12,-1,-2,-12,-1198982⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-420,0,20820870⟩ v ∨
    Row.Holds ⟨-83,0,0,-26,12,0,2,12,65732604⟩ v :=
  deriveRows (r117.omitted v hc h sound117 rfl)
def r120 : Round := ⟨⟨118,29,80,0,25,27,12,25,25⟩,false,152,65,2,3,63057,3135,206570,2929,186441,34241,1500511,⟨910515,1190771,2238837,2326586,1872322,2567504⟩⟩
theorem sound120 : r120.Sound := confirm (p := r120)
theorem miss120 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨725154,0,-280256,-211308,-309400,442279,19267,-59351,56284259348⟩ v ∨
    Row.Holds ⟨65,0,0,27,-2,-1,-2,-15,-1198267⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-87,0,756660⟩ v ∨
    Row.Holds ⟨-65,0,0,-27,2,0,2,15,65731889⟩ v :=
  deriveRows (r120.omitted v hc h sound120 rfl)
def r123 : Round := ⟨⟨117,28,80,0,24,25,9,24,23⟩,false,155,76,14,18,65939,3016,196533,2814,177072,34124,1820434,⟨913114,1191238,2202674,2254550,1764318,2494878⟩⟩
theorem sound123 : r123.Sound := confirm (p := r123)
theorem miss123 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨772990,0,-278124,-210212,-308576,433356,17752,-55752,56117220063⟩ v ∨
    Row.Holds ⟨76,0,0,25,-2,-1,-1,-16,-1067849⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-420,0,18792045⟩ v ∨
    Row.Holds ⟨-76,0,0,-25,2,0,1,16,65732542⟩ v :=
  deriveRows (r123.omitted v hc h sound123 rfl)
def r126 : Round := ⟨⟨118,29,80,0,25,26,9,25,20⟩,false,151,75,11,5,64874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2225133,2276639,1755330,2383830⟩⟩
theorem sound126 : r126.Sound := confirm (p := r126)
theorem miss126 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,17471,-57286,55895651575⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-1,-17,-1198549⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-348,0,4670784⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,1,17,65732171⟩ v :=
  deriveRows (r126.omitted v hc h sound126 rfl)
def r129 : Round := ⟨⟨118,28,80,0,25,25,10,25,25⟩,false,154,75,17,27,66100,3045,199955,2842,180264,34104,1778196,⟨907634,1183952,2224610,2242088,1788236,2548763⟩⟩
theorem sound129 : r129.Sound := confirm (p := r129)
theorem miss129 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779604,0,-276318,-205536,-306675,434826,17478,-57708,55518131710⟩ v ∨
    Row.Holds ⟨75,0,0,25,0,-1,0,-15,-1199238⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-522,0,33313392⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,0,0,0,15,65732860⟩ v :=
  deriveRows (r129.omitted v hc h sound129 rfl)
def r132 : Round := ⟨⟨118,28,80,0,26,25,14,26,20⟩,false,152,83,9,7,69680,3045,199955,2842,180264,33698,2005808,⟨896674,1169380,2231612,2214572,1906450,2351138⟩⟩
theorem sound132 : r132.Sound := confirm (p := r132)
theorem miss132 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨791126,0,-272706,-202742,-305056,429142,16658,-62556,54803628408⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-11,-1198554⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-300,0,5574240⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,11,65732176⟩ v :=
  deriveRows (r132.omitted v hc h sound132 rfl)
def r135 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,161,75,5,10,53570,3045,199955,2842,180264,35525,1855770,⟨945994,1234954,2318816,2338394,1758128,2484509⟩⟩
theorem sound135 : r135.Sound := confirm (p := r135)
theorem miss135 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808605,0,-288960,-215315,-323740,454720,19578,-59184,58125321904⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198513⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-174,0,3535488⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732135⟩ v :=
  deriveRows (r135.omitted v hc h sound135 rfl)
def r138 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,159,75,7,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1772336,2454871⟩⟩
theorem sound138 : r138.Sound := confirm (p := r138)
theorem miss138 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58481,57388774223⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1198476⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-240,0,3200288⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65732098⟩ v :=
  deriveRows (r138.omitted v hc h sound138 rfl)
def r141 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,157,83,7,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1821912,2474526⟩⟩
theorem sound141 : r141.Sound := confirm (p := r141)
theorem miss141 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60888,58172431018⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1198462⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-248,0,2590656⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65732084⟩ v :=
  deriveRows (r141.omitted v hc h sound141 rfl)
def r144 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,157,83,8,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1821912,2474526⟩⟩
theorem sound144 : r144.Sound := confirm (p := r144)
theorem miss144 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60888,58171478701⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1198489⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-279,0,2914488⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65732111⟩ v :=
  deriveRows (r144.omitted v hc h sound144 rfl)
def r147 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,158,83,5,5,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1942816,2489642⟩⟩
theorem sound147 : r147.Sound := confirm (p := r147)
theorem miss147 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-64653,58553316509⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1198408⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-186,0,1877580⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65732030⟩ v :=
  deriveRows (r147.omitted v hc h sound147 rfl)
def r150 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,164,87,11,74,90577,2431,142090,2250,126475,31934,2117142,⟨754859,987134,1939955,1829204,1431384,1900582⟩⟩
theorem sound150 : r150.Sound := confirm (p := r150)
theorem miss150 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨661116,0,-232275,-171456,-262982,366750,16985,-49256,46481107611⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1101517⟩ v ∨
    Row.Holds ⟨0,0,0,-150,0,0,-348,0,81517500⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67339062⟩ v :=
  deriveRows (r150.omitted v hc h sound150 rfl)
def r153 : Round := ⟨⟨105,25,71,0,25,21,7,25,15⟩,false,167,87,3,8,85794,2431,142090,2250,126475,32477,2154276,⟨767852,1004402,1973231,1861148,1456611,1934185⟩⟩
theorem sound153 : r153.Sound := confirm (p := r153)
theorem miss153 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨671223,0,-236550,-174729,-267899,373500,17825,-50141,47408938408⟩ v ∨
    Row.Holds ⟨87,0,0,21,-6,-1,4,-14,-1099667⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-116,0,3088512⟩ v ∨
    Row.Holds ⟨-87,0,0,-21,6,0,-4,14,67337212⟩ v :=
  deriveRows (r153.omitted v hc h sound153 rfl)
def r156 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,159,75,5,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1772336,2454871⟩⟩
theorem sound156 : r156.Sound := confirm (p := r156)
theorem miss156 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58481,57390600411⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1198424⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-180,0,2400216⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65732046⟩ v :=
  deriveRows (r156.omitted v hc h sound156 rfl)
def r159 : Round := ⟨⟨118,29,80,0,27,25,10,27,20⟩,false,157,83,4,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1858038,2474526⟩⟩
theorem sound159 : r159.Sound := confirm (p := r159)
theorem miss159 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-61743,58175287969⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-15,-1198381⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-155,0,1619160⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,15,65732003⟩ v :=
  deriveRows (r159.omitted v hc h sound159 rfl)
def r162 : Round := ⟨⟨118,29,80,0,27,25,9,27,20⟩,false,157,83,6,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1821912,2474526⟩⟩
theorem sound162 : r162.Sound := confirm (p := r162)
theorem miss162 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60888,58173383335⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-16,-1198435⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-217,0,2266824⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,16,65732057⟩ v :=
  deriveRows (r162.omitted v hc h sound162 rfl)
def r165 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,159,75,6,6,57150,3045,199955,2842,180264,35119,1833606,⟨935034,1220382,2327099,2310878,1772336,2454871⟩⟩
theorem sound165 : r165.Sound := confirm (p := r165)
theorem miss165 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨800319,0,-285348,-212521,-319588,449036,18898,-58481,57389687317⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1198450⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-210,0,2800252⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65732072⟩ v :=
  deriveRows (r165.omitted v hc h sound165 rfl)
def r168 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,157,83,10,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1750726,2474526⟩⟩
theorem sound168 : r168.Sound := confirm (p := r168)
theorem miss168 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60244,58169574067⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1198543⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-341,0,3562152⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65732165⟩ v :=
  deriveRows (r168.omitted v hc h sound168 rfl)
def r171 : Round := ⟨⟨118,29,80,0,26,25,13,26,20⟩,false,158,83,5,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2356671,2339364,1979938,2489642⟩⟩
theorem sound171 : r171.Sound := confirm (p := r171)
theorem miss171 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18170,-66298,58556438485⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-180,0,938790⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65731942⟩ v :=
  deriveRows (r171.omitted v hc h sound171 rfl)
def r174 : Round := ⟨⟨118,29,107,9,31,25,8,31,31⟩,false,152,94,12,10,63057,3135,206570,2929,186441,34241,2428395,⟨1084476,1190771,2174456,2255340,1995067,2163997⟩⟩
theorem sound174 : r174.Sound := confirm (p := r174)
theorem miss174 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨790259,0,-106295,99625,-11380,134110,-21839,-13655,13981779990⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-3,-8,-1101881⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-455,0,9016865⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,3,8,65635503⟩ v :=
  deriveRows (r174.omitted v hc h sound174 rfl)
def r177 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,153,94,10,11,67890,3045,199955,2842,180264,33901,2382885,⟨1075269,1176666,2077704,2228330,1969201,1559242⟩⟩
theorem sound177 : r177.Sound := confirm (p := r177)
theorem miss177 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803809,0,-101397,100970,-42833,126875,-18879,-12079,13070796599⟩ v ∨
    Row.Holds ⟨94,0,0,34,-21,-10,-5,-8,-1101822⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-363,0,8961216⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,21,9,5,8,65635444⟩ v :=
  deriveRows (r177.omitted v hc h sound177 rfl)
def r180 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,161,75,7,10,53570,3045,199955,2842,180264,35525,1855770,⟨945994,1234954,2318816,2338394,1758128,2484509⟩⟩
theorem sound180 : r180.Sound := confirm (p := r180)
theorem miss180 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808605,0,-288960,-215315,-323740,454720,19578,-59184,58123545654⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198563⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-232,0,4713984⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732185⟩ v :=
  deriveRows (r180.omitted v hc h sound180 rfl)
def r183 : Round := ⟨⟨118,29,80,0,32,25,14,32,22⟩,false,151,83,11,7,64874,3135,206570,2929,186441,34035,2045580,⟨904955,1183355,2471855,2241336,1932072,2450772⟩⟩
theorem sound183 : r183.Sound := confirm (p := r183)
theorem miss183 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨779325,0,-278400,-207106,-311541,439350,7726,-65121,55890035800⟩ v ∨
    Row.Holds ⟨83,0,0,25,-3,-1,7,-11,-1198714⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-432,0,6227712⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,3,0,-7,11,65732336⟩ v :=
  deriveRows (r183.omitted v hc h sound183 rfl)
def r186 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,158,94,4,8,52157,3135,206570,2929,186441,35477,2519565,⟨1123992,1235267,2145448,2339364,2033331,1837316⟩⟩
theorem sound186 : r186.Sound := confirm (p := r186)
theorem miss186 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨815273,0,-111275,102121,-30107,140560,-18946,-13260,14773914806⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101523⟩ v ∨
    Row.Holds ⟨0,0,0,-18,0,0,-160,0,2346975⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635145⟩ v :=
  deriveRows (r186.omitted v hc h sound186 rfl)
def r189 : Round := ⟨⟨118,29,80,0,27,25,7,27,20⟩,false,157,83,8,5,53974,3135,206570,2929,186441,35271,2123220,⟨938315,1227851,2378444,2325360,1750726,2474526⟩⟩
theorem sound189 : r189.Sound := confirm (p := r189)
theorem miss189 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804273,0,-289536,-215734,-325521,456924,17458,-60244,58171478701⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-18,-1198489⟩ v ∨
    Row.Holds ⟨0,0,0,-12,0,0,-279,0,2914488⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,18,65732111⟩ v :=
  deriveRows (r189.omitted v hc h sound189 rfl)
def r192 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,157,94,8,3,53974,3135,206570,2929,186441,35271,2504370,⟨1117406,1227851,2132839,2325360,2021061,1826078⟩⟩
theorem sound192 : r192.Sound := confirm (p := r192)
theorem miss192 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811104,0,-110445,101705,-29783,139485,-19105,-13140,14644076467⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101519⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-288,0,1942992⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635141⟩ v :=
  deriveRows (r192.omitted v hc h sound192 rfl)
def r195 : Round := ⟨⟨118,29,107,9,29,25,7,29,31⟩,false,153,94,2,4,61240,3135,206570,2929,186441,34447,2443590,⟨1091062,1198187,2117161,2269344,1971981,2177671⟩⟩
theorem sound195 : r195.Sound := confirm (p := r195)
theorem miss195 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794428,0,-107125,100041,-11668,135185,-20052,-12660,14130080363⟩ v ∨
    Row.Holds ⟨94,0,0,34,-3,-10,-5,-9,-1101347⟩ v ∨
    Row.Holds ⟨0,0,0,-10,0,0,-99,0,918570⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,3,9,5,9,65634969⟩ v :=
  deriveRows (r195.omitted v hc h sound195 rfl)
def r198 : Round := ⟨⟨118,28,80,0,25,25,7,25,20⟩,false,160,75,4,10,55360,3045,199955,2842,180264,35322,1844688,⟨940514,1227668,2305358,2324636,1747664,2469690⟩⟩
theorem sound198 : r198.Sound := confirm (p := r198)
theorem miss198 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨804462,0,-287154,-213918,-321664,451878,19278,-58824,57757281412⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,0,-18,-1198488⟩ v ∨
    Row.Holds ⟨0,0,0,-22,0,0,-145,0,3044690⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,0,18,65732110⟩ v :=
  deriveRows (r198.omitted v hc h sound198 rfl)
def r201 : Round := ⟨⟨118,29,107,9,28,25,7,28,19⟩,false,157,94,5,3,53974,3135,206570,2929,186441,35271,2504370,⟨1117406,1227851,2132839,2325360,2021061,1826078⟩⟩
theorem sound201 : r201.Sound := confirm (p := r201)
theorem miss201 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811104,0,-110445,101705,-29783,139485,-19105,-13140,14647674109⟩ v ∨
    Row.Holds ⟨94,0,0,34,-15,-10,-6,-9,-1101417⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-192,0,1295328⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,15,9,6,9,65635039⟩ v :=
  deriveRows (r201.omitted v hc h sound201 rfl)
def r204 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,160,94,2,3,48524,3135,206570,2929,186441,35889,2549955,⟨1137164,1250099,2170666,2367372,2132429,2378869⟩⟩
theorem sound204 : r204.Sound := confirm (p := r204)
theorem miss204 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨823611,0,-112935,102953,-11497,142710,-18628,-16280,15041338564⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101315⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-96,0,582264⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65634937⟩ v :=
  deriveRows (r204.omitted v hc h sound204 rfl)
def r207 : Round := ⟨⟨118,29,80,0,26,25,13,26,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2356671,2339364,1979938,2489642⟩⟩
theorem sound207 : r207.Sound := confirm (p := r207)
theorem miss207 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18170,-66298,58557360887⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-12,-1198294⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-150,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,12,65731916⟩ v :=
  deriveRows (r207.omitted v hc h sound207 rfl)
def r210 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,9,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound210 : r210.Sound := confirm (p := r210)
theorem miss210 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17107980150⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101665⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-320,0,1556560⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635287⟩ v :=
  deriveRows (r210.omitted v hc h sound210 rfl)
def r213 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,176,94,7,7,19459,3135,206570,2929,186441,39185,2793075,⟨1242540,1368755,2372410,2591436,2335725,2607541⟩⟩
theorem sound213 : r213.Sound := confirm (p := r213)
theorem miss213 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨890315,0,-126215,109609,-16105,159910,-16084,-18584,17110644730⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101597⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-256,0,1245248⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635219⟩ v :=
  deriveRows (r213.omitted v hc h sound213 rfl)
def r216 : Round := ⟨⟨118,28,80,0,26,25,8,26,20⟩,false,156,75,3,6,62520,3045,199955,2842,180264,34510,1800360,⟨918594,1198524,2286176,2269604,1740320,2410414⟩⟩
theorem sound216 : r216.Sound := confirm (p := r216)
theorem miss216 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨787890,0,-279930,-208330,-313360,440510,17938,-57386,56285570104⟩ v ∨
    Row.Holds ⟨75,0,0,25,-5,-1,1,-17,-1198372⟩ v ∨
    Row.Holds ⟨0,0,0,-14,0,0,-120,0,1750504⟩ v ∨
    Row.Holds ⟨-75,0,0,-25,5,0,-1,17,65731994⟩ v :=
  deriveRows (r216.omitted v hc h sound216 rfl)
def r219 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,158,94,6,1,52157,3135,206570,2929,186441,35477,2519565,⟨1123992,1235267,2145448,2339364,2107017,2350285⟩⟩
theorem sound219 : r219.Sound := confirm (p := r219)
theorem miss219 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨815273,0,-111275,102121,-10921,140560,-18946,-15992,14778455862⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101395⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-224,0,730170⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635017⟩ v :=
  deriveRows (r219.omitted v hc h sound219 rfl)
def r222 : Round := ⟨⟨118,29,80,0,27,25,12,27,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1942816,2489642⟩⟩
theorem sound222 : r222.Sound := confirm (p := r222)
theorem miss222 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-64653,58557148025⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-13,-1198300⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-155,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,13,65731922⟩ v :=
  deriveRows (r222.omitted v hc h sound222 rfl)
def r225 : Round := ⟨⟨118,29,80,0,26,25,12,26,20⟩,false,158,83,5,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2356671,2339364,1942816,2489642⟩⟩
theorem sound225 : r225.Sound := confirm (p := r225)
theorem miss225 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,18170,-64653,58556438485⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,1,-13,-1198320⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-180,0,938790⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-1,13,65731942⟩ v :=
  deriveRows (r225.omitted v hc h sound225 rfl)
def r228 : Round := ⟨⟨118,29,80,0,28,25,12,28,20⟩,false,158,83,4,2,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2428771,2339364,1942816,2489642⟩⟩
theorem sound228 : r228.Sound := confirm (p := r228)
theorem miss228 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17024,-64653,58556935163⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,3,-13,-1198306⟩ v ∨
    Row.Holds ⟨0,0,0,-6,0,0,-160,0,782325⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-3,13,65731928⟩ v :=
  deriveRows (r228.omitted v hc h sound228 rfl)
def r231 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,11,13,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound231 : r231.Sound := confirm (p := r231)
theorem miss231 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17358535600⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101901⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-384,0,2658264⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635523⟩ v :=
  deriveRows (r231.omitted v hc h sound231 rfl)
def r234 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,12,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound234 : r234.Sound := confirm (p := r234)
theorem miss234 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17358298018⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101907⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-416,0,2674087⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635529⟩ v :=
  deriveRows (r234.omitted v hc h sound234 rfl)
def r237 : Round := ⟨⟨118,29,80,0,27,25,11,27,20⟩,false,158,83,3,3,52157,3135,206570,2929,186441,35477,2136160,⟨943875,1235267,2392520,2339364,1905909,2489642⟩⟩
theorem sound237 : r237.Sound := confirm (p := r237)
theorem miss237 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨808431,0,-291392,-217172,-327663,459853,17798,-63223,58557148025⟩ v ∨
    Row.Holds ⟨83,0,0,25,-5,-1,2,-14,-1198300⟩ v ∨
    Row.Holds ⟨0,0,0,-8,0,0,-124,0,834480⟩ v ∨
    Row.Holds ⟨-83,0,0,-25,5,0,-2,14,65731922⟩ v :=
  deriveRows (r237.omitted v hc h sound237 rfl)
def r240 : Round := ⟨⟨118,29,107,9,28,25,9,28,34⟩,false,178,94,12,14,15825,3135,206570,2929,186441,39597,2823465,⟨1255712,1383587,2397628,2619444,2361137,2636125⟩⟩
theorem sound240 : r240.Sound := confirm (p := r240)
theorem miss240 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨898653,0,-127875,110441,-16681,162060,-15766,-18872,17356080586⟩ v ∨
    Row.Holds ⟨94,0,0,34,0,-10,-6,-7,-1101963⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-416,0,3085485⟩ v ∨
    Row.Holds ⟨-94,0,0,-34,0,9,6,7,65635585⟩ v :=
  deriveRows (r240.omitted v hc h sound240 rfl)
def r243 : Round := ⟨⟨126,29,87,0,27,25,16,27,25⟩,false,142,127,22,45,69048,3375,235970,3161,213933,33549,3442566,⟨981041,1271360,2384561,2329789,2093863,2650143⟩⟩
theorem sound243 : r243.Sound := confirm (p := r243)
theorem miss243 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨818157,0,-290319,-219704,-320354,445701,12326,-66015,58813475101⟩ v ∨
    Row.Holds ⟨127,0,0,25,0,-1,2,-9,-1000044⟩ v ∨
    Row.Holds ⟨0,0,0,-92,0,0,-713,0,73050668⟩ v ∨
    Row.Holds ⟨-127,0,0,-25,0,0,-2,9,64485098⟩ v :=
  deriveRows (r243.omitted v hc h sound243 rfl)
def r246 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,115,127,2,0,108446,3568,251072,3348,228098,28648,2960756,⟨833610,1080990,2037642,2042097,1751980,2255200⟩⟩
theorem sound246 : r246.Sound := confirm (p := r246)
theorem miss246 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨677540,0,-247380,-187611,-270399,381672,4455,-53659,49910927076⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-998289⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-93,0,325332⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64483343⟩ v :=
  deriveRows (r246.omitted v hc h sound246 rfl)
def r249 : Round := ⟨⟨126,31,87,0,27,27,15,27,25⟩,false,121,127,4,1,96799,3568,251072,3348,228098,29968,3102896,⟨872760,1133160,2133696,2140257,1837342,2365636⟩⟩
theorem sound249 : r249.Sound := confirm (p := r249)
theorem miss249 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨703040,0,-260400,-197961,-285315,401760,6561,-56701,52592015376⟩ v ∨
    Row.Holds ⟨127,0,0,27,-2,-1,0,-12,-998370⟩ v ∨
    Row.Holds ⟨0,0,0,-4,0,0,-155,0,967970⟩ v ∨
    Row.Holds ⟨-127,0,0,-27,2,0,0,12,64483424⟩ v :=
  deriveRows (r249.omitted v hc h sound249 rfl)
def r252 : Round := ⟨⟨122,27,87,0,0,41,10,0,76⟩,false,127,75,30,146,114846,3066,206808,2862,186642,28770,1439088,⟨859530,1104474,1346016,2533168,1628464,3744846⟩⟩
theorem sound252 : r252.Sound := confirm (p := r252)
theorem miss252 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨718662,0,-244944,-249124,-204728,360612,7582,12834,49944716954⟩ v ∨
    Row.Holds ⟨75,0,0,41,35,-1,-41,-31,-476231⟩ v ∨
    Row.Holds ⟨0,0,0,-294,0,0,-124,0,523344108⟩ v ∨
    Row.Holds ⟨-75,0,0,-41,-35,0,41,31,64485569⟩ v :=
  deriveRows (r252.omitted v hc h sound252 rfl)
def r255 : Round := ⟨⟨119,27,95,3,19,8,2,31,14⟩,true,144,74,5,22,88832,2982,196644,2781,177165,31725,1594215,⟨1001772,1220310,2291072,1959007,1794224,2001177⟩⟩
theorem sound255 : r255.Sound := confirm (p := r255)
theorem miss255 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨753435,0,-218538,-104197,-232520,302508,16910,-25567,42633851543⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,11,-6,-227339⟩ v ∨
    Row.Holds ⟨0,0,0,-46,0,0,-138,0,12258540⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-11,6,64629890⟩ v :=
  deriveRows (r255.omitted v hc h sound255 rfl)
def r258 : Round := ⟨⟨122,29,97,3,9,8,5,21,14⟩,true,154,74,1,0,52909,3255,221030,3045,199955,35385,1794555,⟨1138775,1396823,2264634,2233464,2158413,2295902⟩⟩
theorem sound258 : r258.Sound := confirm (p := r258)
theorem miss258 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨823935,0,-258048,-128941,-274748,359730,4215,-31104,50639148565⟩ v ∨
    Row.Holds ⟨74,0,0,20,-6,-4,1,-3,-263294⟩ v ∨
    Row.Holds ⟨0,0,0,-2,0,0,-26,0,105814⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,6,3,-1,3,64272632⟩ v :=
  deriveRows (r258.omitted v hc h sound258 rfl)
def r261 : Round := ⟨⟨123,29,96,3,20,8,2,32,22⟩,true,146,74,15,65,66169,3285,224720,3074,203406,33880,1705075,⟨1064480,1305000,2479189,2094626,1920674,2413765⟩⟩
theorem sound261 : r261.Sound := confirm (p := r261)
theorem miss261 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨802045,0,-240520,-112026,-251379,344090,21997,-29328,46848962730⟩ v ∨
    Row.Holds ⟨74,0,0,20,2,-4,12,-6,-574477⟩ v ∨
    Row.Holds ⟨0,0,0,-132,0,0,-384,0,69872352⟩ v ∨
    Row.Holds ⟨-74,0,0,-20,-2,3,-12,6,64452744⟩ v :=
  deriveRows (r261.omitted v hc h sound261 rfl)
end Quartz72.Pressure.Deck.Adjust.Round
end
