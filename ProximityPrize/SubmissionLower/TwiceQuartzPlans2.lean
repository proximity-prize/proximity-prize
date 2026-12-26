import ProximityPrize.SubmissionLower.TwiceSky081
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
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

def r5 : Round := ⟨⟨84,21,60,0,16,16,15,16,14⟩,false,216,35,84,194,31667,1639,77000,1491,66710,33459,754320,⟨694061,910781,1602273,1619131,1651636,1792297⟩⟩
theorem sound5 : r5.Sound := confirm (p := r5)
theorem miss5 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨416745,0,-216720,-173006,-240084,320565,16858,-65964,43996886614⟩ v ∨
    Row.Holds ⟨35,0,0,16,-2,-1,0,-1,-312032⟩ v ∨
    Row.Holds ⟨0,0,0,-390,0,0,-1700,0,524847375⟩ v ∨
    Row.Holds ⟨-35,0,0,-16,2,0,0,1,69302068⟩ v :=
  deriveRows (r5.omitted v hc h sound5 rfl)
def r12 : Round := ⟨⟨102,25,73,0,18,18,8,18,15⟩,false,135,76,52,41,89078,2353,133978,2175,118975,26205,1466460,⟨658510,856160,1476434,1484192,1259091,1624440⟩⟩
theorem sound12 : r12.Sound := confirm (p := r12)
theorem miss12 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨525120,0,-197650,-156342,-218863,291450,7758,-36949,40288534155⟩ v ∨
    Row.Holds ⟨76,0,0,18,-3,-1,0,-10,-349687⟩ v ∨
    Row.Holds ⟨0,0,0,-84,0,0,-1166,0,198283176⟩ v ∨
    Row.Holds ⟨-76,0,0,-18,3,0,0,10,66980445⟩ v :=
  deriveRows (r12.omitted v hc h sound12 rfl)
def r15 : Round := ⟨⟨104,26,71,0,25,23,8,25,15⟩,false,151,17,26,26,54555,2484,144495,2301,128700,29934,268881,⟨710592,930942,1831517,1786368,1382262,1794172⟩⟩
theorem sound15 : r15.Sound := confirm (p := r15)
theorem miss15 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨239997,0,-220350,-166944,-247276,345150,14719,-44904,44258842379⟩ v ∨
    Row.Holds ⟨17,0,0,23,-8,-1,2,-15,-968201⟩ v ∨
    Row.Holds ⟨0,0,0,-54,0,0,-783,0,39769137⟩ v ∨
    Row.Holds ⟨-17,0,0,-23,8,0,-2,15,67336817⟩ v :=
  deriveRows (r15.omitted v hc h sound15 rfl)
def r23 : Round := ⟨⟨106,26,73,0,25,23,10,25,24⟩,false,133,29,23,48,80739,2538,150192,2353,133978,26958,446685,⟨660573,861345,1678918,1634505,1325128,1881513⟩⟩
theorem sound23 : r23.Sound := confirm (p := r23)
theorem miss23 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40442444444⟩ v ∨
    Row.Holds ⟨29,0,0,23,1,-1,2,-13,-874072⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-696,0,94946712⟩ v ∨
    Row.Holds ⟨-29,0,0,-23,-1,0,-2,13,66980546⟩ v :=
  deriveRows (r23.omitted v hc h sound23 rfl)
def r31 : Round := ⟨⟨113,25,80,0,19,22,11,19,22⟩,false,145,75,15,24,56761,2639,164866,2450,147575,29855,1542900,⟨818325,1055925,1798081,1899309,1615789,2158829⟩⟩
theorem sound31 : r31.Sound := confirm (p := r31)
theorem miss31 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696225,0,-237600,-186574,-259520,352800,11663,-44885,48486654900⟩ v ∨
    Row.Holds ⟨75,0,0,22,0,-1,-3,-11,-541969⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-368,0,22703600⟩ v ∨
    Row.Holds ⟨-75,0,0,-22,0,0,3,11,65730946⟩ v :=
  deriveRows (r31.omitted v hc h sound31 rfl)
def r39 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,146,75,26,48,29968,3016,196533,2814,177072,32306,1689540,⟨863794,1125664,2019207,2164510,1666380,2197260⟩⟩
theorem sound39 : r39.Sound := confirm (p := r39)
theorem miss39 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨733410,0,-261870,-198890,-291198,408030,16079,-51072,52807860394⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1067199⟩ v ∨
    Row.Holds ⟨0,0,0,-98,0,0,-702,0,39645018⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65731892⟩ v :=
  deriveRows (r39.omitted v hc h sound39 rfl)
def r44 : Round := ⟨⟨118,28,107,9,29,25,8,29,13⟩,false,145,102,28,52,30209,3045,199955,2842,180264,32277,2529633,⟨1023293,1118378,1977240,2118266,1871177,1480330⟩⟩
theorem sound44 : r44.Sound := confirm (p := r44)
theorem miss44 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨762621,0,-95085,97530,-39881,118755,-20359,-11127,12106127566⟩ v ∨
    Row.Holds ⟨102,0,0,34,-21,-10,-5,-8,-1101483⟩ v ∨
    Row.Holds ⟨0,0,0,-106,0,0,-957,0,46428159⟩ v ∨
    Row.Holds ⟨-102,0,0,-34,21,9,5,8,65635105⟩ v :=
  deriveRows (r44.omitted v hc h sound44 rfl)
def r47 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,150,75,19,31,14690,3135,206570,2929,186441,33829,1780524,⟨899395,1175939,2078118,2262424,1813669,2368714⟩⟩
theorem sound47 : r47.Sound := confirm (p := r47)
theorem miss47 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨756651,0,-276544,-206931,-309264,436421,15161,-58680,55545995678⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1197683⟩ v ∨
    Row.Holds ⟨0,0,0,-64,0,0,-500,0,9400320⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65731305⟩ v :=
  deriveRows (r47.omitted v hc h sound47 rfl)
def r54 : Round := ⟨⟨125,29,90,0,12,12,12,12,38⟩,false,143,10,60,200,16691,3345,232190,3132,210395,33591,149472,⟨1044365,1349097,2001031,2004175,2052458,3198017⟩⟩
theorem sound54 : r54.Sound := confirm (p := r54)
theorem miss54 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨186438,0,-304732,-251986,-320476,444744,3144,-48283,62411706046⟩ v ∨
    Row.Holds ⟨10,0,0,12,26,-1,0,0,-334985⟩ v ∨
    Row.Holds ⟨0,0,0,-402,0,0,-976,0,204623829⟩ v ∨
    Row.Holds ⟨-10,0,0,-12,-26,0,0,0,63951110⟩ v :=
  deriveRows (r54.omitted v hc h sound54 rfl)
def r57 : Round := ⟨⟨126,30,87,0,21,26,10,21,25⟩,false,117,127,11,12,58430,3472,243536,3255,221030,28644,2941776,⟨834476,1079816,1859643,2009666,1599566,2249639⟩⟩
theorem sound57 : r57.Sound := confirm (p := r57)
theorem miss57 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨696012,0,-245340,-185106,-268617,377580,6803,-48204,49593333676⟩ v ∨
    Row.Holds ⟨127,0,0,26,-1,-1,-5,-16,-997033⟩ v ∨
    Row.Holds ⟨0,0,0,-26,0,0,-300,0,9114768⟩ v ∨
    Row.Holds ⟨-127,0,0,-26,1,0,5,16,64482087⟩ v :=
  deriveRows (r57.omitted v hc h sound57 rfl)
def r68 : Round := ⟨⟨126,30,89,0,28,21,13,28,26⟩,false,139,75,15,28,16311,3472,243536,3255,221030,33418,1698810,⟨1013375,1313525,2474928,2248397,2042607,2746047⟩⟩
theorem sound68 : r68.Sound := confirm (p := r68)
theorem miss68 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨807540,0,-300150,-233094,-330560,449190,7395,-61554,61324563190⟩ v ∨
    Row.Holds ⟨75,0,0,21,5,-1,7,-8,-640953⟩ v ∨
    Row.Holds ⟨0,0,0,-58,0,0,-512,0,7567376⟩ v ∨
    Row.Holds ⟨-75,0,0,-21,-5,0,-7,8,64126007⟩ v :=
  deriveRows (r68.omitted v hc h sound68 rfl)
def r94 : Round := ⟨⟨118,29,95,3,0,0,0,12,14⟩,true,154,66,10,1000000,7424,3135,206570,2929,186441,34653,1549359,⟨1097648,1347920,1918435,1918435,1918435,2225242⟩⟩
theorem sound94 : r94.Sound := confirm (p := r94)
theorem miss94 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨737739,0,-250272,-154679,-237501,344178,0,0,49169944078⟩ v ∨
    Row.Holds ⟨66,0,0,12,2,-4,0,0,-93935⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-44,0,81642081642⟩ v ∨
    Row.Holds ⟨-66,0,0,-12,-2,3,0,0,64627557⟩ v :=
  deriveRows (r94.omitted v hc h sound94 rfl)
def r131 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,12,13,12874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound131 : r131.Sound := confirm (p := r131)
theorem miss131 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55944185485⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1197123⟩ v ∨
    Row.Holds ⟨0,0,0,-28,0,0,-325,0,2342704⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730745⟩ v :=
  deriveRows (r131.omitted v hc h sound131 rfl)
def r136 : Round := ⟨⟨118,29,80,0,21,26,11,21,20⟩,false,151,75,18,14,12874,3135,206570,2929,186441,34035,1791900,⟨904955,1183355,2091084,2276639,1825199,2383830⟩⟩
theorem sound136 : r136.Sound := confirm (p := r136)
theorem miss136 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨760725,0,-278400,-208374,-311401,439350,15380,-59085,55938161290⟩ v ∨
    Row.Holds ⟨75,0,0,26,-6,-1,-5,-15,-1197300⟩ v ∨
    Row.Holds ⟨0,0,0,-30,0,0,-475,0,3668520⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,6,0,5,15,65730922⟩ v :=
  deriveRows (r136.omitted v hc h sound136 rfl)
def r188 : Round := ⟨⟨117,28,80,0,22,26,9,22,18⟩,false,147,75,5,7,28187,3016,196533,2814,177072,32508,1700622,⟨869274,1132950,2032112,2178468,1677262,2211665⟩⟩
theorem sound188 : r188.Sound := confirm (p := r188)
theorem miss188 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨737478,0,-263676,-200310,-293261,410844,16324,-51430,53225103119⟩ v ∨
    Row.Holds ⟨75,0,0,26,-8,-1,-4,-17,-1065751⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-156,0,1352880⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,8,0,4,17,65730444⟩ v :=
  deriveRows (r188.omitted v hc h sound188 rfl)
def r194 : Round := ⟨⟨118,28,80,0,25,26,12,25,24⟩,false,152,75,13,32,17680,3045,199955,2842,180264,33698,1756032,⟨896674,1169380,2197694,2249538,1835705,2483859⟩⟩
theorem sound194 : r194.Sound := confirm (p := r194)
theorem miss194 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨771318,0,-272706,-204010,-301717,429142,18146,-57939,54833215252⟩ v ∨
    Row.Holds ⟨75,0,0,26,-2,-1,-1,-14,-1197676⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-406,0,8167236⟩ v ∨
    Row.Holds ⟨-75,0,0,-26,2,0,1,14,65731298⟩ v :=
  deriveRows (r194.omitted v hc h sound194 rfl)
def r1004 : Round := ⟨⟨126,29,87,0,27,18,16,27,25⟩,false,141,100,24,53,18936,3375,235970,3161,213933,33335,2458140,⟨974690,1262950,2369090,2081170,2079912,2632407⟩⟩
theorem sound1004 : r1004.Sound := confirm (p := r1004)
theorem miss1004 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨875360,0,-288260,-218190,-317892,442540,12095,-65412,58438314970⟩ v ∨
    Row.Holds ⟨100,0,0,18,7,-1,9,-2,-998574⟩ v ∨
    Row.Holds ⟨0,0,0,-108,0,0,-775,0,25560900⟩ v ∨
    Row.Holds ⟨-100,0,0,-18,-7,0,-9,2,64483628⟩ v :=
  deriveRows (r1004.omitted v hc h sound1004 rfl)
def r1010 : Round := ⟨⟨124,29,87,0,26,22,13,26,22⟩,false,142,98,20,32,20092,3315,228440,3103,206886,33207,2407875,⟨981041,1271360,2347731,2225575,1987079,2547467⟩⟩
theorem sound1010 : r1010.Sound := confirm (p := r1010)
theorem miss1010 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨846411,0,-290319,-223661,-321892,437523,10672,-60367,59206032787⟩ v ∨
    Row.Holds ⟨98,0,0,22,0,-1,4,-9,-735705⟩ v ∨
    Row.Holds ⟨0,0,0,-66,0,0,-630,0,13922370⟩ v ∨
    Row.Holds ⟨-98,0,0,-22,0,0,-4,9,64482901⟩ v :=
  deriveRows (r1010.omitted v hc h sound1010 rfl)
def r3000 : Round := ⟨⟨119,29,80,0,28,28,12,28,23⟩,false,149,93,17,20,14923,3165,210140,2958,189776,33801,2348910,⟨893835,1168523,2301854,2320188,1837225,2454783⟩⟩
theorem sound3000 : r3000.Sound := confirm (p := r3000)
theorem miss3000 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794583,0,-274688,-205237,-303600,437784,18334,-57853,54934031568⟩ v ∨
    Row.Holds ⟨93,0,0,28,-5,-1,0,-16,-1328645⟩ v ∨
    Row.Holds ⟨0,0,0,-42,0,0,-576,0,5640138⟩ v ∨
    Row.Holds ⟨-93,0,0,-28,5,0,0,16,65731196⟩ v :=
  deriveRows (r3000.omitted v hc h sound3000 rfl)
def r3003 : Round := ⟨⟨120,29,81,0,27,27,11,27,27⟩,false,149,94,16,25,13338,3195,213740,2987,193140,33979,2382810,⟨912110,1191090,2298968,2316383,1831105,2623963⟩⟩
theorem sound3003 : r3003.Sound := confirm (p := r3003)
theorem miss3003 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨811216,0,-278980,-207860,-307580,442076,17415,-58386,55942044178⟩ v ∨
    Row.Holds ⟨94,0,0,27,0,-1,0,-16,-1281414⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-527,0,5894512⟩ v ∨
    Row.Holds ⟨-94,0,0,-27,0,0,0,16,65552894⟩ v :=
  deriveRows (r3003.omitted v hc h sound3003 rfl)
def r3006 : Round := ⟨⟨119,29,107,9,31,28,7,31,6⟩,false,150,93,15,11,13097,3165,210140,2958,189776,34008,2363895,⟨1071304,1175939,2149105,2334838,1935630,1353850⟩⟩
theorem sound3006 : r3006.Sound := confirm (p := r3006)
theorem miss3006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨798849,0,-104635,99397,-73260,134670,-18315,-8888,13567993928⟩ v ∨
    Row.Holds ⟨93,0,0,37,-31,-10,-6,-12,-1230990⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-560,0,2514240⟩ v ∨
    Row.Holds ⟨-93,0,0,-37,31,9,6,12,65633541⟩ v :=
  deriveRows (r3006.omitted v hc h sound3006 rfl)
def r3011 : Round := ⟨⟨117,29,79,0,24,27,8,24,27⟩,false,152,91,13,9,12668,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2173178,2294517,1703088,2598635⟩⟩
theorem sound3011 : r3011.Sound := confirm (p := r3011)
theorem miss3011 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-304118,437900,19159,-55711,55295080071⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-3,-19,-1244407⟩ v ∨
    Row.Holds ⟨0,0,0,-20,0,0,-392,0,1773240⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,3,19,65909100⟩ v :=
  deriveRows (r3011.omitted v hc h sound3011 rfl)
def r3014 : Round := ⟨⟨118,28,80,0,28,25,12,28,7⟩,false,152,93,17,24,17680,3045,199955,2842,180264,33698,2334228,⟨896674,1169380,2300466,2214572,1835705,1923490⟩⟩
theorem sound3014 : r3014.Sound := confirm (p := r3014)
theorem miss3014 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799686,0,-272706,-202742,-315482,429142,15200,-59207,54832878272⟩ v ∨
    Row.Holds ⟨93,0,0,25,-18,-1,3,-13,-1197686⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-576,0,7955100⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,18,0,-3,13,65731308⟩ v :=
  deriveRows (r3014.omitted v hc h sound3014 rfl)
def r3022 : Round := ⟨⟨118,29,80,0,24,26,8,24,26⟩,false,151,92,15,11,12874,3135,206570,2929,186441,34035,2344740,⟨904955,1183355,2191209,2276639,1720835,2584931⟩⟩
theorem sound3022 : r3022.Sound := confirm (p := r3022)
theorem miss3022 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨786480,0,-278400,-208374,-308292,439350,17360,-56826,55941837070⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-2,-18,-1197192⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-448,0,2471424⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,2,18,65730814⟩ v :=
  deriveRows (r3022.omitted v hc h sound3022 rfl)
def r3026 : Round := ⟨⟨117,29,79,0,26,27,8,26,21⟩,false,150,91,16,19,16283,3105,203030,2900,183135,33650,2296212,⟨881189,1153412,2214023,2266051,1681672,2367039⟩⟩
theorem sound3026 : r3026.Sound := confirm (p := r3026)
theorem miss3026 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨765938,0,-272223,-204089,-302888,432100,18378,-54971,54538092499⟩ v ∨
    Row.Holds ⟨91,0,0,27,-6,-1,-1,-19,-1244766⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-510,0,5535540⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,6,0,1,19,65909459⟩ v :=
  deriveRows (r3026.omitted v hc h sound3026 rfl)
def r3031 : Round := ⟨⟨121,29,82,0,24,27,12,24,24⟩,false,150,95,13,7,9911,3225,217370,3016,196533,34366,2432294,⟨936344,1221530,2241686,2363053,1907504,2575476⟩⟩
theorem sound3031 : r3031.Sound := confirm (p := r3031)
theorem miss3031 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨832476,0,-285186,-213641,-315521,449384,18269,-59941,57357557149⟩ v ∨
    Row.Holds ⟨95,0,0,27,-3,-1,-3,-15,-1233524⟩ v ∨
    Row.Holds ⟨0,0,0,-16,0,0,-392,0,1109808⟩ v ∨
    Row.Holds ⟨-95,0,0,-27,3,0,3,15,65373933⟩ v :=
  deriveRows (r3031.omitted v hc h sound3031 rfl)
def r3034 : Round := ⟨⟨117,29,79,0,23,27,9,23,27⟩,false,152,91,15,16,12668,3105,203030,2900,183135,34060,2325348,⟨892091,1167968,2139479,2294517,1737616,2598635⟩⟩
theorem sound3034 : r3034.Sound := confirm (p := r3034)
theorem miss3034 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨774112,0,-275877,-206929,-304118,437900,18798,-56179,55288063711⟩ v ∨
    Row.Holds ⟨91,0,0,27,0,-1,-4,-18,-1244613⟩ v ∨
    Row.Holds ⟨0,0,0,-34,0,0,-432,0,3445152⟩ v ∨
    Row.Holds ⟨-91,0,0,-27,0,0,4,18,65909306⟩ v :=
  deriveRows (r3034.omitted v hc h sound3034 rfl)
def r3037 : Round := ⟨⟨118,29,80,0,25,26,8,25,26⟩,false,150,92,12,11,14690,3135,206570,2929,186441,33829,2329964,⟨899395,1175939,2211429,2262424,1709952,2568579⟩⟩
theorem sound3037 : r3037.Sound := confirm (p := r3037)
theorem miss3037 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨782304,0,-276544,-206931,-306155,436421,17166,-56450,55564872260⟩ v ∨
    Row.Holds ⟨92,0,0,26,0,-1,-1,-18,-1197125⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-377,0,2291328⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,0,0,1,18,65730747⟩ v :=
  deriveRows (r3037.omitted v hc h sound3037 rfl)
def r3042 : Round := ⟨⟨118,29,80,0,0,26,10,0,21⟩,false,153,92,18,1000000,9240,3135,206570,2929,186441,34447,2374292,⟨916075,1198187,1475891,2305069,1812786,2447933⟩⟩
theorem sound3042 : r3042.Sound := confirm (p := r3042)
theorem miss3042 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨794832,0,-282112,-211260,-315099,445208,-66444,-58869,56706706918⟩ v ∨
    Row.Holds ⟨92,0,0,26,-5,-1,-26,-16,-1197006⟩ v ∨
    Row.Holds ⟨0,0,0,-2000002,0,0,-76,0,175522175522⟩ v ∨
    Row.Holds ⟨-92,0,0,-26,5,0,26,16,65730628⟩ v :=
  deriveRows (r3042.omitted v hc h sound3042 rfl)
def r3046 : Round := ⟨⟨118,28,80,0,28,25,14,28,14⟩,false,153,93,16,19,15890,3045,199955,2842,180264,33901,2348847,⟨902154,1176666,2314475,2228330,1918408,2166380⟩⟩
theorem sound3046 : r3046.Sound := confirm (p := r3046)
theorem miss3046 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨803946,0,-274512,-204139,-310961,431984,15558,-62989,55207665063⟩ v ∨
    Row.Holds ⟨93,0,0,25,-11,-1,3,-11,-1197518⟩ v ∨
    Row.Holds ⟨0,0,0,-40,0,0,-544,0,5401920⟩ v ∨
    Row.Holds ⟨-93,0,0,-25,11,0,-3,11,65731140⟩ v :=
  deriveRows (r3046.omitted v hc h sound3046 rfl)
def r3059 : Round := ⟨⟨126,30,86,0,26,26,10,26,26⟩,false,142,99,15,11,10568,3472,243536,3255,221030,34069,2501100,⟨976697,1270682,2362293,2375955,1891107,2701464⟩⟩
theorem sound3059 : r3059.Sound := confirm (p := r3059)
theorem miss3059 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨871731,0,-293985,-219479,-325509,458955,13662,-60256,59330450968⟩ v ∨
    Row.Holds ⟨99,0,0,26,0,-1,0,-16,-1175544⟩ v ∨
    Row.Holds ⟨0,0,0,-24,0,0,-480,0,2028672⟩ v ∨
    Row.Holds ⟨-99,0,0,-26,0,0,0,16,64660598⟩ v :=
  deriveRows (r3059.omitted v hc h sound3059 rfl)
def r3062 : Round := ⟨⟨118,28,80,0,25,26,15,25,15⟩,false,152,93,18,27,17680,3045,199955,2842,180264,33698,2334228,⟨896674,1169380,2197694,2249538,1942273,2185775⟩⟩
theorem sound3062 : r3062.Sound := confirm (p := r3062)
theorem miss3062 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨799686,0,-272706,-204010,-306915,429142,18146,-63413,54833046762⟩ v ∨
    Row.Holds ⟨93,0,0,26,-11,-1,-1,-11,-1197681⟩ v ∨
    Row.Holds ⟨0,0,0,-56,0,0,-551,0,9404696⟩ v ∨
    Row.Holds ⟨-93,0,0,-26,11,0,1,11,65731303⟩ v :=
  deriveRows (r3062.omitted v hc h sound3062 rfl)
def r3066 : Round := ⟨⟨117,28,80,0,26,24,12,26,24⟩,false,152,92,17,24,19282,3016,196533,2814,177072,33518,2300576,⟨896674,1169380,2230306,2178710,1835552,2481689⟩⟩
theorem sound3066 : r3066.Sound := confirm (p := r3066)
theorem miss3066 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨783080,0,-272706,-204898,-302979,424914,15440,-59058,55051210228⟩ v ∨
    Row.Holds ⟨92,0,0,24,0,-1,2,-12,-1066533⟩ v ∨
    Row.Holds ⟨0,0,0,-50,0,0,-540,0,8676000⟩ v ∨
    Row.Holds ⟨-92,0,0,-24,0,0,-2,12,65731226⟩ v :=
  deriveRows (r3066.omitted v hc h sound3066 rfl)
def r3069 : Round := ⟨⟨126,30,86,0,26,27,12,26,27⟩,false,141,99,14,18,12482,3472,243536,3255,221030,33852,2484450,⟨970376,1262276,2346943,2395379,1947978,2716737⟩⟩
theorem sound3069 : r3069.Sound := confirm (p := r3069)
theorem miss3069 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨866898,0,-291900,-219099,-321358,455700,14584,-60379,58896397624⟩ v ∨
    Row.Holds ⟨99,0,0,27,0,-1,-1,-15,-1175714⟩ v ∨
    Row.Holds ⟨0,0,0,-38,0,0,-450,0,3556800⟩ v ∨
    Row.Holds ⟨-99,0,0,-27,0,0,1,15,64660768⟩ v :=
  deriveRows (r3069.omitted v hc h sound3069 rfl)
def r4006 : Round := ⟨⟨125,29,90,0,16,16,10,16,16⟩,false,146,99,24,25,11054,3345,232190,3132,210395,34230,2506200,⟨1064480,1375650,2167287,2173745,2021933,2516715⟩⟩
theorem sound4006 : r4006.Sound := confirm (p := r4006)
theorem miss4006 {v : Profile} (hc : v.Condition) (h : ¬Covered v false) :
    Row.Holds ⟨882570,0,-311170,-250415,-342970,454140,6458,-53568,63883375405⟩ v ∨
    Row.Holds ⟨99,0,0,16,0,-1,0,-6,-331089⟩ v ∨
    Row.Holds ⟨0,0,0,-52,0,0,-500,0,7183800⟩ v ∨
    Row.Holds ⟨-99,0,0,-16,0,0,0,6,63947214⟩ v :=
  deriveRows (r4006.omitted v hc h sound4006 rfl)
def r5010 : Round := ⟨⟨118,29,94,3,10,10,4,22,22⟩,true,152,92,19,29,11057,3135,206570,2929,186441,34241,2359516,⟨1064423,1307501,2172192,2174585,2002996,2432611⟩⟩
theorem sound5010 : r5010.Sound := confirm (p := r5010)
theorem miss5010 {v : Profile} (hc : v.Condition) (h : ¬Covered v true) :
    Row.Holds ⟨790656,0,-243078,-113782,-258026,339556,2393,-33857,47624513827⟩ v ∨
    Row.Holds ⟨92,0,0,22,0,-4,0,-6,-272876⟩ v ∨
    Row.Holds ⟨0,0,0,-60,0,0,-280,0,6633000⟩ v ∨
    Row.Holds ⟨-92,0,0,-22,0,3,0,6,64806498⟩ v :=
  deriveRows (r5010.omitted v hc h sound5010 rfl)
end Quartz71.Pressure.Deck.Adjust.Round
end
end Twice
